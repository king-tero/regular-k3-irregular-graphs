#!/usr/bin/env python3
"""
Standalone Python 3 (stdlib-only) independent verifier for:
  1. All 24 concrete regular K_3-irregular witnesses in `witnesses.json`:
     - Exact count (24) and all 17 consecutive strict T < |E| regularities 9 <= r <= 25;
     - Strict McKay graph6 decoding (rejecting invalid lengths, out-of-range
       bytes, nonzero padding bits, and trailing garbage) matching edge lists;
     - Simplicity, r-regularity, exact |E| = n*r/2;
     - Vertex K_3-degrees verified by BOTH O(n^3) triple enumeration AND matrix
       cube diagonal (A^3)_{uu}/2, with 3T = sum t(v) and strictly increasing
       pairwise-distinct t(v);
     - Exact BFS connectivity and all-pairs shortest-path diameter;
     - Exact clique number omega via Tomita-pivoted Bron-Kerbosch;
     - Deterministic bipartition cut verification via stored `cut_L`, checking
       `approx_max_cut`, `cut_split`, and exact crossing vs. monochromatic
       triangle counts (confirming the Section 3 range 189/202 ≈ 93.56% (93.6%)
       to 100% across the 16 graphs with r >= 14, and triangle-free parts in
       G_{42,18} and G_{54,24});
     - All stored metadata fields (`floor_T`, `gap`, `ratio`, `connected`);
     - Explicit construction of every complement graph G^c (not formula-only),
       verifying regularity, |E|, T, sorted K_3-degrees, connectivity, and
       exact diameter (plus t_bar(v) = 45 - v for G_{22,9}).
  2. Exact symbolic verification of the balanced certificate `infinite_family_cert.json`
     (`BAL_m25_del6_e17_442_475`) for ALL s >= 0 (t = s + 1 >= 1, k = 14555 * t,
     covering BOTH odd and even regularities r = 276545 * t), including recomputation
     and equality assertions on every stored summary field.
  3. Exact full-matrix (A^3)_{uu}/2 sanity tests of the zero-overlap linear reduction
     and running-sum matrix lemma at BOTH odd k = 3 (150x150) and even k = 4 (200x200),
     using the exact base bipartite graphs H_L^(0), H_R^(0).
  4. Full concrete running-sum verification of all 325 cells and all vertex K_3-degrees
     of BOTH the first odd-regular member G_0 (s = 0, k = 14,555, n = 727,750, r = 276,545)
     AND the first even-regular member G_1 (s = 1, k = 29,110, n = 1,455,500, r = 553,090),
     computing every cell's column sums explicitly via O(k) cyclic interval difference arrays,
     evaluating all 50*k vertex K_3-degrees via the linear zero-overlap formula
     (Lemma 4.1) from the verified cell row/column sums, running two direct
     entry-level 0/1 cross-adjacency triangle-degree comparisons per instance
     (on X1[9, k//3] and Y2[14, k//3], without invoking Lemma 4.1 or 4.2), and
     confirming pairwise distinctness of all 727,750 and 1,455,500 K_3-degrees
     respectively.
"""
from collections import deque
from fractions import Fraction
import json
import pathlib
import random
import time


def check(cond: bool, msg: str = "Verification failed") -> None:
    """Assertion-like check that remains active under `python3 -O` / `-BO`."""
    if not cond:
        raise RuntimeError(msg)

EXPECTED_NR = [
    (22, 9), (24, 9), (23, 10), (24, 10), (26, 10),
    (28, 11), (28, 12), (32, 13), (32, 14), (34, 14),
    (36, 15), (38, 16), (40, 17), (42, 18), (44, 19),
    (44, 20), (46, 20), (48, 20), (48, 21), (50, 21),
    (50, 22), (52, 23), (54, 24), (56, 25),
]
EXPECTED_STRICT_R = list(range(9, 26))


def decode_graph6_strict(s: str):
    """Strictly decode a McKay graph6 string (0 <= n <= 62 or 63 <= n <= 258047)."""
    if not isinstance(s, str) or len(s) == 0:
        raise ValueError("Empty graph6 string")
    bs = [ord(c) for c in s]
    if any(b < 63 or b > 126 for b in bs):
        raise ValueError(f"Out-of-range graph6 byte in {s!r}")
    if bs[0] == 126:
        if len(bs) < 4 or bs[1] == 126:
            raise ValueError("Unsupported or truncated extended graph6 header")
        n = ((bs[1] - 63) << 12) | ((bs[2] - 63) << 6) | (bs[3] - 63)
        if n < 63:
            raise ValueError("Non-canonical extended graph6 header")
        idx = 4
    else:
        n = bs[0] - 63
        idx = 1
    need_bits = n * (n - 1) // 2
    need_bytes = (need_bits + 5) // 6
    if len(bs) - idx != need_bytes:
        raise ValueError(
            f"graph6 length mismatch for n={n}: got {len(bs) - idx} payload bytes, expected {need_bytes}"
        )
    bits = []
    for b in bs[idx:]:
        v = b - 63
        for sh in range(5, -1, -1):
            bits.append((v >> sh) & 1)
    if any(bits[need_bits:]):
        raise ValueError("Nonzero padding bits in graph6 payload")
    edges = []
    p = 0
    for j in range(1, n):
        for i in range(j):
            if bits[p]:
                edges.append((i, j))
            p += 1
    edges.sort()
    return n, edges


def bfs_connected_diameter(n: int, adj_lists):
    """Exact BFS connectivity and all-pairs diameter."""
    if n <= 1:
        return True, 0
    diam = 0
    for s in range(n):
        dist = [-1] * n
        dist[s] = 0
        q = deque([s])
        seen = 1
        while q:
            u = q.popleft()
            du = dist[u] + 1
            for w in adj_lists[u]:
                if dist[w] == -1:
                    dist[w] = du
                    if du > diam:
                        diam = du
                    seen += 1
                    q.append(w)
        if seen != n:
            return False, -1
    return True, diam


def exact_clique_number(n: int, adj_masks) -> int:
    """Exact clique number via Tomita-pivoted Bron-Kerbosch on integer bitmasks."""
    best = 0

    def bk(sz: int, P: int, X: int):
        nonlocal best
        if P == 0:
            if X == 0 and sz > best:
                best = sz
            return
        if sz + P.bit_count() <= best:
            return
        ux = P | X
        best_u = -1
        best_c = -1
        m = ux
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            c = (adj_masks[u] & P).bit_count()
            if c > best_c:
                best_c = c
                best_u = u
        cand = P & ~adj_masks[best_u]
        while cand:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            bk(sz + 1, P & adj_masks[v], X & adj_masks[v])
            P ^= lsb
            X |= lsb

    bk(0, (1 << n) - 1, 0)
    return best


def triangle_degrees_triple_and_cube(n: int, adj_masks):
    """Return vertex K_3-degrees via BOTH triple enumeration and (A^3)_{uu}/2."""
    td_triple = [0] * n
    tri_count = 0
    for i in range(n):
        mi = adj_masks[i] >> (i + 1)
        j_off = i + 1
        while mi:
            lbj = mi & -mi
            j = j_off + lbj.bit_length() - 1
            mi ^= lbj
            common = (adj_masks[i] & adj_masks[j]) >> (j + 1)
            k_off = j + 1
            while common:
                lbk = common & -common
                k = k_off + lbk.bit_length() - 1
                common ^= lbk
                td_triple[i] += 1
                td_triple[j] += 1
                td_triple[k] += 1
                tri_count += 1
    check(sum(td_triple) == 3 * tri_count, 'sum(td_triple) == 3 * tri_count')

    td_cube = [0] * n
    for u in range(n):
        au = adj_masks[u]
        s = 0
        for v in range(n):
            if (au >> v) & 1:
                s += (au & adj_masks[v]).bit_count()
        check(s % 2 == 0, 's % 2 == 0')
        td_cube[u] = s // 2

    check(td_triple == td_cube, f"Triple vs A^3/2 mismatch: {td_triple} vs {td_cube}")
    return td_triple, tri_count


def cut_triangle_counts(n: int, adj_masks, Lset):
    r"""Return (crossing, mono_L, mono_R) triangle counts for bipartition (Lset, V \ Lset)."""
    cross = 0
    mono_L = 0
    mono_R = 0
    for i in range(n):
        in_i = i in Lset
        mi = adj_masks[i] >> (i + 1)
        j_off = i + 1
        while mi:
            lbj = mi & -mi
            j = j_off + lbj.bit_length() - 1
            mi ^= lbj
            in_j = j in Lset
            common = (adj_masks[i] & adj_masks[j]) >> (j + 1)
            k_off = j + 1
            while common:
                lbk = common & -common
                k = k_off + lbk.bit_length() - 1
                common ^= lbk
                cnt = in_i + in_j + (k in Lset)
                if cnt == 3:
                    mono_L += 1
                elif cnt == 0:
                    mono_R += 1
                else:
                    cross += 1
    return cross, mono_L, mono_R


def verify_witnesses(path: pathlib.Path):
    ws = json.loads(path.read_text())
    check(isinstance(ws, list) and len(ws) == len(EXPECTED_NR), (
        f"Expected {len(EXPECTED_NR)} witnesses, got {len(ws)}"
    ))
    print(f"=== Verifying {len(ws)} witnesses in {path.name} ===")
    ws_sorted = sorted(ws, key=lambda x: (x["r"], x["n"]))
    got_nr = [(w["n"], w["r"]) for w in ws_sorted]
    check(got_nr == EXPECTED_NR, f"Witness (n, r) list mismatch: {got_nr} vs {EXPECTED_NR}")

    strict_rs = set()
    r14_edge_fracs = []
    r14_tri_fracs = []
    r14_mono_free = []
    for w in ws_sorted:
        n, r, E, T = w["n"], w["r"], w["E"], w["T"]
        check(isinstance(n, int) and isinstance(r, int) and n >= 2 and 1 <= r < n, 'isinstance(n, int) and isinstance(r, int) and n >= 2 and 1 <= r < n')
        check(E == n * r // 2 and (n * r) % 2 == 0, 'E == n * r // 2 and (n * r) % 2 == 0')
        check(2 * r <= n <= 3 * r + 1, f"Outside window for {(n, r)}")

        raw_edges = w["edges_sorted_by_td"]
        check(len(raw_edges) == E, 'len(raw_edges) == E')
        edges = []
        seen_e = set()
        for pair in raw_edges:
            check(len(pair) == 2, 'len(pair) == 2')
            u, v = pair
            check(isinstance(u, int) and isinstance(v, int), 'isinstance(u, int) and isinstance(v, int)')
            check(0 <= u < n and 0 <= v < n and u != v, '0 <= u < n and 0 <= v < n and u != v')
            e = (u, v) if u < v else (v, u)
            check(e not in seen_e, f"Duplicate edge {e} in {(n, r)}")
            seen_e.add(e)
            edges.append(e)
        edges.sort()

        gn, gedges = decode_graph6_strict(w["graph6"])
        check(gn == n and gedges == edges, f"graph6 mismatch for {(n, r)}")

        adj_masks = [0] * n
        adj_lists = [[] for _ in range(n)]
        for u, v in edges:
            adj_masks[u] |= 1 << v
            adj_masks[v] |= 1 << u
            adj_lists[u].append(v)
            adj_lists[v].append(u)
        check(all(m.bit_count() == r for m in adj_masks), f"Not {r}-regular for {(n, r)}")

        td, tri_count = triangle_degrees_triple_and_cube(n, adj_masks)
        check(tri_count == T, f"T mismatch for {(n, r)}: {tri_count} vs {T}")
        check(td == w["sorted_td"], f"sorted_td mismatch for {(n, r)}")
        check(all(td[i] < td[i + 1] for i in range(n - 1)), f"Not strictly increasing td for {(n, r)}")
        check(T <= E and 4 * E + n <= 6 * T, 'T <= E and 4 * E + n <= 6 * T')
        if T < E:
            strict_rs.add(r)

        floor_T = (n * (n - 1) + 5) // 6
        check(w["floor_T"] == floor_T, f"floor_T mismatch for {(n, r)}")
        check(w["gap"] == T - E, f"gap mismatch for {(n, r)}")
        check(isinstance(w["ratio"], (int, float)) and abs(w["ratio"] - T / E) < 1e-6, (
            f"ratio mismatch for {(n, r)}: {w['ratio']} vs {T / E}"
        ))

        conn, diam = bfs_connected_diameter(n, adj_lists)
        check(conn is True and w["connected"] is True, 'conn is True and w["connected"] is True')
        check(diam == w["diameter"], f"diameter mismatch for {(n, r)}: {diam} vs {w['diameter']}")

        om = exact_clique_number(n, adj_masks)
        check(om == w["omega"], f"omega mismatch for {(n, r)}: {om} vs {w['omega']}")

        check("cut_L" in w, f"Missing cut_L partition for {(n, r)}")
        cut_L = w["cut_L"]
        check(isinstance(cut_L, list) and all(isinstance(u, int) and 0 <= u < n for u in cut_L), 'isinstance(cut_L, list) and all(isinstance(u, int) and 0 <= u < n for u in cut_L)')
        Lset = set(cut_L)
        check(len(Lset) == len(cut_L), f"Duplicate vertex in cut_L for {(n, r)}")
        cut_val = sum(1 for u, v in edges if (u in Lset) != (v in Lset))
        check(cut_val == w["approx_max_cut"], (
            f"cut_L achieves {cut_val}, expected {w['approx_max_cut']} for {(n, r)}"
        ))
        check(sorted([len(Lset), n - len(Lset)]) == sorted(w["cut_split"]), (
            f"cut_split mismatch for {(n, r)}: {(len(Lset), n - len(Lset))} vs {w['cut_split']}"
        ))
        cross_tri, mono_L, mono_R = cut_triangle_counts(n, adj_masks, Lset)
        check(cross_tri + mono_L + mono_R == T, (
            f"Triangle cut partition mismatch for {(n, r)}: {cross_tri}+{mono_L}+{mono_R} != {T}"
        ))
        if r >= 14:
            r14_edge_fracs.append((Fraction(cut_val, E), (n, r)))
            r14_tri_fracs.append((Fraction(cross_tri, T), (n, r)))
            if mono_L == 0 and mono_R == 0:
                r14_mono_free.append((n, r))

        full = (1 << n) - 1
        c_masks = [full ^ adj_masks[u] ^ (1 << u) for u in range(n)]
        c_lists = [[v for v in range(n) if (c_masks[u] >> v) & 1] for u in range(n)]
        c_r = n - 1 - r
        c_E = n * c_r // 2
        check(all(m.bit_count() == c_r for m in c_masks), 'all(m.bit_count() == c_r for m in c_masks)')
        c_td, c_T = triangle_degrees_triple_and_cube(n, c_masks)
        c_conn, c_diam = bfs_connected_diameter(n, c_lists)
        check(c_conn is True and c_diam == 2, 'c_conn is True and c_diam == 2')
        nv_const = (n - 1) * (n - 2) // 2 - 3 * r * (n - r - 1) // 2
        check(all(c_td[u] + td[u] == nv_const for u in range(n)), 'all(c_td[u] + td[u] == nv_const for u in range(n))')
        comp = w["complement"]
        check(comp["r"] == c_r and comp["E"] == c_E and comp["T"] == c_T, 'comp["r"] == c_r and comp["E"] == c_E and comp["T"] == c_T')
        check(comp["connected"] is c_conn, 'comp["connected"] is c_conn')
        check(comp["sorted_td"] == sorted(c_td), 'comp["sorted_td"] == sorted(c_td)')
        if (n, r) == (22, 9):
            check(c_td == [45 - v for v in range(22)] and c_r == 12 and c_E == 132 and c_T == 253, 'c_td == [45 - v for v in range(22)] and c_r == 12 and c_E == 132 and c_T == 253')

        fr = Fraction(T, E)
        print(
            f"  OK ({n:2d},{r:2d}): |E|={E:3d}, T={T:3d}, T-|E|={T-E:+3d}, "
            f"T/|E|={str(fr):>7s} ({T/E:.4f}), diam={diam}, omega={om}, "
            f"cut={cut_val}/{E} {tuple(w['cut_split'])} "
            f"tri_cross={cross_tri}/{T} ({100*cross_tri/T:.1f}%, mono={mono_L}+{mono_R}), "
            f"td=[{td[0]}..{td[-1]}], "
            f"G^c: r={c_r} T={c_T} diam={c_diam}"
        )

    check(sorted(strict_rs) == EXPECTED_STRICT_R, (
        f"Strict regularities mismatch: {sorted(strict_rs)} vs {EXPECTED_STRICT_R}"
    ))
    check(len(r14_tri_fracs) == 16, f"Expected 16 witnesses with r >= 14, got {len(r14_tri_fracs)}")
    min_ef, min_ef_nr = min(r14_edge_fracs)
    max_ef, max_ef_nr = max(r14_edge_fracs)
    min_tf, min_tf_nr = min(r14_tri_fracs)
    max_tf, max_tf_nr = max(r14_tri_fracs)
    check(min_ef == Fraction(204, 238) and min_ef_nr == (34, 14), 'min_ef == Fraction(204, 238) and min_ef_nr == (34, 14)')
    check(max_ef == Fraction(660, 700) and max_ef_nr == (56, 25), 'max_ef == Fraction(660, 700) and max_ef_nr == (56, 25)')
    check(min_tf == Fraction(189, 202) and min_tf_nr == (34, 14), 'min_tf == Fraction(189, 202) and min_tf_nr == (34, 14)')
    check(max_tf == Fraction(1, 1), 'max_tf == Fraction(1, 1)')
    check(sorted(r14_mono_free) == [(42, 18), (54, 24)], f"Unexpected mono-free cuts: {r14_mono_free}")
    print(
        f"  OK r>=14 stored cuts (16 graphs): crossing edges "
        f"{min_ef} ({100*float(min_ef):.1f}%, G_{min_ef_nr}) .. "
        f"{max_ef} ({100*float(max_ef):.1f}%, G_{max_ef_nr}); "
        f"crossing triangles {min_tf} ({100*float(min_tf):.2f}%, G_{min_tf_nr}) .. "
        f"100.00% (mono-free: {r14_mono_free})"
    )
    print(f"All {len(ws)} witnesses PASSED! Strict T < |E| regularities: {sorted(strict_rs)}")


def phi_M(M: int, q: int) -> int:
    """Parity-uniform centered offset on {0, ..., M-1} (skips 0 when M is even)."""
    half = M // 2
    if M % 2 == 1:
        return q - half
    return q - half if q < half else q - half + 1


def verify_zero_overlap_full_matrix(cert, k: int):
    """
    Exact full-matrix (A^3)_{uu}/2 check of the zero-overlap linear reduction
    and running-sum matrix lemma on the exact base graphs H_L^(0), H_R^(0)
    at scale k (N = 50 * k vertices).
    """
    m1, m2 = cert["m1"], cert["m2"]
    HL0 = [tuple(e) for e in cert["HL0"]]
    HR0 = [tuple(e) for e in cert["HR0"]]
    sr1 = set(tuple(e) for e in cert["Sr1"])
    sr2 = set(tuple(e) for e in cert["Sr2"])
    nL = (m1 + m2) * k
    nR = (m1 + m2) * k
    N = nL + nR

    def id_X1(i, x): return i * k + x
    def id_X2(i, x): return m1 * k + i * k + x
    def id_Y1(j, y): return nL + j * k + y
    def id_Y2(j, y): return nL + m1 * k + j * k + y

    rng = random.Random(20261216 + k)

    def build_rs_matrix(rseq):
        P = 0
        mat = [[0] * k for _ in range(k)]
        for x in range(k):
            rx = rseq[x]
            check(0 <= rx <= k, '0 <= rx <= k')
            for y in range(k):
                if (y - P) % k < rx:
                    mat[x][y] = 1
            P += rx
        c, rem = divmod(sum(rseq), k)
        check(rem == 0, 'rem == 0')
        for x in range(k):
            check(sum(mat[x]) == rseq[x], 'sum(mat[x]) == rseq[x]')
        for y in range(k):
            check(sum(mat[x][y] for x in range(k)) == c, 'sum(mat[x][y] for x in range(k)) == c')
        return mat

    M = [[0] * nR for _ in range(nL)]
    for b, p, sr, idxX, idxY in [
        (1, m1, sr1, id_X1, id_Y1),
        (2, m2, sr2, id_X2, id_Y2),
    ]:
        for i in range(p):
            for j in range(p):
                rseq = [rng.randint(0, k) for _ in range(k)]
                rem = sum(rseq) % k
                for x in range(k):
                    if rem == 0:
                        break
                    d = min(rseq[x], rem)
                    rseq[x] -= d
                    rem -= d
                mat = build_rs_matrix(rseq)
                is_row = (i, j) in sr
                for x in range(k):
                    for y in range(k):
                        M[idxX(i, x)][idxY(j, y) - nL] = mat[x][y] if is_row else mat[y][x]

    sigL = [1] * (m1 * k) + [2] * (m2 * k)
    sigR = [1] * (m1 * k) + [2] * (m2 * k)
    for u in range(nL):
        for v in range(nR):
            if M[u][v]:
                check(sigL[u] == sigR[v], 'sigL[u] == sigR[v]')

    adj = [0] * N
    nbrL = [[] for _ in range(nL)]
    nbrR = [[] for _ in range(nR)]
    for x in range(k):
        for i, j in HL0:
            u, w = id_X1(i, x), id_X2(j, x)
            adj[u] |= 1 << w; adj[w] |= 1 << u
            nbrL[u].append(w); nbrL[w].append(u)
        for i, j in HR0:
            u, w = id_Y1(i, x), id_Y2(j, x)
            adj[u] |= 1 << w; adj[w] |= 1 << u
            nbrR[u - nL].append(w - nL); nbrR[w - nL].append(u - nL)
    for u in range(nL):
        for v in range(nR):
            if M[u][v] == 0:
                adj[u] |= 1 << (nL + v)
                adj[nL + v] |= 1 << u

    cL = [sum(M[u]) for u in range(nL)]
    cR = [sum(M[u][v] for u in range(nL)) for v in range(nR)]
    dL = [len(nbrL[u]) for u in range(nL)]
    dR = [len(nbrR[v]) for v in range(nR)]
    EL = len(HL0) * k
    ER = len(HR0) * k
    for u in range(N):
        au = adj[u]
        check(not ((au >> u) & 1), 'not ((au >> u) & 1)')
        deg = au.bit_count()
        s = 0
        m = au
        while m:
            lb = m & -m
            w = lb.bit_length() - 1
            m ^= lb
            s += (au & adj[w]).bit_count()
        check(s % 2 == 0, 's % 2 == 0')
        td_exact = s // 2
        if u < nL:
            check(deg == dL[u] + nR - cL[u], 'deg == dL[u] + nR - cL[u]')
            mdr = sum(M[u][v] * dR[v] for v in range(nR))
            td_form = ER + dL[u] * (nR - cL[u]) - sum(cL[w] for w in nbrL[u]) - mdr
            check(td_exact == td_form, 'td_exact == td_form')
        else:
            v = u - nL
            check(deg == dR[v] + nL - cR[v], 'deg == dR[v] + nL - cR[v]')
            mtdl = sum(M[w][v] * dL[w] for w in range(nL))
            td_form = EL + dR[v] * (nL - cR[v]) - sum(cR[w] for w in nbrR[v]) - mtdl
            check(td_exact == td_form, 'td_exact == td_form')
    print(f"  OK {N}x{N} (k={k}) full-matrix (A^3)_{{uu}}/2 check of zero-overlap + rsMat lemmas!")


def rs_col_sums_exact(k: int, rseq):
    """Explicitly accumulate cyclic interval hits of R(k; rseq) via O(k) difference array."""
    diff = [0] * (k + 1)
    P = 0
    for r in rseq:
        check(0 <= r <= k, '0 <= r <= k')
        if r == k:
            diff[0] += 1
            diff[k] -= 1
        elif r > 0:
            end = P + r
            if end <= k:
                diff[P] += 1
                diff[end] -= 1
            else:
                diff[P] += 1
                diff[k] -= 1
                diff[0] += 1
                diff[end - k] -= 1
        P = (P + r) % k
    col = [0] * k
    cur = 0
    for y in range(k):
        cur += diff[y]
        col[y] = cur
    return col


def verify_concrete_member(cert, s: int):
    """
    Full concrete cell-by-cell & vertex-by-vertex check of member G_s
    (t = s + 1, Q = D*t, k = DW*t, n = 50*k, r = 19*k):
      - Explicitly computes every cell's running-sum column sums via O(k) cyclic
        interval difference arrays (verifying every row sum and every column sum
        without assuming Lemma 4.2);
      - Computes all 50*k vertex K_3-degrees via the linear zero-overlap formula
        (Lemma 4.1) from those verified row/column sums;
      - Directly checks entry-level 0/1 cross-adjacency triangle degrees on two
        representative vertices, X1[9, k//3] and Y2[14, k//3], against that formula
        (without invoking Lemma 4.1 or Lemma 4.2);
      - Confirms regularity, |E|, T, and pairwise distinctness of all 50*k K_3-degrees.
    """
    t0 = time.perf_counter()
    m1, m2 = cert["m1"], cert["m2"]
    del_, e, r0, c0 = cert["del"], cert["e"], cert["r0"], cert["c0"]
    D, W, h, DW = cert["D"], cert["W"], cert["h"], cert["DW"]
    dX1, dX2, dY1, dY2 = cert["dX1"], cert["dX2"], cert["dY1"], cert["dY2"]
    sigX1, sigX2, sigY1, sigY2 = cert["sigX1"], cert["sigX2"], cert["sigY1"], cert["sigY2"]

    t = s + 1
    Q = D * t
    k = DW * t
    ax = [phi_M(Q, x // W) for x in range(k)]
    bx = [x % W - h for x in range(k)]
    psi = [W * ax[x] + bx[x] for x in range(k)]
    check(sum(ax) == 0 and sum(bx) == 0 and sum(psi) == 0, 'sum(ax) == 0 and sum(bx) == 0 and sum(psi) == 0')
    check(len(set(psi)) == k, 'len(set(psi)) == k')

    all_td = []
    td_by_cls = {}
    for b, p, dX, dY, sX, sY in [
        (1, m1, dX1, dY1, sigX1, sigY1),
        (2, m2, dX2, dY2, sigX2, sigY2),
    ]:
        N, V, U = cert[f"N{b}"], cert[f"V{b}"], cert[f"U{b}"]
        E, F, Del = cert[f"E{b}"], cert[f"F{b}"], cert[f"Delta{b}"]
        sr = set(tuple(xy) for xy in cert[f"Sr{b}"])
        row_c = [[0] * k for _ in range(p)]
        row_w = [[0] * k for _ in range(p)]
        col_c = [[0] * k for _ in range(p)]
        col_w = [[0] * k for _ in range(p)]
        for i in range(p):
            for j in range(p):
                base = N[i][j] * W * t + Del[i][j]
                if (i, j) in sr:
                    v, ev = V[i][j], E[i][j]
                    rseq = [base + v * ax[x] + ev * bx[x] for x in range(k)]
                    cseq = rs_col_sums_exact(k, rseq)
                    check(all(cv == base for cv in cseq), 'all(cv == base for cv in cseq)')
                else:
                    u, fv = U[i][j], F[i][j]
                    cseq = [base + u * ax[y] + fv * bx[y] for y in range(k)]
                    rseq = rs_col_sums_exact(k, cseq)
                    check(all(rv == base for rv in rseq), 'all(rv == base for rv in rseq)')
                dyj, dxi = dY[j], dX[i]
                rci, rwi = row_c[i], row_w[i]
                ccj, cwj = col_c[j], col_w[j]
                for idx in range(k):
                    rv = rseq[idx]
                    cv = cseq[idx]
                    rci[idx] += rv
                    ccj[idx] += cv
                    if dyj:
                        rwi[idx] += dyj * rv
                    if dxi:
                        cwj[idx] += dxi * cv
        for i in range(p):
            exp_cL = del_ * k + dX[i]
            check(all(val == exp_cL for val in row_c[i]), 'all(val == exp_cL for val in row_c[i])')
            pref = e * k + dX[i] * (c0 * k - dX[i]) - sX[i]
            tds = [pref - val for val in row_w[i]]
            td_by_cls[(f"X{b}", i)] = tds
            all_td.extend(tds)
        for j in range(p):
            exp_cR = del_ * k + dY[j]
            check(all(val == exp_cR for val in col_c[j]), 'all(val == exp_cR for val in col_c[j])')
            pref = e * k + dY[j] * (c0 * k - dY[j]) - sY[j]
            tds = [pref - val for val in col_w[j]]
            td_by_cls[(f"Y{b}", j)] = tds
            all_td.extend(tds)

    # Direct entry-level 0/1 cross-adjacency spot checks (no Lemma 4.1/4.2 shortcut)
    # on two representative vertices: X1[9, k//3] (left) and Y2[14, k//3] (right)
    HL0 = [tuple(xy) for xy in cert["HL0"]]
    HR0 = [tuple(xy) for xy in cert["HR0"]]
    sr1 = set(tuple(xy) for xy in cert["Sr1"])
    sr2 = set(tuple(xy) for xy in cert["Sr2"])

    def cell_row_bits(b, i, j, x):
        sr = sr1 if b == 1 else sr2
        base = cert[f"N{b}"][i][j] * W * t + cert[f"Delta{b}"][i][j]
        if (i, j) in sr:
            v, ev = cert[f"V{b}"][i][j], cert[f"E{b}"][i][j]
            P = sum(base + v * ax[u] + ev * bx[u] for u in range(x)) % k
            rx = base + v * ax[x] + ev * bx[x]
            return [1 if (y - P) % k < rx else 0 for y in range(k)]
        u, fv = cert[f"U{b}"][i][j], cert[f"F{b}"][i][j]
        out = [0] * k
        P = 0
        for y in range(k):
            cy = base + u * ax[y] + fv * bx[y]
            if (x - P) % k < cy:
                out[y] = 1
            P = (P + cy) % k
        return out

    def cell_col_bits(b, i, j, y):
        sr = sr1 if b == 1 else sr2
        base = cert[f"N{b}"][i][j] * W * t + cert[f"Delta{b}"][i][j]
        if (i, j) in sr:
            v, ev = cert[f"V{b}"][i][j], cert[f"E{b}"][i][j]
            out = [0] * k
            P = 0
            for x in range(k):
                rx = base + v * ax[x] + ev * bx[x]
                if (y - P) % k < rx:
                    out[x] = 1
                P = (P + rx) % k
            return out
        u, fv = cert[f"U{b}"][i][j], cert[f"F{b}"][i][j]
        P = sum(base + u * ax[z] + fv * bx[z] for z in range(y)) % k
        cy = base + u * ax[y] + fv * bx[y]
        return [1 if (x - P) % k < cy else 0 for x in range(k)]

    x_sample = k // 3
    # Check X1[9, x_sample] directly from 0/1 cross adjacency + H_L, H_R edges
    i_s = 9
    m_row_x1 = [cell_row_bits(1, i_s, j, x_sample) for j in range(m1)]
    # Cross neighbors of (X1, i_s, x_sample): all of Y2 (m2*k) plus (Y1, j, y) where m_row_x1[j][y] == 0
    deg_x1 = dX1[i_s] + m2 * k + sum(k - sum(row) for row in m_row_x1)
    check(deg_x1 == r0 * k, 'deg_x1 == r0 * k')
    # Type LLR: each internal neighbor (X2, l, x_sample) has non-edges only in Y2, while (X1, i_s, x_sample)
    # has non-edges only in Y1; count common cross neighbors directly from explicit 0/1 rows!
    t_llr = 0
    for a, l in HL0:
        if a == i_s:
            m_row_x2 = [cell_row_bits(2, l, j, x_sample) for j in range(m2)]
            common_y1 = sum(k - sum(row) for row in m_row_x1)
            common_y2 = sum(k - sum(row) for row in m_row_x2)
            t_llr += common_y1 + common_y2
    # Type LRR: every edge ((Y1, a, y), (Y2, b, y)) of H_R where (X1, i_s, x_sample) is adjacent to both
    # (always adjacent to Y2, adjacent to (Y1, a, y) iff m_row_x1[a][y] == 0)
    t_lrr = sum(k - sum(m_row_x1[a]) for a, _ in HR0)
    check(t_llr + t_lrr == td_by_cls[("X1", i_s)][x_sample], 't_llr + t_lrr == td_by_cls[("X1", i_s)][x_sample]')

    # Symmetrically check Y2[14, x_sample] directly from explicit 0/1 columns
    j_s = 14
    m_col_y2 = [cell_col_bits(2, i, j_s, x_sample) for i in range(m2)]
    deg_y2 = dY2[j_s] + m1 * k + sum(k - sum(col) for col in m_col_y2)
    check(deg_y2 == r0 * k, 'deg_y2 == r0 * k')
    t_rrl = 0
    for a, b_idx in HR0:
        if b_idx == j_s:
            m_col_y1 = [cell_col_bits(1, i, a, x_sample) for i in range(m1)]
            t_rrl += sum(k - sum(col) for col in m_col_y1) + sum(k - sum(col) for col in m_col_y2)
    t_rll = sum(k - sum(m_col_y2[b_idx]) for _, b_idx in HL0)
    check(t_rrl + t_rll == td_by_cls[("Y2", j_s)][x_sample], 't_rrl + t_rll == td_by_cls[("Y2", j_s)][x_sample]')

    n_val = 50 * k
    r_val = r0 * k
    E_val = n_val * r_val // 2
    check(len(all_td) == n_val, 'len(all_td) == n_val')
    check(len(set(all_td)) == n_val, f"Duplicate K_3-degree in G_{s}!")
    s_td = sum(all_td)
    check(s_td % 3 == 0, 's_td % 3 == 0')
    T_val = s_td // 3
    check(E_val == 475 * k * k, 'E_val == 475 * k * k')
    check(T_val == 442 * k * k - 168 * k, 'T_val == 442 * k * k - 168 * k')
    check(475 * T_val < 442 * E_val, '475 * T_val < 442 * E_val')
    parity = "ODD" if r_val % 2 == 1 else "EVEN"
    dt = time.perf_counter() - t0
    print(
        f"  OK concrete G_{s} ({parity} r={r_val:,}, {dt:.2f}s): n={n_val:,}, |E|={E_val:,}, "
        f"T={T_val:,}, T/|E|={T_val/E_val:.8f}, td in [{min(all_td):,}..{max(all_td):,}], "
        f"ALL {n_val:,} DISTINCT!"
    )


def verify_infinite_family(path: pathlib.Path):
    cert = json.loads(path.read_text())
    print(f"\n=== Verifying {path.name} (balanced symbolic certificate for ALL s >= 0, odd & even r) ===")
    m, del_, e, r0, c0 = cert["m"], cert["del"], cert["e"], cert["r0"], cert["c0"]
    m1, m2 = cert["m1"], cert["m2"]
    D, W, h, DW = cert["D"], cert["W"], cert["h"], cert["DW"]
    check((m, m1, m2, del_, e, r0, c0) == (25, 10, 15, 6, 17, 19, 13), '(m, m1, m2, del_, e, r0, c0) == (25, 10, 15, 6, 17, 19, 13)')
    check((D, W, h, DW) == (205, 71, 35, 14555), '(D, W, h, DW) == (205, 71, 35, 14555)')
    check(W == 2 * h + 1 and D * W == DW, 'W == 2 * h + 1 and D * W == DW')
    check(cert["t_min"] == 1 and cert["k0"] == DW, 'cert["t_min"] == 1 and cert["k0"] == DW')

    HL0 = [tuple(xy) for xy in cert["HL0"]]
    HR0 = [tuple(xy) for xy in cert["HR0"]]
    check(len(HL0) == len(set(HL0)) == e == 17, 'len(HL0) == len(set(HL0)) == e == 17')
    check(len(HR0) == len(set(HR0)) == e == 17, 'len(HR0) == len(set(HR0)) == e == 17')
    check(all(0 <= i < m1 and 0 <= j < m2 for i, j in HL0), 'all(0 <= i < m1 and 0 <= j < m2 for i, j in HL0)')
    check(all(0 <= i < m1 and 0 <= j < m2 for i, j in HR0), 'all(0 <= i < m1 and 0 <= j < m2 for i, j in HR0)')
    dX1 = [sum(1 for i, _ in HL0 if i == a) for a in range(m1)]
    dX2 = [sum(1 for _, j in HL0 if j == b) for b in range(m2)]
    dY1 = [sum(1 for i, _ in HR0 if i == a) for a in range(m1)]
    dY2 = [sum(1 for _, j in HR0 if j == b) for b in range(m2)]
    check((dX1, dX2, dY1, dY2) == (cert["dX1"], cert["dX2"], cert["dY1"], cert["dY2"]), '(dX1, dX2, dY1, dY2) == (cert["dX1"], cert["dX2"], cert["dY1"], cert["dY2"])')
    sigX1 = [sum(dX2[j] for i, j in HL0 if i == a) for a in range(m1)]
    sigX2 = [sum(dX1[i] for i, j in HL0 if j == b) for b in range(m2)]
    sigY1 = [sum(dY2[j] for i, j in HR0 if i == a) for a in range(m1)]
    sigY2 = [sum(dY1[i] for i, j in HR0 if j == b) for b in range(m2)]
    check((sigX1, sigX2, sigY1, sigY2) == (cert["sigX1"], cert["sigX2"], cert["sigY1"], cert["sigY2"]), '(sigX1, sigX2, sigY1, sigY2) == (cert["sigX1"], cert["sigX2"], cert["sigY1"], cert["sigY2"])')
    sd2L = sum(x * x for x in dX1) + sum(x * x for x in dX2)
    sd2R = sum(x * x for x in dY1) + sum(x * x for x in dY2)
    check(sd2L == cert["sd2L"] == 92 and sd2R == cert["sd2R"] == 76, 'sd2L == cert["sd2L"] == 92 and sd2R == cert["sd2R"] == 76')
    check(cert["E_quad"] == m * r0 == 475, 'cert["E_quad"] == m * r0 == 475')
    check(cert["T_quad"] == 2 * c0 * e == 442, 'cert["T_quad"] == 2 * c0 * e == 442')
    check(cert["T_lin"] == sd2L + sd2R == 168, 'cert["T_lin"] == sd2L + sd2R == 168')
    check(cert["ratio_num"] == 442 and cert["ratio_den"] == 475, 'cert["ratio_num"] == 442 and cert["ratio_den"] == 475')

    min_sl = 10**9
    min_ulo = 10**9
    min_uhi = 10**9
    max_vu = 0
    max_ef = 0
    for b, p, dX, dY in [(1, m1, dX1, dY1), (2, m2, dX2, dY2)]:
        N = cert[f"N{b}"]
        V, U = cert[f"V{b}"], cert[f"U{b}"]
        E, F = cert[f"E{b}"], cert[f"F{b}"]
        Del = cert[f"Delta{b}"]
        sr = set(tuple(xy) for xy in cert[f"Sr{b}"])
        for mat in (N, V, U, E, F, Del):
            check(len(mat) == p and all(len(row) == p and all(isinstance(v, int) for v in row) for row in mat), 'len(mat) == p and all(len(row) == p and all(isinstance(v, int) for v in row) for row in mat)')
        for i in range(p):
            for j in range(p):
                if (i, j) in sr:
                    check(U[i][j] == 0 and F[i][j] == 0, 'U[i][j] == 0 and F[i][j] == 0')
                else:
                    check(V[i][j] == 0 and E[i][j] == 0, 'V[i][j] == 0 and E[i][j] == 0')
        for i in range(p):
            check(sum(N[i]) == del_ * D, 'sum(N[i]) == del_ * D')
            check(sum(V[i]) == 0 and sum(E[i]) == 0, 'sum(V[i]) == 0 and sum(E[i]) == 0')
            check(sum(dY[j] * V[i][j] for j in range(p)) == W, 'sum(dY[j] * V[i][j] for j in range(p)) == W')
            check(sum(dY[j] * E[i][j] for j in range(p)) == 1, 'sum(dY[j] * E[i][j] for j in range(p)) == 1')
            check(sum(Del[i]) == dX[i], 'sum(Del[i]) == dX[i]')
        for j in range(p):
            check(sum(N[i][j] for i in range(p)) == del_ * D, 'sum(N[i][j] for i in range(p)) == del_ * D')
            check(sum(U[i][j] for i in range(p)) == 0 and sum(F[i][j] for i in range(p)) == 0, 'sum(U[i][j] for i in range(p)) == 0 and sum(F[i][j] for i in range(p)) == 0')
            check(sum(dX[i] * U[i][j] for i in range(p)) == W, 'sum(dX[i] * U[i][j] for i in range(p)) == W')
            check(sum(dX[i] * F[i][j] for i in range(p)) == 1, 'sum(dX[i] * F[i][j] for i in range(p)) == 1')
            check(sum(Del[i][j] for i in range(p)) == dY[j], 'sum(Del[i][j] for i in range(p)) == dY[j]')
        for i in range(p):
            for j in range(p):
                ir = (i, j) in sr
                v = V[i][j] if ir else U[i][j]
                ev = E[i][j] if ir else F[i][j]
                max_vu = max(max_vu, abs(v))
                max_ef = max(max_ef, abs(ev))
                sl_lo = 2 * N[i][j] * W - D * abs(v)
                sl_hi = 2 * (D - N[i][j]) * W - D * abs(v)
                min_sl = min(min_sl, sl_lo, sl_hi)
                u_lo = 2 * (N[i][j] * W + Del[i][j]) - D * abs(v) - 2 * h * abs(ev)
                u_hi = 2 * DW - (2 * (N[i][j] * W + Del[i][j]) + D * abs(v) + 2 * h * abs(ev))
                min_ulo = min(min_ulo, u_lo)
                min_uhi = min(min_uhi, u_hi)
                check(sl_lo >= 1 and sl_hi >= 1 and u_lo >= 0 and u_hi >= 0, 'sl_lo >= 1 and sl_hi >= 1 and u_lo >= 0 and u_hi >= 0')

    check(min_sl == cert["min_cell_sl"] == 1, 'min_sl == cert["min_cell_sl"] == 1')
    check(min_ulo == cert["min_unif_lo"] == 1, 'min_ulo == cert["min_unif_lo"] == 1')
    check(min_uhi == cert["min_unif_hi"] == 4, 'min_uhi == cert["min_unif_hi"] == 4')
    check(max_vu == cert["max_vu"] == 69, 'max_vu == cert["max_vu"] == 69')
    check(max_ef == cert["max_ef"] == 1, 'max_ef == cert["max_ef"] == 1')

    blocks = []
    for b, p, dX, dY, sX, sY in [
        (1, m1, dX1, dY1, sigX1, sigY1),
        (2, m2, dX2, dY2, sigX2, sigY2),
    ]:
        N, Del = cert[f"N{b}"], cert[f"Delta{b}"]
        for i in range(p):
            Tu = D * (e + c0 * dX[i]) - sum(N[i][j] * dY[j] for j in range(p))
            cu = -dX[i] ** 2 - sX[i] - sum(Del[i][j] * dY[j] for j in range(p))
            blocks.append({"grp": f"X{b}", "idx": i, "d": dX[i], "T": Tu, "c": cu})
        for j in range(p):
            Tu = D * (e + c0 * dY[j]) - sum(N[i][j] * dX[i] for i in range(p))
            cu = -dY[j] ** 2 - sY[j] - sum(Del[i][j] * dX[i] for i in range(p))
            blocks.append({"grp": f"Y{b}", "idx": j, "d": dY[j], "T": Tu, "c": cu})
    blocks.sort(key=lambda x: x["T"])
    check(blocks == cert["sorted_blocks"], "Recomputed sorted_blocks disagrees with stored sorted_blocks!")

    min_slope = min(blocks[i + 1]["T"] - blocks[i]["T"] - D for i in range(len(blocks) - 1))
    min_gap_unif = min(
        (blocks[i + 1]["T"] - blocks[i]["T"]) * W + (blocks[i + 1]["c"] - blocks[i]["c"]) - (DW + 2 * h)
        for i in range(len(blocks) - 1)
    )
    check(min_slope == cert["min_block_slope"] == 1, 'min_slope == cert["min_block_slope"] == 1')
    check(min_gap_unif == cert["min_block_gap_unif"] == 1, 'min_gap_unif == cert["min_block_gap_unif"] == 1')
    check(sum(b["T"] for b in blocks) == 3 * 442 * D == 271830, 'sum(b["T"] for b in blocks) == 3 * 442 * D == 271830')
    check(sum(b["c"] for b in blocks) == -3 * 168 == -504, 'sum(b["c"] for b in blocks) == -3 * 168 == -504')
    print(f"  OK symbolic certificate: D={D}, W={W} (DW={DW}), 50 blocks exact, min_slope={min_slope}, min_gap_unif={min_gap_unif}")
    print("  OK for ALL s >= 0 (k = 14555*(s+1)): n=50k, r=19k (odd & even!), |E|=475k^2, T=442k^2-168k < (442/475)|E|")

    # Full-matrix (A^3)_{uu}/2 sanity tests at odd k=3 (N=150) and even k=4 (N=200)
    verify_zero_overlap_full_matrix(cert, k=3)
    verify_zero_overlap_full_matrix(cert, k=4)

    # Full concrete construction & verification of G_0 (odd r) and G_1 (even r)
    verify_concrete_member(cert, s=0)
    verify_concrete_member(cert, s=1)


def main():
    root = pathlib.Path(__file__).resolve().parent
    verify_witnesses(root / "witnesses.json")
    verify_infinite_family(root / "infinite_family_cert.json")
    print("\nALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
