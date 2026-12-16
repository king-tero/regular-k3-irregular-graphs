#!/usr/bin/env python3
"""
Standalone Python 3 (stdlib-only) independent verifier for:
  1. All 19 concrete regular K_3-irregular witnesses in `witnesses.json`:
     - Exact count (19) and strict T < |E| regularities {9..20, 22};
     - Strict McKay graph6 decoding (rejecting invalid lengths, out-of-range
       bytes, nonzero padding bits, and trailing garbage) matching edge lists;
     - Simplicity, r-regularity, exact |E| = n*r/2;
     - Vertex K_3-degrees verified by BOTH O(n^3) triple enumeration AND matrix
       cube diagonal (A^3)_{uu}/2, with 3T = sum t(v) and strictly increasing
       pairwise-distinct t(v);
     - Exact BFS connectivity and all-pairs shortest-path diameter;
     - Exact clique number omega via Tomita-pivoted Bron-Kerbosch;
     - Deterministic bipartition cut verification via stored `cut_L`, checking
       both `approx_max_cut` and `cut_split`;
     - All stored metadata fields (`floor_T`, `gap`, `ratio`, `connected`);
     - Explicit construction of every complement graph G^c (not formula-only),
       verifying regularity, |E|, T, sorted K_3-degrees, connectivity, and
       exact diameter (plus t_bar(v) = 45 - v for G_{22,9}).
  2. Exact symbolic verification of `infinite_family_cert.json` for ALL odd
     tau = 2s + 1 >= 1 (s >= 0, k = 1729 * tau), including recomputation and
     equality assertions on every stored summary field (`sorted_blocks`,
     `min_cell_sl`, `max_vu`, `max_ef`, `sd2L`, `sd2R`, `sigX1..sigY2`, `k0`,
     `E_quad`, `E_lin`, `T_quad`, `T_lin`, `ratio_num`, `ratio_den`, `z_info`).
  3. Exact 145x145 full-matrix (A^3)_{uu}/2 sanity test of Lemma 4.1 (zero-
     overlap linear reduction) + Lemma 4.2 (offset running-sum matrix) + the
     q-split construction using the exact base graphs H_L^(0), H_R^(0).
  4. Full concrete construction of all 306 cells and all 82,993 vertex
     K_3-degrees of the smallest infinite-family graph G_0 (s = 0, k = 1729),
     confirming every row sum, column sum, weighted sum, T, |E|, and pairwise
     distinctness of all 82,993 values.
"""
from collections import deque
from fractions import Fraction
import json
import math
import pathlib
import random
import sys
import time

EXPECTED_NR = [
    (22, 9), (24, 9), (23, 10), (24, 10), (26, 10),
    (28, 11), (28, 12), (32, 13), (32, 14), (34, 14),
    (36, 15), (38, 16), (40, 17), (42, 18), (44, 19),
    (44, 20), (46, 20), (48, 20), (50, 22),
]
EXPECTED_STRICT_R = [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22]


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
    # McKay spec requires all trailing padding bits to be 0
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
        # Pivot u in P | X maximizing |N(u) & P|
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
    # Method 1: explicit unordered triple enumeration (i < j < k)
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
    assert sum(td_triple) == 3 * tri_count

    # Method 2: (A^3)_{uu} / 2 where (A^2)_{uv} = |N(u) & N(v)|
    td_cube = [0] * n
    for u in range(n):
        au = adj_masks[u]
        s = 0
        for v in range(n):
            if (au >> v) & 1:
                s += (au & adj_masks[v]).bit_count()
        assert s % 2 == 0
        td_cube[u] = s // 2

    assert td_triple == td_cube, f"Triple vs A^3/2 mismatch: {td_triple} vs {td_cube}"
    return td_triple, tri_count


def verify_witnesses(path: pathlib.Path):
    ws = json.loads(path.read_text())
    assert isinstance(ws, list) and len(ws) == len(EXPECTED_NR), (
        f"Expected {len(EXPECTED_NR)} witnesses, got {len(ws)}"
    )
    print(f"=== Verifying {len(ws)} witnesses in {path.name} ===")
    ws_sorted = sorted(ws, key=lambda x: (x["r"], x["n"]))
    got_nr = [(w["n"], w["r"]) for w in ws_sorted]
    assert got_nr == EXPECTED_NR, f"Witness (n, r) list mismatch: {got_nr} vs {EXPECTED_NR}"

    strict_rs = set()
    for w in ws_sorted:
        n, r, E, T = w["n"], w["r"], w["E"], w["T"]
        assert isinstance(n, int) and isinstance(r, int) and n >= 2 and 1 <= r < n
        assert E == n * r // 2 and (n * r) % 2 == 0
        assert 2 * r <= n <= 3 * r + 1, f"Outside window for {(n, r)}"

        # Edge list checks (simplicity, uniqueness, canonical ordering)
        raw_edges = w["edges_sorted_by_td"]
        assert len(raw_edges) == E
        edges = []
        seen_e = set()
        for pair in raw_edges:
            assert len(pair) == 2
            u, v = pair
            assert isinstance(u, int) and isinstance(v, int)
            assert 0 <= u < n and 0 <= v < n and u != v
            e = (u, v) if u < v else (v, u)
            assert e not in seen_e, f"Duplicate edge {e} in {(n, r)}"
            seen_e.add(e)
            edges.append(e)
        edges.sort()

        # Strict graph6 round-trip
        gn, gedges = decode_graph6_strict(w["graph6"])
        assert gn == n and gedges == edges, f"graph6 mismatch for {(n, r)}"

        # Adjacency structures & regularity
        adj_masks = [0] * n
        adj_lists = [[] for _ in range(n)]
        for u, v in edges:
            adj_masks[u] |= 1 << v
            adj_masks[v] |= 1 << u
            adj_lists[u].append(v)
            adj_lists[v].append(u)
        assert all(m.bit_count() == r for m in adj_masks), f"Not {r}-regular for {(n, r)}"

        # Dual triangle-degree check (triple enum + A^3/2) & strict K3-irregularity
        td, tri_count = triangle_degrees_triple_and_cube(n, adj_masks)
        assert tri_count == T, f"T mismatch for {(n, r)}: {tri_count} vs {T}"
        assert td == w["sorted_td"], f"sorted_td mismatch for {(n, r)}"
        assert all(td[i] < td[i + 1] for i in range(n - 1)), f"Not strictly increasing td for {(n, r)}"
        assert T <= E and 4 * E + n <= 6 * T
        if T < E:
            strict_rs.add(r)

        # Stored arithmetic metadata fields
        floor_T = (n * (n - 1) + 5) // 6
        assert w["floor_T"] == floor_T, f"floor_T mismatch for {(n, r)}"
        assert w["gap"] == T - E, f"gap mismatch for {(n, r)}"
        assert isinstance(w["ratio"], (int, float)) and abs(w["ratio"] - T / E) < 1e-6, (
            f"ratio mismatch for {(n, r)}: {w['ratio']} vs {T / E}"
        )

        # BFS connectivity & exact diameter
        conn, diam = bfs_connected_diameter(n, adj_lists)
        assert conn is True and w["connected"] is True
        assert diam == w["diameter"], f"diameter mismatch for {(n, r)}: {diam} vs {w['diameter']}"

        # Exact clique number via Bron-Kerbosch
        om = exact_clique_number(n, adj_masks)
        assert om == w["omega"], f"omega mismatch for {(n, r)}: {om} vs {w['omega']}"

        # Exact deterministic bipartition cut verification via stored cut_L
        assert "cut_L" in w, f"Missing cut_L partition for {(n, r)}"
        cut_L = w["cut_L"]
        assert isinstance(cut_L, list) and all(isinstance(u, int) and 0 <= u < n for u in cut_L)
        Lset = set(cut_L)
        assert len(Lset) == len(cut_L), f"Duplicate vertex in cut_L for {(n, r)}"
        cut_val = sum(1 for u, v in edges if (u in Lset) != (v in Lset))
        assert cut_val == w["approx_max_cut"], (
            f"cut_L achieves {cut_val}, expected {w['approx_max_cut']} for {(n, r)}"
        )
        assert sorted([len(Lset), n - len(Lset)]) == sorted(w["cut_split"]), (
            f"cut_split mismatch for {(n, r)}: {(len(Lset), n - len(Lset))} vs {w['cut_split']}"
        )

        # Explicit complement graph construction (NOT formula-only)
        full = (1 << n) - 1
        c_masks = [full ^ adj_masks[u] ^ (1 << u) for u in range(n)]
        c_lists = [[v for v in range(n) if (c_masks[u] >> v) & 1] for u in range(n)]
        c_r = n - 1 - r
        c_E = n * c_r // 2
        assert all(m.bit_count() == c_r for m in c_masks)
        c_td, c_T = triangle_degrees_triple_and_cube(n, c_masks)
        c_conn, c_diam = bfs_connected_diameter(n, c_lists)
        assert c_conn is True and c_diam == 2
        # Cross-check Nair-Vijayakumar identity on every vertex
        nv_const = (n - 1) * (n - 2) // 2 - 3 * r * (n - r - 1) // 2
        assert all(c_td[u] + td[u] == nv_const for u in range(n))
        comp = w["complement"]
        assert comp["r"] == c_r and comp["E"] == c_E and comp["T"] == c_T
        assert comp["connected"] is c_conn
        assert comp["sorted_td"] == sorted(c_td)
        if (n, r) == (22, 9):
            assert c_td == [45 - v for v in range(22)] and c_r == 12 and c_E == 132 and c_T == 253

        fr = Fraction(T, E)
        print(
            f"  OK ({n:2d},{r:2d}): |E|={E:3d}, T={T:3d}, T-|E|={T-E:+3d}, "
            f"T/|E|={str(fr):>7s} ({T/E:.4f}), diam={diam}, omega={om}, "
            f"cut={cut_val}/{E} {tuple(w['cut_split'])}, td=[{td[0]}..{td[-1]}], "
            f"G^c: r={c_r} T={c_T} diam={c_diam}"
        )

    assert sorted(strict_rs) == EXPECTED_STRICT_R, (
        f"Strict regularities mismatch: {sorted(strict_rs)} vs {EXPECTED_STRICT_R}"
    )
    print(f"All {len(ws)} witnesses PASSED! Strict T < |E| regularities: {sorted(strict_rs)}")


def rs_col_sums(k: int, P0: int, row_sums):
    """Exact column sums of offset running-sum matrix R(k, P0; row_sums) by cell definition."""
    assert len(row_sums) == k
    tot = sum(row_sums)
    c, rem = divmod(tot, k)
    col = [0] * k
    # Verify exact telescoping formula and also build row-by-row via difference array (O(k))
    diff = [0] * (k + 1)
    P = P0 % k
    for r in row_sums:
        assert 0 <= r <= k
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
    cur = 0
    for y in range(k):
        cur += diff[y]
        col[y] = cur
        exp = c + (1 if (y - P0) % k < rem else 0)
        assert cur == exp
    return col


def verify_zero_overlap_145(cert):
    """
    Exact 145x145 full-matrix (A^3)_{uu}/2 sanity test of Lemma 4.1 (zero-overlap
    linear reduction) + Lemma 4.2 (offset running-sum matrix) + the q-split,
    using the exact base bipartite graphs H_L^(0) and H_R^(0) at k = 3 (n = 145).
    """
    m1, m2 = cert["m1"], cert["m2"]
    HL0 = [tuple(e) for e in cert["HL0"]]
    HR0 = [tuple(e) for e in cert["HR0"]]
    k = 3
    q = 1  # 0 < q < k
    nL = (m1 + m2) * k  # 72
    nR = (m1 + m2) * k + 1  # 73
    N = nL + nR  # 145
    assert N == 145

    def id_X1(i, x): return i * k + x
    def id_X2(i, x): return m1 * k + i * k + x
    def id_Y1(j, y): return nL + j * k + y
    def id_Y2(j, y): return nL + m1 * k + j * k + y
    id_Z = N - 1

    rng = random.Random(20261216)

    def build_rs_matrix(P0, rseq):
        P = P0
        mat = [[0] * k for _ in range(k)]
        for x in range(k):
            rx = rseq[x]
            assert 0 <= rx <= k
            for y in range(k):
                if (y - P) % k < rx:
                    mat[x][y] = 1
            P += rx
        # Verify Lemma 4.2 directly on explicit k x k entries
        c, rem = divmod(sum(rseq), k)
        for x in range(k):
            assert sum(mat[x]) == rseq[x]
        for y in range(k):
            assert sum(mat[x][y] for x in range(k)) == c + (1 if (y - P0) % k < rem else 0)
        return mat

    # Build M (nL x nR) block-diagonal with checkerboard rsMat + q-split on block 2
    M = [[0] * nR for _ in range(nL)]
    for i in range(m1):
        for j in range(m1):
            rseq = [rng.randint(0, k) for _ in range(k)]
            # adjust total sum mod k to 0 on non-q-split cells
            s = sum(rseq) % k
            if s:
                for x in range(k):
                    if rseq[x] >= s:
                        rseq[x] -= s; break
            mat = build_rs_matrix(0, rseq)
            is_row = ((i + j) % 2 == 0)
            for x in range(k):
                for y in range(k):
                    M[id_X1(i, x)][id_Y1(j, y) - nL] = mat[x][y] if is_row else mat[y][x]

    for i in range(m2):
        for j in range(m2):
            if j == 0 and i == 0:
                rseq = [1 + (1 if x >= k - q else 0) for x in range(k)]
                mat = build_rs_matrix(0, rseq)
                is_row = True
            elif j == 0 and i == 6:
                rseq = [1 + (1 if x >= q else 0) for x in range(k)]
                mat = build_rs_matrix(q, rseq)
                is_row = True
            else:
                rseq = [rng.randint(0, k) for _ in range(k)]
                s = sum(rseq) % k
                if s:
                    for x in range(k):
                        if rseq[x] >= s:
                            rseq[x] -= s; break
                mat = build_rs_matrix(0, rseq)
                is_row = ((i + j) % 2 == 0)
            for x in range(k):
                for y in range(k):
                    M[id_X2(i, x)][id_Y2(j, y) - nL] = mat[x][y] if is_row else mat[y][x]

    # Column for z* using exact q-split from cert
    for i in cert["z_info"]["S_base"]:
        for x in range(k):
            M[id_X2(i, x)][id_Z - nL] = 1
    for x in range(k):
        if x < k - q:
            M[id_X2(0, x)][id_Z - nL] = 1
        if x < q:
            M[id_X2(6, x)][id_Z - nL] = 1

    # Verify zero-overlap condition directly
    sigL = [1] * (m1 * k) + [2] * (m2 * k)
    sigR = [1] * (m1 * k) + [2] * (m2 * k + 1)
    for u in range(nL):
        for v in range(nR):
            if M[u][v]:
                assert sigL[u] == sigR[v]

    # Build full 145x145 adjacency bitmasks and internal graphs H_L, H_R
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

    # Check Lemma 4.1(i) & (ii) against exact (A^3)_{uu}/2 on all 145 vertices
    cL = [sum(M[u]) for u in range(nL)]
    cR = [sum(M[u][v] for u in range(nL)) for v in range(nR)]
    dL = [len(nbrL[u]) for u in range(nL)]
    dR = [len(nbrR[v]) for v in range(nR)]
    EL = len(HL0) * k
    ER = len(HR0) * k
    for u in range(N):
        au = adj[u]
        assert not ((au >> u) & 1)
        deg = au.bit_count()
        s = 0
        m = au
        while m:
            lb = m & -m
            w = lb.bit_length() - 1
            m ^= lb
            s += (au & adj[w]).bit_count()
        assert s % 2 == 0
        td_exact = s // 2
        if u < nL:
            assert deg == dL[u] + nR - cL[u]
            mdr = sum(M[u][v] * dR[v] for v in range(nR))
            td_form = ER + dL[u] * (nR - cL[u]) - sum(cL[w] for w in nbrL[u]) - mdr
            assert td_exact == td_form
        else:
            v = u - nL
            assert deg == dR[v] + nL - cR[v]
            mtdl = sum(M[w][v] * dL[w] for w in range(nL))
            td_form = EL + dR[v] * (nL - cR[v]) - sum(cR[w] for w in nbrR[v]) - mtdl
            assert td_exact == td_form
    print("  OK 145x145 full-matrix (A^3)_{uu}/2 check of Lemmas 4.1 & 4.2 + q-split!")


def verify_infinite_family(path: pathlib.Path):
    cert = json.loads(path.read_text())
    print(f"\n=== Verifying {path.name} (symbolic for ALL odd tau = 2s + 1 >= 1) ===")
    m, del_, r0, c0 = cert["m"], cert["del"], cert["r0"], cert["c0"]
    m1, m2 = cert["m1"], cert["m2"]
    D, W, h = cert["D"], cert["W"], cert["h"]
    DW = D * W
    assert (m, del_, r0, c0, m1, m2) == (24, 6, 18, 12, 9, 15)
    assert (D, W, h, DW) == (91, 19, 9, 1729)
    assert W == 2 * h + 1 and D % 2 == 1 and W % 2 == 1
    assert cert["t_min"] == 1 and cert["s0"] == 0 and cert["k0"] == DW

    # Base graphs H_L^(0), H_R^(0)
    HL0 = [tuple(e) for e in cert["HL0"]]
    HR0 = [tuple(e) for e in cert["HR0"]]
    assert len(HL0) == len(set(HL0)) == cert["eL"] == 13
    assert len(HR0) == len(set(HR0)) == cert["eR"] == 22
    assert all(0 <= i < m1 and 0 <= j < m2 for i, j in HL0)
    assert all(0 <= i < m1 and 0 <= j < m2 for i, j in HR0)
    dX1 = [sum(1 for i, _ in HL0 if i == a) for a in range(m1)]
    dX2 = [sum(1 for _, j in HL0 if j == b) for b in range(m2)]
    dY1 = [sum(1 for i, _ in HR0 if i == a) for a in range(m1)]
    dY2 = [sum(1 for _, j in HR0 if j == b) for b in range(m2)]
    assert (dX1, dX2, dY1, dY2) == (cert["dX1"], cert["dX2"], cert["dY1"], cert["dY2"])
    sigX1 = [sum(dX2[j] for i, j in HL0 if i == a) for a in range(m1)]
    sigX2 = [sum(dX1[i] for i, j in HL0 if j == b) for b in range(m2)]
    sigY1 = [sum(dY2[j] for i, j in HR0 if i == a) for a in range(m1)]
    sigY2 = [sum(dY1[i] for i, j in HR0 if j == b) for b in range(m2)]
    assert (sigX1, sigX2, sigY1, sigY2) == (cert["sigX1"], cert["sigX2"], cert["sigY1"], cert["sigY2"])
    sd2L = sum(x * x for x in dX1) + sum(x * x for x in dX2)
    sd2R = sum(x * x for x in dY1) + sum(x * x for x in dY2)
    assert sd2L == cert["sd2L"] == 62 and sd2R == cert["sd2R"] == 132
    assert cert["E_quad"] == 432 and cert["E_lin"] == 9
    assert cert["T_quad"] == c0 * (len(HL0) + len(HR0)) == 420
    assert cert["T_lin"] == len(HL0) + sd2L + sd2R == 207
    assert cert["ratio_num"] == 35 and cert["ratio_den"] == 36
    assert 36 * 420 == 35 * 432

    # q-split config
    z = cert["z_info"]
    assert z == {"S_base": [1, 2, 3, 4, 5], "j0": 0, "i0": 0, "i1": 6, "q_num": 50, "Tz": 1133, "margin_2": 1}
    S_base, j0, i0, i1, q_num = z["S_base"], z["j0"], z["i0"], z["i1"], z["q_num"]
    assert dY2[j0] == 0 and dX2[i0] == 0 and dX2[i1] == 1
    assert all(dX2[i] == 0 for i in S_base)
    assert (i0 + j0) % 2 == 0 and (i1 + j0) % 2 == 0
    assert len(S_base) + 1 == del_ and 0 < q_num < D

    # Verify (C1)-(C4) on both blocks AND recompute min_cell_sl, max_vu, max_ef
    min_sl = 10**9
    max_vu = 0
    max_ef = 0
    for b, p, dX, dY in [(1, m1, dX1, dY1), (2, m2, dX2, dY2)]:
        N = cert[f"N{b}"]
        V, U = cert[f"V{b}"], cert[f"U{b}"]
        E, F = cert[f"E{b}"], cert[f"F{b}"]
        Del = cert[f"Del{b}"]
        is_row = cert[f"is_row_{b}"]
        for mat in (N, V, U, E, F, Del, is_row):
            assert len(mat) == p and all(len(row) == p and all(isinstance(v, int) for v in row) for row in mat)
        # Exact checkerboard & disjoint supports
        for i in range(p):
            for j in range(p):
                ir = 1 if (i + j) % 2 == 0 else 0
                assert is_row[i][j] == ir
                if ir:
                    assert U[i][j] == 0 and F[i][j] == 0
                else:
                    assert V[i][j] == 0 and E[i][j] == 0
        # (C1) Doubly constant base
        for i in range(p):
            assert sum(N[i]) == del_ * D
        for j in range(p):
            assert sum(N[i][j] for i in range(p)) == del_ * D
        # (C2) Two-scale slopes
        for i in range(p):
            assert sum(V[i]) == 0 and sum(E[i]) == 0
            assert sum(dY[j] * V[i][j] for j in range(p)) == W
            assert sum(dY[j] * E[i][j] for j in range(p)) == 1
        for j in range(p):
            assert sum(U[i][j] for i in range(p)) == 0 and sum(F[i][j] for i in range(p)) == 0
            assert sum(dX[i] * U[i][j] for i in range(p)) == W
            assert sum(dX[i] * F[i][j] for i in range(p)) == 1
        # (C3) Constant offsets
        for i in range(p):
            exp_r = dX[i] + 1 if b == 1 else dX[i] + (0 if (i in S_base or i in (i0, i1)) else 1)
            assert sum(Del[i]) == exp_r
        for j in range(p):
            exp_c = dY[j] - (1 if (b == 2 and j == j0) else 0)
            assert sum(Del[i][j] for i in range(p)) == exp_c
        # (C4) Cell validity for all odd tau >= 1
        for i in range(p):
            for j in range(p):
                v = V[i][j] if is_row[i][j] else U[i][j]
                e = E[i][j] if is_row[i][j] else F[i][j]
                eps = 1 if (b == 2 and j == j0 and i in (i0, i1)) else 0
                max_vu = max(max_vu, abs(v))
                max_ef = max(max_ef, abs(e))
                sl_lo = 2 * N[i][j] * W - D * abs(v)
                sl_hi = 2 * (D - N[i][j]) * W - D * abs(v)
                min_sl = min(min_sl, sl_lo, sl_hi)
                assert sl_lo > 0 and sl_hi > 0
                assert 2 * (N[i][j] * W + Del[i][j]) - (D - 1) * abs(v) - 2 * h * abs(e) >= 0
                assert 2 * (N[i][j] * W + Del[i][j] + eps) + (D - 1) * abs(v) + 2 * h * abs(e) <= 2 * DW

    assert min_sl == cert["min_cell_sl"] == 23
    assert max_vu == cert["max_vu"] == 17
    assert max_ef == cert["max_ef"] == 1

    # (C5) Recompute all 49 blocks, verify strict separation AND equality with stored sorted_blocks
    eL, eR = len(HL0), len(HR0)
    blocks = []
    for b, p, dX, dY, sX, sY in [
        (1, m1, dX1, dY1, sigX1, sigY1),
        (2, m2, dX2, dY2, sigX2, sigY2),
    ]:
        N, Del = cert[f"N{b}"], cert[f"Del{b}"]
        for i in range(p):
            Tu = D * (eR + c0 * dX[i]) - sum(N[i][j] * dY[j] for j in range(p))
            cu = -dX[i] - dX[i] ** 2 - sX[i] - sum(Del[i][j] * dY[j] for j in range(p))
            blocks.append({"T": Tu, "lo_c": cu, "hi_c": cu, "is_z": False, "grp": f"X{b}", "idx": i, "d": dX[i]})
        for j in range(p):
            Tu = D * (eL + c0 * dY[j]) - sum(N[i][j] * dX[i] for i in range(p))
            cu = -dY[j] ** 2 - sY[j] - sum(Del[i][j] * dX[i] for i in range(p))
            lo_c = cu - (1 if (b == 2 and j == j0) else 0)
            blocks.append({"T": Tu, "lo_c": lo_c, "hi_c": cu, "is_z": False, "grp": f"Y{b}", "idx": j, "d": dY[j]})
    Tz = D * eL - q_num
    assert Tz == z["Tz"] == 1133
    blocks.append({"T": Tz, "lo_c": 0, "hi_c": 0, "is_z": True, "grp": "Z", "idx": 0, "d": 0})
    blocks.sort(key=lambda x: x["T"])
    assert blocks == cert["sorted_blocks"], "Recomputed sorted_blocks disagrees with stored sorted_blocks!"

    for idx in range(len(blocks) - 1):
        a, b = blocks[idx], blocks[idx + 1]
        ha = 0 if a["is_z"] else 1
        hb = 0 if b["is_z"] else 1
        slope = 2 * (b["T"] - a["T"]) - (ha + hb) * D
        assert slope >= 1, f"Non-positive slope margin between {a} and {b}: {slope}"
        lhs = 2 * (a["T"] * W + a["hi_c"]) + ha * (DW - 1) + 2
        rhs = 2 * (b["T"] * W + b["lo_c"]) - hb * (DW - 1)
        assert lhs <= rhs, f"Block overlap at tau=1 between {a} and {b}"
    # Verify exact block-sum identities
    non_z = [b for b in blocks if not b["is_z"]]
    assert sum(b["T"] for b in non_z) == 3 * 420 * D == 114660
    assert D * sum(b["hi_c"] for b in non_z) + Tz - (D - q_num) == -3 * 207 * D == -56511
    print(f"  OK symbolic certificate: D={D}, W={W} (DW={DW}), tau_min=1, min_cell_sl={min_sl}, 49 blocks exact")
    print(f"  OK for ALL s >= 0 (k = 1729*(2s+1)): n=48k+1, r=18k, |E|=432k^2+9k, T=420k^2-207k < (35/36)|E|")

    # 145x145 full-matrix sanity test of Lemmas 4.1, 4.2, and q-split
    verify_zero_overlap_145(cert)

    # Full concrete verification of G_0 (s = 0, tau = 1, k = 1729, n = 82,993)
    t0 = time.perf_counter()
    k = DW
    Ma = (D - 1) // 2
    H = (k - 1) // 2
    q = q_num * W
    ax = [x // W - Ma for x in range(k)]
    bx = [x % W - h for x in range(k)]
    assert all(W * ax[x] + bx[x] == x - H for x in range(k))
    assert sum(ax) == 0 and sum(bx) == 0

    all_td = []
    for b, p, dX, dY, sX, sY in [
        (1, m1, dX1, dY1, sigX1, sigY1),
        (2, m2, dX2, dY2, sigX2, sigY2),
    ]:
        N, V, U = cert[f"N{b}"], cert[f"V{b}"], cert[f"U{b}"]
        E, F, Del = cert[f"E{b}"], cert[f"F{b}"], cert[f"Del{b}"]
        is_row = cert[f"is_row_{b}"]
        row_c = [[0] * k for _ in range(p)]
        row_w = [[0] * k for _ in range(p)]
        col_c = [[0] * k for _ in range(p)]
        col_w = [[0] * k for _ in range(p)]
        for i in range(p):
            for j in range(p):
                base = N[i][j] * W + Del[i][j]
                if is_row[i][j]:
                    v, e = V[i][j], E[i][j]
                    if b == 2 and j == j0 and i == i0:
                        rseq = [base + v * ax[x] + e * bx[x] + (1 if x >= k - q else 0) for x in range(k)]
                        P0 = 0
                    elif b == 2 and j == j0 and i == i1:
                        rseq = [base + v * ax[x] + e * bx[x] + (1 if x >= q else 0) for x in range(k)]
                        P0 = q
                    else:
                        rseq = [base + v * ax[x] + e * bx[x] for x in range(k)]
                        P0 = 0
                    cseq = rs_col_sums(k, P0, rseq)
                else:
                    u, f = U[i][j], F[i][j]
                    cseq = [base + u * ax[y] + f * bx[y] for y in range(k)]
                    rseq = rs_col_sums(k, 0, cseq)
                dyj, dxi = dY[j], dX[i]
                rci, rwi = row_c[i], row_w[i]
                ccj, cwj = col_c[j], col_w[j]
                for zidx in range(k):
                    rv = rseq[zidx]; cv = cseq[zidx]
                    rci[zidx] += rv; ccj[zidx] += cv
                    if dyj: rwi[zidx] += dyj * rv
                    if dxi: cwj[zidx] += dxi * cv
        # Add z* column on block 2
        if b == 2:
            for i in S_base:
                rci = row_c[i]
                for x in range(k): rci[x] += 1
            for x in range(k - q): row_c[i0][x] += 1
            for x in range(q): row_c[i1][x] += 1
        # Check exact regularity & collect all K_3-degrees
        for i in range(p):
            exp_cL = del_ * k + 1 + dX[i]
            assert all(v == exp_cL for v in row_c[i])
            pref = eR * k + dX[i] * (c0 * k - 1 - dX[i]) - sX[i]
            for x in range(k):
                all_td.append(pref - row_w[i][x])
        for j in range(p):
            exp_cR = del_ * k + dY[j]
            assert all(v == exp_cR for v in col_c[j])
            pref = eL * k + dY[j] * (c0 * k - dY[j]) - sY[j]
            for y in range(k):
                all_td.append(pref - col_w[j][y])
    # Add z*
    assert len(S_base) * k + (k - q) + q == del_ * k
    all_td.append(eL * k - q)

    n0 = 48 * k + 1
    r0_val = 18 * k
    E0 = n0 * r0_val // 2
    assert len(all_td) == n0 == 82993
    assert min(all_td) == 561 and max(all_td) == 105471
    assert len(set(all_td)) == n0, "Duplicate K_3-degree in G_0!"
    s_td = sum(all_td)
    assert s_td % 3 == 0
    T0 = s_td // 3
    assert E0 == 1291454073 and T0 == 1255207317
    assert 36 * T0 == 35 * E0 - 7767 * k < 35 * E0
    dt = time.perf_counter() - t0
    print(
        f"  OK concrete G_0 ({dt:.2f}s): n={n0:,}, r={r0_val:,}, |E|={E0:,}, T={T0:,}, "
        f"T/|E|={T0/E0:.8f}, td in [{min(all_td)}..{max(all_td)}], ALL {n0:,} DISTINCT!"
    )


def main():
    root = pathlib.Path(__file__).resolve().parent
    verify_witnesses(root / "witnesses.json")
    verify_infinite_family(root / "infinite_family_cert.json")
    print("\nALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
