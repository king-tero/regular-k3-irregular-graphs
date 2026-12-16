#!/usr/bin/env python3
"""
Standalone zero-dependency Python verifier for:
  1. All 19 regular K3-irregular witnesses in `witnesses.json`
     (simplicity, regularity, exact K3-degrees, T, |E|, BFS connectivity/diameter,
      complement formula, and exact graph6 round-trip).
  2. Complete symbolic + concrete verification of the infinite-family certificate
     in `infinite_family_cert.json` (conditions (C1)-(C5) for all odd t >= 1,
     exact polynomial identities for |E(G_s)| and T(G_s), and full cell-by-cell
     running-sum verification of all 82,993 vertices of G_0).

Usage: python3 verify_k3.py [--skip-g0]
"""
import json, pathlib, sys
from collections import deque

BASE = pathlib.Path(__file__).resolve().parent


def decode_graph6(g6: str):
    b = [ord(c) - 63 for c in g6]
    assert all(0 <= x < 64 for x in b), f"Invalid graph6 char in {g6}"
    if b[0] <= 62:
        n, idx = b[0], 1
    else:
        n = (b[1] << 12) | (b[2] << 6) | b[3]
        idx = 4
    bits = []
    for x in b[idx:]:
        for sh in range(5, -1, -1):
            bits.append((x >> sh) & 1)
    edges = []
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                edges.append((i, j))
            k += 1
    return n, sorted(edges)


def bfs_diameter(n, adj):
    diam = 0
    for s in range(n):
        dist = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if dist[w] == -1:
                    dist[w] = dist[u] + 1
                    q.append(w)
        if any(d == -1 for d in dist):
            return None
        diam = max(diam, max(dist))
    return diam


def verify_witnesses():
    ws = json.load(open(BASE / "witnesses.json"))
    print(f"=== Verifying {len(ws)} witnesses in witnesses.json ===")
    strict_rs = set()
    for w in sorted(ws, key=lambda x: (x["r"], x["n"])):
        n, r, E, T = w["n"], w["r"], w["E"], w["T"]
        edges = sorted((min(u, v), max(u, v)) for u, v in w["edges_sorted_by_td"])
        assert len(edges) == len(set(edges)) == E == n * r // 2
        assert all(0 <= u < v < n for u, v in edges)

        # Round-trip graph6 check
        gn, gedges = decode_graph6(w["graph6"])
        assert gn == n and gedges == edges, f"graph6 mismatch on ({n},{r})"

        # Exact adjacency & K3-degrees
        adj = [set() for _ in range(n)]
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)
        assert all(len(adj[u]) == r for u in range(n)), f"Not {r}-regular"
        td = [
            sum(1 for a in adj[u] for b in adj[u] if a < b and b in adj[a])
            for u in range(n)
        ]
        assert td == w["sorted_td"]
        assert all(td[i] < td[i + 1] for i in range(n - 1)), "Not K3-irregular / sorted"
        assert sum(td) == 3 * T and T <= E
        if T < E:
            strict_rs.add(r)

        # Connectivity, diameter, and complement formula
        diam = bfs_diameter(n, adj)
        assert diam == w["diameter"], f"Diameter mismatch on ({n},{r})"
        c_const = (n - 1) * (n - 2) // 2 - 3 * r * (n - r - 1) // 2
        ctd = sorted(c_const - x for x in td)
        assert ctd == w["complement"]["sorted_td"]
        assert sum(ctd) == 3 * w["complement"]["T"]

        # Verify universal bounds from Theorem 1.3
        assert 2 * r <= n <= 3 * r + 1
        assert 3 * T >= 2 * E
        print(f"  OK ({n:2d},{r:2d}): |E|={E:3d}, T={T:3d}, T-|E|={T-E:+4d}, T/|E|={T/E:.4f}, diam={diam}, td=[{td[0]}..{td[-1]}]")
    print(f"All {len(ws)} witnesses PASSED! Strict T < |E| regularities: {sorted(strict_rs)}\n")


def verify_infinite_family(check_g0=True):
    c = json.load(open(BASE / "infinite_family_cert.json"))
    print("=== Verifying infinite_family_cert.json (symbolic for ALL odd t >= 1) ===")
    m, dl, r0, c0 = c["m"], c["del"], c["r0"], c["c0"]
    m1, m2, eL, eR = c["m1"], c["m2"], c["eL"], c["eR"]
    D, W, h, t_min = c["D"], c["W"], c["h"], c["t_min"]
    z = c["z_info"]
    q_num, j0, i0, i1, Tz = z["q_num"], z["j0"], z["i0"], z["i1"], z["Tz"]
    S_base = set(z["S_base"])

    assert m == m1 + m2 and r0 == m - dl and c0 == m - 2 * dl and r0 == 2 * m1
    assert eR - eL == m1 and D % 2 == 1 and W == 2 * h + 1 and t_min % 2 == 1
    assert 0 < q_num < D and len(S_base) == dl - 1
    assert i0 != i1 and i0 not in S_base and i1 not in S_base

    # Base bipartite graphs H_L^(0), H_R^(0)
    def check_bip(edges, dA, dB, sigA, sigB, e_exp):
        assert len(edges) == len(set(map(tuple, edges))) == e_exp
        gA, gB = [0] * len(dA), [0] * len(dB)
        sA, sB = [0] * len(dA), [0] * len(dB)
        for i, j in edges:
            assert 0 <= i < len(dA) and 0 <= j < len(dB)
            gA[i] += 1; gB[j] += 1
            sA[i] += dB[j]; sB[j] += dA[i]
        assert gA == dA and gB == dB and sA == sigA and sB == sigB

    check_bip(c["HL0"], c["dX1"], c["dX2"], c["sigX1"], c["sigX2"], eL)
    check_bip(c["HR0"], c["dY1"], c["dY2"], c["sigY1"], c["sigY2"], eR)

    # Check (C1)-(C4) on both blocks
    assert c["dY2"][j0] == 0 and c["dX2"][i0] == 0 and c["dX2"][i1] == 1
    assert (i0 + j0) % 2 == 0 and (i1 + j0) % 2 == 0
    assert Tz == D * (eL - sum(c["dX2"][i] for i in S_base)) - q_num

    blocks = []
    min_sl = 10**9
    for b, sfx in [(1, "1"), (2, "2")]:
        dX, dY = c[f"dX{sfx}"], c[f"dY{sfx}"]
        sigX, sigY = c[f"sigX{sfx}"], c[f"sigY{sfx}"]
        N, V, U = c[f"N{sfx}"], c[f"V{sfx}"], c[f"U{sfx}"]
        E, F, Dl = c[f"E{sfx}"], c[f"F{sfx}"], c[f"Del{sfx}"]
        isR = c[f"is_row_{sfx}"]
        p = len(dX)
        assert all(isR[i][j] == (1 if (i + j) % 2 == 0 else 0) for i in range(p) for j in range(p))
        for i in range(p):
            assert sum(N[i]) == dl * D
            r_off = 1 if (b == 1 or i not in (S_base | {i0, i1})) else 0
            assert sum(Dl[i]) == dX[i] + r_off
            assert all(V[i][j] == 0 and E[i][j] == 0 for j in range(p) if not isR[i][j])
            assert sum(V[i]) == 0 and sum(dY[j] * V[i][j] for j in range(p)) == W
            assert sum(E[i]) == 0 and sum(dY[j] * E[i][j] for j in range(p)) == 1
            Ti = D * (eR + c0 * dX[i]) - sum(N[i][j] * dY[j] for j in range(p))
            ci = -dX[i] - dX[i] ** 2 - sigX[i] - sum(Dl[i][j] * dY[j] for j in range(p))
            blocks.append((Ti, ci, ci, False, f"X{b}[{i}]"))
        for j in range(p):
            assert sum(N[i][j] for i in range(p)) == dl * D
            c_off = -1 if (b == 2 and j == j0) else 0
            assert sum(Dl[i][j] for i in range(p)) == dY[j] + c_off
            assert all(U[i][j] == 0 and F[i][j] == 0 for i in range(p) if isR[i][j])
            assert sum(U[i][j] for i in range(p)) == 0 and sum(dX[i] * U[i][j] for i in range(p)) == W
            assert sum(F[i][j] for i in range(p)) == 0 and sum(dX[i] * F[i][j] for i in range(p)) == 1
            Tj = D * (eL + c0 * dY[j]) - sum(N[i][j] * dX[i] for i in range(p))
            cj = -dY[j] ** 2 - sigY[j] - sum(Dl[i][j] * dX[i] for i in range(p))
            lo_sh = -1 if (b == 2 and j == j0) else 0
            blocks.append((Tj, cj + lo_sh, cj, False, f"Y{b}[{j}]"))
        for i in range(p):
            for j in range(p):
                v = V[i][j] if isR[i][j] else U[i][j]
                e = E[i][j] if isR[i][j] else F[i][j]
                ex = 1 if (b == 2 and j == j0 and i in (i0, i1)) else 0
                sl_lo = 2 * N[i][j] * W - D * abs(v)
                sl_hi = 2 * (D - N[i][j]) * W - D * abs(v)
                assert sl_lo >= 1 and sl_hi >= 1
                min_sl = min(min_sl, sl_lo, sl_hi)
                assert 2 * (N[i][j] * W * t_min + Dl[i][j]) - (D * t_min - 1) * abs(v) - 2 * h * abs(e) >= 0
                assert 2 * (N[i][j] * W * t_min + Dl[i][j] + ex) + (D * t_min - 1) * abs(v) + 2 * h * abs(e) <= 2 * D * W * t_min

    # Check (C5): strict block separation for all odd t >= t_min
    blocks.append((Tz, 0, 0, True, "z*"))
    blocks.sort(key=lambda x: x[0])
    T0, lc0, _, iz0, _ = blocks[0]
    assert 2 * (T0 * W * t_min + lc0) - (0 if iz0 else D * W * t_min - 1) >= 0
    for idx in range(len(blocks) - 1):
        Ta, _, hca, iza, la = blocks[idx]
        Tb, lcb, _, izb, lb = blocks[idx + 1]
        ha, hb = (0 if iza else 1), (0 if izb else 1)
        assert 2 * (Tb - Ta) - (ha + hb) * D >= 1, f"Slope fail: {la} vs {lb}"
        assert (2 * (Ta * W * t_min + hca) + ha * (D * W * t_min - 1) + 2
                <= 2 * (Tb * W * t_min + lcb) - hb * (D * W * t_min - 1)), f"Sep fail: {la} vs {lb}"

    # Check polynomial triangle-sum identities
    T_quad = c0 * (eL + eR)
    T_lin = eL + sum(x * x for x in c["dX1"] + c["dX2"] + c["dY1"] + c["dY2"])
    E_quad, E_lin = m * r0, r0 // 2
    assert (E_quad, E_lin, T_quad, T_lin) == (c["E_quad"], c["E_lin"], c["T_quad"], c["T_lin"])
    assert sum(b[0] for b in blocks if not b[3]) == 3 * T_quad * D
    assert D * sum(b[2] for b in blocks if not b[3]) + Tz - (D - q_num) == -3 * T_lin * D
    assert c["ratio_den"] * T_quad == c["ratio_num"] * E_quad
    print(f"  OK symbolic certificate: D={D}, W={W} (D*W={D*W}), t_min={t_min}, min_cell_sl={min_sl}")
    print(f"  OK for ALL s >= 0 (k = {D*W}*({t_min}+2s)): n={2*m}k+1, r={r0}k, |E|={E_quad}k^2+{E_lin}k, T={T_quad}k^2-{T_lin}k < ({c['ratio_num']}/{c['ratio_den']})|E|")

    if check_g0:
        t = t_min
        k = D * W * t
        Ma = (D * t - 1) // 2
        q = q_num * W * t
        a_seq = [x // W - Ma for x in range(k)]
        b_seq = [x % W - h for x in range(k)]

        def rs_col_sums(rseq, P0=0):
            diff = [0] * (k + 1)
            P = P0 % k
            for rx in rseq:
                assert 0 <= rx <= k
                e = P + rx
                diff[P] += 1
                if e <= k:
                    diff[e] -= 1
                else:
                    diff[k] -= 1
                    diff[0] += 1
                    diff[e - k] -= 1
                P = e if e < k else e - k
            out = []
            acc = 0
            for y in range(k):
                acc += diff[y]
                out.append(acc)
            return out

        all_td = []
        for b, sfx in [(1, "1"), (2, "2")]:
            dX, dY = c[f"dX{sfx}"], c[f"dY{sfx}"]
            sigX, sigY = c[f"sigX{sfx}"], c[f"sigY{sfx}"]
            N, V, U = c[f"N{sfx}"], c[f"V{sfx}"], c[f"U{sfx}"]
            E, F, Dl = c[f"E{sfx}"], c[f"F{sfx}"], c[f"Del{sfx}"]
            p = len(dX)
            rsum = [[0] * k for _ in range(p)]
            rwt = [[0] * k for _ in range(p)]
            csum = [[0] * k for _ in range(p)]
            cwt = [[0] * k for _ in range(p)]
            for i in range(p):
                for j in range(p):
                    base = N[i][j] * W * t + Dl[i][j]
                    if (i + j) % 2 == 0:
                        vij, eij = V[i][j], E[i][j]
                        rseq = [base + a_seq[x] * vij + b_seq[x] * eij for x in range(k)]
                        P0 = 0
                        if b == 2 and j == j0 and i == i0:
                            for x in range(k - q, k): rseq[x] += 1
                        elif b == 2 and j == j0 and i == i1:
                            for x in range(q, k): rseq[x] += 1
                            P0 = q
                        cs = rs_col_sums(rseq, P0)
                        dy, dx = dY[j], dX[i]
                        rs_i, rw_i, cs_j, cw_j = rsum[i], rwt[i], csum[j], cwt[j]
                        for x in range(k):
                            v_ = rseq[x]; rs_i[x] += v_; rw_i[x] += dy * v_
                            c_ = cs[x];   cs_j[x] += c_; cw_j[x] += dx * c_
                    else:
                        uij, fij = U[i][j], F[i][j]
                        cseq = [base + a_seq[y] * uij + b_seq[y] * fij for y in range(k)]
                        rs = rs_col_sums(cseq, 0)
                        dy, dx = dY[j], dX[i]
                        rs_i, rw_i, cs_j, cw_j = rsum[i], rwt[i], csum[j], cwt[j]
                        for x in range(k):
                            v_ = rs[x];   rs_i[x] += v_; rw_i[x] += dy * v_
                            c_ = cseq[x]; cs_j[x] += c_; cw_j[x] += dx * c_
            if b == 2:
                for i in S_base:
                    for x in range(k): rsum[i][x] += 1
                for x in range(k - q): rsum[i0][x] += 1
                for x in range(q): rsum[i1][x] += 1
            for i in range(p):
                exp = dl * k + 1 + dX[i]
                assert all(v == exp for v in rsum[i])
                cst = eR * k + dX[i] * (c0 * k - 1 - dX[i]) - sigX[i]
                all_td.extend(cst - w for w in rwt[i])
            for j in range(p):
                exp = dl * k + dY[j]
                assert all(v == exp for v in csum[j])
                cst = eL * k + dY[j] * (c0 * k - dY[j]) - sigY[j]
                all_td.extend(cst - w for w in cwt[j])
        td_z = eL * k - (sum(c["dX2"][i] for i in S_base) * k + q)
        all_td.append(td_z)
        all_td.sort()
        assert len(all_td) == 2 * m * k + 1 and all_td[0] >= 0
        assert all(all_td[x] < all_td[x + 1] for x in range(len(all_td) - 1))
        T0 = T_quad * k * k - T_lin * k
        E0 = E_quad * k * k + E_lin * k
        assert sum(all_td) == 3 * T0 and c["ratio_den"] * T0 < c["ratio_num"] * E0
        print(f"  OK concrete G_0: n={len(all_td):,}, r={r0*k:,}, |E|={E0:,}, T={T0:,}, T/|E|={T0/E0:.8f}, td in [{all_td[0]}..{all_td[-1]}], ALL DISTINCT!\n")


if __name__ == "__main__":
    verify_witnesses()
    verify_infinite_family(check_g0="--skip-g0" not in sys.argv)
    print("ALL VERIFICATIONS PASSED.")
