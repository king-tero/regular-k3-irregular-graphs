# Regular $K_3$-Irregular Graphs with Fewer Triangles than Edges

[![Verify proofs and witnesses](https://github.com/king-tero/regular-k3-irregular-graphs/actions/workflows/verify.yml/badge.svg)](https://github.com/king-tero/regular-k3-irregular-graphs/actions/workflows/verify.yml)

**Preprint:** [`paper.pdf`](paper.pdf) ([LaTeX source](paper.tex)) · **Author:** Bernardo Quintero (Independent Research, `bernardo.quintero@gmail.com`)

Complete computational witnesses, exact infinite-family integer certificate, standalone Python verifier, C++17 variable neighborhood search solver, LaTeX preprint, and pure-kernel **Lean 4 + Mathlib** formal proofs (zero `sorry`, zero `native_decide`, standard axioms only) settling two open problems of Hak, Kozerenko, and Serdiuk:

1. **Open Problem 2 (Question 2)** of A. Hak, S. Kozerenko, and A. Serdiuk, *Regular $K_3$-irregular graphs*, [arXiv:2507.18776](https://arxiv.org/abs/2507.18776) (§7):
   > *"Is the number of triangles in a regular $K_3$-irregular graph always greater than the number of edges? All our found graphs satisfy this property."*
   - **Answer: NO** — strongly refuted both across small regularities ($T(G) < |E(G)|$ for all $9 \le r \le 20$ and $r = 22$, down to $T/|E| = 63/76 \approx 0.8289$ and $T - |E| = -70$) and asymptotically via an explicit closed-form infinite family with $T(G) < \frac{35}{36}|E(G)|$ and $|E(G)| - T(G) = \Omega(n^2)$.
2. **Minimum order for $r = 9$** in A. Hak, S. Kozerenko, and A. Serdiuk, *There is no $8$-regular $K_3$-irregular graph*, [arXiv:2609.37978](https://arxiv.org/abs/2609.37978) (§5):
   - **Solved for $n = 22$:** we construct a connected $9$-regular $K_3$-irregular graph $G_{22,9}$ on $22$ vertices ($|E| = T = 99$, consecutive $K_3$-degrees $\{3, \dots, 24\}$; complement $\overline{G_{22,9}}$ is connected, $12$-regular, $|E| = 132$, $T = 253$). Together with [arXiv:2609.37978](https://arxiv.org/abs/2609.37978), [arXiv:2610.08478](https://arxiv.org/abs/2610.08478), and Stevanović et al. (2024), this lowers the minimum known order for $r = 9$ from $24$ to $22$ and reduces the complete minimum-order dichotomy to the single remaining case $(n, r) = (20, 9)$.

---

## Summary of Main Results

| Result | Statement | Verification |
|---|---|---|
| **Theorem 1.1** (Small regularities) | $19$ connected regular $K_3$-irregular graphs with $T(G) \le |E(G)|$, including strict $T < |E|$ for every $r \in \{9, 10, \dots, 20, 22\}$. Highlights: $G_{24,9}$ ($|E|=108, T=100, -8$), $G_{24,10}$ ($120, 108, -12$), $G_{38,16}$ ($304, 252, T/|E| = 63/76 \approx 0.8289$), $G_{46,20}$ ($460, 390, -70$). | Python (all 19) + Lean 4 ([`RefutationOpenProblem2.lean`](RefutationOpenProblem2.lean) for $G_{22,9}, \overline{G_{22,9}}, G_{24,9}, G_{24,10}, G_{38,16}, G_{46,20}$) |
| **Theorem 1.2** (Infinite family) | For every $s \in \mathbb{N}$ and $k = 1729(2s + 1)$ ($1729 = 91 \cdot 19$), an explicit connected $(18k)$-regular $K_3$-irregular graph $\mathcal{G}_s$ of order $n = 48k + 1$ with $|E| = 432k^2 + 9k$ and $T = 420k^2 - 207k$. Hence $36T = 35|E| - 7767k < 35|E|$ ($T/|E| < 35/36$), $|E| - T = 12k(k + 18) = \Omega(n^2)$, and $\liminf T/|E| \le 35/36$. | Lean 4 ([`InfiniteFamily.lean`](InfiniteFamily.lean), $\forall s \in \mathbb{N}$) + Python symbolic & concrete $\mathcal{G}_0$ ($n = 82{,}993$) |
| **Theorem 1.3** (Universal bounds) | For every finite $r$-regular $K_3$-irregular graph $G$ on $n$ vertices: (i) $T(G) \ge \frac{2}{3}|E(G)|$ unconditionally; (ii) $n \ge 2 \land T \le |E| \implies 2r \le n \le 3r + 1$; (iii) $n \ge 1 \land T \le |E| \implies G$ is connected. | Lean 4 ([`GeneralTheorems.lean`](GeneralTheorems.lean), $\forall$ finite `SimpleGraph`) |
| **Theorem 1.4** (Order $22$, $r = 9$) | Connected $9$-regular $K_3$-irregular graph $G_{22,9}$ ($|E| = T = 99$, $t(v) = v + 3 \in \{3..24\}$) and its connected $12$-regular complement $\overline{G_{22,9}}$ ($|E| = 132$, $T = 253$, $\bar{t}(v) = 45 - v \in \{24..45\}$). | Lean 4 ([`RefutationOpenProblem2.lean`](RefutationOpenProblem2.lean)) + Python |

Together, the global and asymptotic triangle-to-edge infima satisfy:

$$\frac{2}{3} \le \inf \frac{T(G)}{|E(G)|} \le \frac{63}{76} \approx 0.8289, \qquad \frac{2}{3} \le \liminf_{|V|\to\infty} \frac{T(G)}{|E(G)|} \le \frac{35}{36} \approx 0.9722.$$

---

## Quick Verification

### 1. Lean 4 + Mathlib (`leanprover/lean4:v4.34.1`, ~51 s with cached Mathlib)

```bash
lake exe cache get
lake build
```

All three files compile with **0 errors, 0 warnings, zero `sorry`, zero `admit`, zero `native_decide`** (pure kernel reduction via `rfl`/`decide`), and every `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`.

### 2. Standalone Python Verifier (stdlib only, < 1 s)

```bash
python3 verify_k3.py
```

Independently checks:
- All $19$ graphs in [`witnesses.json`](witnesses.json) (simplicity, regularity, exact triangle counts via brute-force triple enumeration, distinct $K_3$-degrees, BFS connectivity and diameter, round-trip `graph6` decoding, and complements).
- All symbolic certificate conditions in [`infinite_family_cert.json`](infinite_family_cert.json) for **all** odd $t = 2s + 1 \ge 1$ (zero-overlap checkerboard, matrix row/column sums, cell validity with minimum asymptotic slack `23`, strict separation of all $49$ block intervals, and exact polynomials).
- Full concrete check of all $82{,}993$ vertices of $\mathcal{G}_0$ ($s = 0, k = 1729, r = 31{,}122, |E| = 1{,}291{,}454{,}073, T = 1{,}255{,}207{,}317, t(v) \in [561, 105{,}471]$).

---

## Lean 4 Statement & Definition Audit

To make independent auditing trivial, every file builds directly on Mathlib's `SimpleGraph`, `SimpleGraph.IsRegularOfDegree`, `SimpleGraph.Connected`, `SimpleGraph.edgeFinset`, and `SimpleGraph.cliqueFinset 3`, with only two custom definitions (identical in all three files: [`GeneralTheorems.lean#L27-L35`](GeneralTheorems.lean#L27-L35), [`RefutationOpenProblem2.lean#L39-L47`](RefutationOpenProblem2.lean#L39-L47), [`InfiniteFamily.lean#L34-L42`](InfiniteFamily.lean#L34-L42)):

```lean
def triangleDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  ((G.cliqueFinset 3).filter (fun s => v ∈ s)).card

def IsK3Irregular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  Function.Injective (triangleDegree G)
```

### Exported Theorems (all 13 in namespace `RegularK3Irregular`)

| File | Exported Theorems | Compile Time | Axioms | Negative Control |
|---|---|---:|---|---|
| [`GeneralTheorems.lean`](GeneralTheorems.lean) | [`isRegular_and_isK3Irregular_compl`](GeneralTheorems.lean#L595), [`order_window_of_triangles_le_edges`](GeneralTheorems.lean#L645), [`three_mul_triangles_ge_two_mul_edges`](GeneralTheorems.lean#L670), [`connected_of_triangles_le_edges`](GeneralTheorems.lean#L766) | `11.3 s` | `propext, Classical.choice, Quot.sound` | `2r+1 ≤ n` & `2\|E\|+1 ≤ 3T` rejected (`rc=1`) |
| [`RefutationOpenProblem2.lean`](RefutationOpenProblem2.lean) | [`refutation_hak_open_problem_2`](RefutationOpenProblem2.lean#L2067), [`not_always_triangles_gt_edges`](RefutationOpenProblem2.lean#L2075), [`not_always_triangles_ge_edges`](RefutationOpenProblem2.lean#L2085), [`exists_22_9_and_22_12_regular_k3Irregular`](RefutationOpenProblem2.lean#L2098), [`ce24r10_triangles_strict_lt_edges`](RefutationOpenProblem2.lean#L1361), [`exists_low_ratio_and_large_deficit`](RefutationOpenProblem2.lean#L2119) | `12.8 s` | `propext, Classical.choice, Quot.sound` | `T(G_{24,9}) = 99` rejected (`rc=1`) |
| [`InfiniteFamily.lean`](InfiniteFamily.lean) | [`infinite_family_strict_ratio`](InfiniteFamily.lean#L2645), [`infinitely_many_counterexamples`](InfiniteFamily.lean#L2672), [`unbounded_edge_triangle_deficit`](InfiniteFamily.lean#L2680) | `26.8 s` | `propext, Classical.choice, Quot.sound` | `36T < 34\|E\|` rejected (`rc=1`) |

---

## All 19 Verified Concrete Witnesses ([`witnesses.json`](witnesses.json))

Legend: `†` = formally verified in Lean 4; `*` = consecutive $K_3$-degree interval; $T_{\min} = \lceil n(n-1)/6 \rceil$; Cut = large bipartition cut $(|L|, |R|)$ found by local search. All graphs are connected and labeled in strictly increasing $K_3$-degree order.

| $(n, r)$ | $\|E\|$ | $T$ | $T - \|E\|$ | $T / \|E\|$ | $T_{\min}$ | $\mathrm{diam}$ | $\omega$ | Cut ($\%$) | $(|L|, |R|)$ | $K_3$-deg range |
|---|---:|---:|---:|---|---:|---:|---:|---:|:---:|---|
| **(22, 9)**† | 99 | 99 | `0` | `1` (1.0000) | 77 | 3 | 6 | 77 (77.8%) | (11, 11) | `[3..24]*` |
| **(24, 9)**† | 108 | 100 | `-8` | `25/27` (0.9259) | 92 | 3 | 6 | 86 (79.6%) | (12, 12) | `[1..24]*` |
| (23, 10) | 115 | 115 | `0` | `1` (1.0000) | 85 | 3 | 6 | 94 (81.7%) | (11, 12) | `[4..26]*` |
| (24, 10)† | 120 | 108 | `-12` | `9/10` (0.9000) | 92 | 3 | 5 | 98 (81.7%) | (11, 13) | `[2..25]*` |
| (26, 10) | 130 | 127 | `-3` | `127/130` (0.9769) | 109 | 3 | 6 | 102 (78.5%) | (13, 13) | `[2..28]` |
| (28, 11) | 154 | 150 | `-4` | `75/77` (0.9740) | 126 | 3 | 6 | 124 (80.5%) | (14, 14) | `[2..32]` |
| (28, 12) | 168 | 164 | `-4` | `41/42` (0.9762) | 126 | 2 | 5 | 140 (83.3%) | (13, 15) | `[4..33]` |
| (32, 13) | 208 | 190 | `-18` | `95/104` (0.9135) | 166 | 3 | 5 | 175 (84.1%) | (15, 17) | `[1..37]` |
| (32, 14) | 224 | 198 | `-26` | `99/112` (0.8839) | 166 | 3 | 5 | 198 (88.4%) | (15, 17) | `[3..36]` |
| (34, 14) | 238 | 202 | `-36` | `101/119` (0.8487) | 187 | 3 | 4 | 204 (85.7%) | (16, 18) | `[1..39]` |
| (36, 15) | 270 | 224 | `-46` | `112/135` (0.8296) | 210 | 3 | 5 | 234 (86.7%) | (18, 18) | `[1..37]` |
| **(38, 16)**† | 304 | 252 | `-52` | **`63/76` (0.8289)** | 235 | 3 | 4 | 270 (88.8%) | (18, 20) | `[1..43]` |
| (40, 17) | 340 | 287 | `-53` | `287/340` (0.8441) | 260 | 3 | 5 | 305 (89.7%) | (19, 21) | `[1..53]` |
| (42, 18) | 378 | 318 | `-60` | `53/63` (0.8413) | 287 | 3 | 4 | 342 (90.5%) | (20, 22) | `[1..53]` |
| (44, 19) | 418 | 355 | `-63` | `355/418` (0.8493) | 316 | 3 | 5 | 384 (91.9%) | (22, 22) | `[1..70]` |
| (44, 20) | 440 | 391 | `-49` | `391/440` (0.8886) | 316 | 3 | 4 | 406 (92.3%) | (21, 23) | `[3..82]` |
| **(46, 20)**† | 460 | 390 | **`-70`** | `39/46` (0.8478) | 345 | 3 | 4 | 424 (92.2%) | (22, 24) | `[1..70]` |
| (48, 20) | 480 | 412 | `-68` | `103/120` (0.8583) | 376 | 3 | 4 | 434 (90.4%) | (23, 25) | `[0..75]` |
| (50, 22) | 550 | 498 | `-52` | `249/275` (0.9055) | 409 | 3 | 4 | 512 (93.1%) | (24, 26) | `[1..97]` |

*(Also notable: $G_{48,20}$ contains a triangle-free vertex $t(0) = 0$; $G_{22,9}$'s complement $\overline{G_{22,9}}$ is connected, $12$-regular, $|E| = 132$, $T = 253$, diameter $2$, $K_3$-degrees `[24..45]*`.)*

<details>
<summary><strong>Expand all 19 <code>graph6</code> encodings</strong></summary>

- **(22, 9):** `` Us]JjiJWJhOJ\?EPMDkSc_csSR[RZ?KkwhlaPcfO ``
- **(24, 9):** `` WlUlTPVPQmIWiBi?TBq_EO`U?oWhaGM|?c@]AvgO@a|ACJt ``
- **(23, 10):** `` V]NMU?rqHmxBLxHDEgGeBqISf[PilKPFrG`xDv`aTBr? ``
- **(24, 10):** `` WXvUebOsE?D~IuJgDn@WsHcROBWBUwNBQOP^IzGO^XAiBRs ``
- **(26, 10):** `` Y]NHmSpoMSXSHRq_eieP?aHWoOXgohcfODiSCTyOKQlHG|I?mDi@MDi_ ``
- **(28, 11):** `` [XvU`^PsUaDpsPIly?`\@JEj@@hCD`HoIOSR@kz@TOFG@I|ATjcBICz?w|aO`ofY ``
- **(28, 12):** `` [Fz_~C\wnD[SwgwgBh}DDFEcXX?isgylf_?MF@UGYAds@B~CXqMBNjP?ZkdRCiHt ``
- **(32, 13):** `` _?~v_^p{Va]?{OBn}?Ma?{O?Ke~A?G\x_MKykOR?[cc`pVG@nDbAHlu?R|SGXoTK?Z[TDpBp[GDcTr_?g\ts ``
- **(32, 14):** `` _?~vfbo{?^}?{?wA]@?\j{ACNFm_Ow]fsNqIB\z?^NSU@?mB|aiAlwd]@Qc_JNcY[AKHkJt@cwJ}AJWCj[vO ``
- **(34, 14):** `` a?B~vrw}Fo^?@~}?~?F_Cy?bw?EoC?NyoFl{@vI_LpkV?Ob@jWp@YLh?ydaOFokW?\vqGCT}PR_OE~OOEuZcBPkfS?H]KlW ``
- **(36, 15):** `` c?{GVnu|fk]o|_|_]OFk?x_?GnwRyvk?JS?EA\[\k?H}_?OA^iIAUqZ@NTDoQnPIAIq]?H_|l?A|ahZc?MYs@~s@W?L[rawCSvlh?_nQvg ``
- **(38, 16):** `` e?{NgVt{Vi]g|?An]gNiA|OBt@?T|^i?Fd@AAng^iA?y_GAAFnRAncW`TVGliB?BAffBCIylSOPlPWoDcr[hp@A\z?lDJkgSdhGq_gH~[p?JvyIa?BN|PU? ``
- **(40, 17):** `` g?B~vrw}Fo^?@|y?~?VoC}?_Fl~oCGNzOF|g}?`F_?B?niR?~]e@}MEZ?OKoNbsr@nUCjwA@dGMysP?Mydo_FlaKEm?`?RwKZsCKm??km~?[JuJMA?b~YY_FERLZ_?Nj|g` ``
- **(42, 18):** `` i?{GVnu|fk@N|`|`]o_Rvx`FuCFkGfk?BsCOt`CFkG_]_a?A]p|A]i}@C\~?Ru]_AUZN?HzKcFcG_FWRfYy?HylK_\_?E~\cG_B{`NCw`RA]LZOc?Iy~cZ??\^Ato?jVw~O?Qr|hBgE?Ue~e_ ``
- **(44, 19):** `` k??F~wB~Nx^c~G~G^CFX?~GB[_Fx?Fx?B{???s~~h??~c?A?u^x~??C~c??OE^zY?F~ZSBNvh?E~tJ?E~LX?B^vGanG?@fOCzz\?_Yv{CB?vMbWC?vnqX?_WztgIGAuZZCk[?@SbnwK_Ax|mW?{Fzj`?@BofVLs ``
- **(44, 20):** `` k?B~vrw}Fo?~}@}@^?_Nv}@FwCV_GfoG_Fzm}@CGNvY~?AD@}Jt@yxt?~XWfo?`V@}zscFxisVoG@F^OG_TGErnSR@}wsCOMf]gE?~[oeWu@CMxDm@CG~f?nPygWoNU]WFU]@?JZ]wBZ|SPr_@t]guwo?J]Vnt? ``
- **(46, 20):** `` m??F~z{~Fw^_~??~~_NwA~?R{@FwA?F|WB{}?~ffwA@]_GK}?O[?~mBZ_GMNW?Aa?zkbkA}uIoFtcLfo?AaKB}[KP|?O[AgFhw[i_ZttsGn??\Ra?~abkSL_GMLvoF|{gcF?]Jb|[_[@@r^sO@k}[qk?EDk\aRK?D}Jrv@?AnaI]ro ``
- **(48, 20):** `` oFwWvNex_rbMx`p`BM^KXE[sXrVKWWrefeKcxb?VKXO[Pd_xaH?xbBOBIWU~KPQ@EWsMvcGl?nGXY??reC{KWrQ}AhbIOGZKHY@RbMITaPE[_FTEwbJOAAaEYVqeGBed~cMEOsHtaGXR?uWW?RAduM_WKWIPvm[?pQZUvk?BJPZjx_?CVvmMW??Euxijp ``
- **(50, 22):** `` q???F~}~f{^o~_~_^oF{?~_?@~^{?N{?Jw?C?^}^w?G_L~[~_@@~_@D?N~T^k?Gg~_?DG@{zj^{?GhV{?G@G@}YyZt_@DHGBvFUuTO?acd?^}Xsd?^}o_t?Nv|ZIGBnFOug?N}yqBO@|Yj\COAvpTug?BfrQsgDM?CSDn^?B{yUTcWBjEUegQ_@|\QZCTN_?DsMVn??EyZ|tR? ``

</details>

---

## Explicit Infinite Family ([`infinite_family_cert.json`](infinite_family_cert.json), [`InfiniteFamily.lean`](InfiniteFamily.lean))

A zero-overlap bipartite-cut construction using exact checkerboard $(i + j) \bmod 2$ two-scale offset running-sum matrices and a $q$-split for the extra vertex $z^*$, with parameters $m = 24$, $\delta = 6$, $r_0 = 18$, $c_0 = 12$, $m_1 = 9$, $m_2 = 15$, $e_L = 13$, $e_R = 22$, $\sum d_L^2 = 62$, $\sum d_R^2 = 132$, $D = 91$, $W = 19$ ($h = 9$), **$DW = 1729$**, $t_{\min} = 1$, $q_{\mathrm{num}} = 50$ ($T_{z^*} = 1133$).

For every integer $s \ge 0$, setting $t = 2s + 1$ and $k = 1729\,t$:
- $n = 48k + 1$, $r = 18k$
- $|E(\mathcal{G}_s)| = 432k^2 + 9k$
- $T(\mathcal{G}_s) = 420k^2 - 207k$
- $36\,T(\mathcal{G}_s) - 35\,|E(\mathcal{G}_s)| = -7767k < 0$
- $|E(\mathcal{G}_s)| - T(\mathcal{G}_s) = 12k(k + 18) = \frac{(n-1)^2}{192} + \frac{9(n-1)}{2}$

Smallest instance $\mathcal{G}_0$ ($s = 0, k = 1729$): $n = 82{,}993$, $r = 31{,}122$, $|E| = 1{,}291{,}454{,}073$, $T = 1{,}255{,}207{,}317$, $|E| - T = 36{,}246{,}756$, $T/|E| \approx 0.97193338$.

---

## C++17 Solver ([`k3_vns_pro.cpp`](k3_vns_pro.cpp))

```bash
g++ -O3 -march=native -std=c++17 -pthread k3_vns_pro.cpp -o k3_vns_pro
./k3_vns_pro <find|minT> <threads> <secs> <n> <r> [init_cap_T] [seed_file] [stop_on_first]
# Example: search for (24, 9) minimizing triangles below 108 on 8 threads for 30s
./k3_vns_pro minT 8 30 24 9 108 - 0
```

---

## Repository Contents

| File | Description |
|---|---|
| [`paper.pdf`](paper.pdf) / [`paper.tex`](paper.tex) | Complete preprint with full proofs, adjacency tables for $G_{24,9}$ and $G_{22,9}/\overline{G_{22,9}}$, all 19 `graph6` strings (Appendix A), and full integer matrices (Appendix B). |
| [`GeneralTheorems.lean`](GeneralTheorems.lean) | Lean 4 formalization of complementation and Theorem 1.3 ($T \ge \frac{2}{3}|E|$, $2r \le n \le 3r+1$, connectivity). |
| [`RefutationOpenProblem2.lean`](RefutationOpenProblem2.lean) | Lean 4 formalization of $G_{22,9}$, $\overline{G_{22,9}}$, $G_{24,9}$, $G_{24,10}$, $G_{38,16}$, and $G_{46,20}$. |
| [`InfiniteFamily.lean`](InfiniteFamily.lean) | Lean 4 formalization of Theorem 1.2 for all $s \in \mathbb{N}$ ($k = 1729(2s+1)$). |
| [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json), [`lean-toolchain`](lean-toolchain) | Reproducible Lake project pinned to `leanprover/lean4:v4.34.1` and Mathlib `v4.34.1`. |
| [`witnesses.json`](witnesses.json) | All 19 verified connected witnesses (edge lists, `sorted_td`, `graph6`, ratios, diameters, clique numbers, cuts, complements). |
| [`infinite_family_cert.json`](infinite_family_cert.json) | Complete exact integer certificate for $\mathcal{G}_s$. |
| [`verify_k3.py`](verify_k3.py) | Standalone Python 3 (stdlib-only) verifier for `witnesses.json` and `infinite_family_cert.json`. |
| [`k3_vns_pro.cpp`](k3_vns_pro.cpp) | Multithreaded C++17 variable neighborhood search solver. |
| [`.github/workflows/verify.yml`](.github/workflows/verify.yml) | Automated CI verifying Python checks, Lean hygiene, C++ build, `lake build`, and `#print axioms`. |

---

## Citation

```bibtex
@misc{quintero2026regulark3irregular,
  author       = {Bernardo Quintero},
  title        = {Regular {$K_3$}-irregular graphs with fewer triangles than edges, and a {$9$}-regular example of order {$22$}},
  year         = {2026},
  howpublished = {\url{https://github.com/king-tero/regular-k3-irregular-graphs}}
}
```

## AI-Assistance Disclosure & References

This work was produced using an AI-assisted computational and formal-verification workflow (Antigravity / Gemini); every theorem and witness is independently checked by the Lean 4 proof kernel (`v4.34.1`, zero `sorry`, zero `native_decide`, standard axioms only) and by [`verify_k3.py`](verify_k3.py). See the dedicated disclosure section in [`paper.tex`](paper.tex).

- A. Hak, S. Kozerenko, A. Serdiuk, *Regular $K_3$-irregular graphs*, [arXiv:2507.18776](https://arxiv.org/abs/2507.18776).
- A. Hak, S. Kozerenko, A. Serdiuk, *There is no $8$-regular $K_3$-irregular graph*, [arXiv:2609.37978](https://arxiv.org/abs/2609.37978).
- Z. Zhang, *Regular $K_3$-irregular graphs of every regularity at least nine*, [arXiv:2610.08478](https://arxiv.org/abs/2610.08478).
- D. Stevanović et al., *On regular triangle-distinct graphs*, *Comput. Appl. Math.* **43** (2024), article no. 336.

## License

Code and Lean 4 formalizations are released under the **MIT License**; paper and datasets are released under **CC BY 4.0** (see [`LICENSE`](LICENSE)).
