# Regular K₃-Irregular Graphs with Fewer Triangles than Edges

[![Verify proofs and witnesses](https://github.com/king-tero/regular-k3-irregular-graphs/actions/workflows/verify.yml/badge.svg)](https://github.com/king-tero/regular-k3-irregular-graphs/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25502748.svg)](https://doi.org/10.5281/zenodo.25502748)

**Published Paper:** [AIRR.SCIENCE (`ARR-2026-4VAZYHXK6791B9TF`, v1)](https://airr.science/papers/ARR-2026-4VAZYHXK6791B9TF/) · **ARK:** `ark:/77985/a1arr20264vazyhxk6791b9tf.v1` · **PDF:** [`paper.pdf`](paper.pdf) ([LaTeX source](paper.tex)) · **DOI:** [`10.5281/zenodo.25502748`](https://doi.org/10.5281/zenodo.25502748) · **certXiv:** [certxiv:2612.00155](https://certxiv.org/abs/certxiv:2612.00155)  
**Author:** Bernardo Quintero (Independent Research · [ORCID: 0009-0001-4667-150X](https://orcid.org/0009-0001-4667-150X))

Complete computational witnesses, exact balanced infinite-family integer certificate, standalone Python verifier, multithreaded C++17 variable neighborhood search solver, LaTeX preprint, and pure-kernel **Lean 4 + Mathlib** formal proofs (`Defs.lean`, `GeneralTheorems.lean`, `RefutationOpenProblem2.lean`, `InfiniteFamily.lean`, and `Checks.lean`; zero `sorry`, zero `native_decide`, standard axioms only) addressing two open problems of Hak, Kozerenko, and Serdiuk:

1. **Question 2** of A. Hak, S. Kozerenko, and A. Serdiuk, *Regular K₃-irregular graphs*, [arXiv:2507.18776v2](https://arxiv.org/abs/2507.18776) (§8):
   > "Is the number of triangles in a regular $K_3$-irregular graph always greater than the number of edges? All our found graphs satisfy this property."
   - **Answer: NO** — answered in the negative both across all 17 consecutive small regularities $9 \le r \le 25$ (down to $T/\vert E\vert = 15/19 \approx 0.7895$ at (38, 16), $T/\vert E\vert = 4/5 = 0.8000$ at (40, 17), and $T - \vert E\vert = -81$ at (50, 21)) and asymptotically across **both odd and even regularities** via an explicit balanced infinite family with $T(G) < \frac{442}{475}\vert E(G)\vert$ ($\approx 0.9305$) and $\vert E(G)\vert - T(G) = \Omega(n^2)$.
2. **Minimum order for $r = 9$** in A. Hak, S. Kozerenko, and A. Serdiuk, *There is no 8-regular K₃-irregular graph*, [arXiv:2609.37978v3](https://arxiv.org/abs/2609.37978) (§5):
   - **Resolved for $n = 22$:** we construct a connected $9$-regular $K_3$-irregular graph $G_{22,9}$ on $22$ vertices ($\vert E\vert = T = 99$, consecutive $K_3$-degrees `3..24`; complement $\overline{G_{22,9}}$ is connected, $12$-regular, $\vert E\vert = 132$, $T = 253$). Together with [arXiv:2609.37978v3](https://arxiv.org/abs/2609.37978) and Stevanović et al. (2024), this lowers the minimum known order for $r = 9$ from $24$ to $22$ and leaves only $(n, r) = (20, 9)$ open in the minimum-order dichotomy.

---

## Summary of Main Results

| Result | Statement | Verification |
|---|---|---|
| **Theorem 1.1** (Small regularities) | 24 connected regular $K_3$-irregular graphs with $T(G) \le \vert E(G)\vert$, including strict $T < \vert E\vert$ for all 17 consecutive regularities $9 \le r \le 25$. Highlights: $G_{24,9}$ ($\vert E\vert=108, T=100, -8$), $G_{24,10}$ ($120, 108, -12$), $G_{38,16}$ ($304, 240, T/\vert E\vert = 15/19 \approx 0.7895, t(0)=0$), $G_{40,17}$ ($340, 272, T/\vert E\vert = 4/5 = 0.8000, t(0)=0$), $G_{50,21}$ ($525, 444, -81, t(0)=0$). | **All 24 verified in Lean 4** ([`RefutationOpenProblem2.lean`](RefutationOpenProblem2.lean)) + Python (`verify_k3.py`, also checking diameter, $\omega$, cuts, and complements) |
| **Theorem 1.2** (Balanced infinite family) | For every $s \in \mathbb{N}$, $\tau = s + 1$, and $k = 14555\tau$ ($14555 = 205 \cdot 71$), an explicit balanced connected $(19k)$-regular $K_3$-irregular graph $\mathcal{G}_s$ of order $n = 50k$ with $\vert E\vert = 475k^2$ and $T = 442k^2 - 168k$. Hence $475 T = 442 \vert E\vert - 79800 k < 442 \vert E\vert$ ($T/\vert E\vert < 442/475 \approx 0.9305$), $\vert E\vert - T = 33k^2 + 168k = \Omega(n^2)$, and $r = 276545(s+1)$ is **odd** for even $s$ and **even** for odd $s$. | **Lean 4** ([`InfiniteFamily.lean`](InfiniteFamily.lean), $\forall s \in \mathbb{N}$, odd & even $r$) + Python symbolic, $150\times 150$ & $200\times 200$ $(A^3)/2$ checks, & concrete $\mathcal{G}_0, \mathcal{G}_1$ |
| **Theorem 1.3** (Universal lower bound) | Every $r$-regular $K_3$-irregular graph $G$ of order $n \ge 2$ satisfies **$6T(G) \ge 4\vert E(G)\vert + n$**; in particular, $T(G) > \frac{2}{3}\vert E(G)\vert$. (Lean also exports the weak form $3T(G) \ge 2\vert E(G)\vert$ without the $n \ge 2$ restriction, **still requiring $r$-regularity and $K_3$-irregularity**; see the v2 errata note below for the unchanged v1 text in `paper.tex` §6.2, line 610.) | **Lean 4** ([`GeneralTheorems.lean`](GeneralTheorems.lean), $\forall$ finite `SimpleGraph`) |
| **Propositions 1.4–1.5** (Order window & connectivity) | Every $r$-regular $K_3$-irregular graph $G$ of order $n \ge 2$ with $T(G) \le \vert E(G)\vert$ satisfies **$2r \le n \le 3r + 1$** and is **connected**. | **Lean 4** ([`GeneralTheorems.lean`](GeneralTheorems.lean), $\forall$ finite `SimpleGraph`) |
| **Theorem 1.6** (Order 22, $r = 9$) | Connected $9$-regular $K_3$-irregular graph $G_{22,9}$ ($\vert E\vert = T = 99$, $t(v) = v + 3$ in `3..24`) and its connected $12$-regular complement $\overline{G_{22,9}}$ ($\vert E\vert = 132$, $T = 253$, $\bar{t}(v) = 45 - v$ in `24..45`). | **Lean 4** ([`RefutationOpenProblem2.lean`](RefutationOpenProblem2.lean)) + Python (`verify_k3.py`) |

Together, the global and asymptotic triangle-to-edge infima over regular $K_3$-irregular graphs of order $n \ge 2$ satisfy:

$$\frac{2}{3} \le \inf \frac{T(G)}{\vert E(G)\vert} \le \frac{15}{19} \approx 0.7895, \qquad \frac{2}{3} \le \liminf_{n\to\infty} \frac{T(G)}{\vert E(G)\vert} \le \frac{442}{475} \approx 0.9305.$$

---

## Quick Verification

### 1. Lean 4 + Mathlib (`leanprover/lean4:v4.34.1`)

```bash
lake exe cache get
lake build
lake env leanchecker --fresh Checks
```

`lakefile.toml` enables `autoImplicit = false` and `warningAsError = true`, lists all five modules (`Defs`, `GeneralTheorems`, `RefutationOpenProblem2`, `InfiniteFamily`, `Checks`) in `defaultTargets`, and every module uses **targeted Mathlib imports** (no umbrella `import Mathlib`, cutting total sequential compile time with cached Mathlib from ~116 s in v1 to ~40 s in v2). All five modules compile with **0 errors, 0 warnings, zero `sorry`, zero `admit`, and zero `native_decide`** (all finite checks use pure-kernel `rfl`). [`Checks.lean`](Checks.lean) verifies definitional unfolding (`rfl`) of `triangleDegree`, `IsK3Irregular`, and `HasConnectedWitness`, guards the exact top-level type signatures of all **17** exported theorems, and checks all **17** `#print axioms` footprints via `#guard_msgs` (each reports only `[propext, Classical.choice, Quot.sound]`).

Because `leanchecker --fresh` accepts a single module at a time and replays its full transitive closure from a fresh kernel environment, `lake env leanchecker --fresh Checks` replays `Checks`, `Defs`, `GeneralTheorems`, `InfiniteFamily`, `RefutationOpenProblem2`, and all imported Mathlib modules. (During author-side v2 verification, all five modules also passed `lake env leanchecker --fresh <Module>` individually with exit code `0`; see the table below.)

### 2. Standalone Python Verifier (stdlib only, ~3 s)

```bash
python3 -B verify_k3.py
python3 -BO verify_k3.py
```

All checks in [`verify_k3.py`](verify_k3.py) run through an explicit `check()` helper (zero Python `assert` statements), so every check remains enforced under `python3 -BO`. Independently checks:
- All 24 graphs in [`witnesses.json`](witnesses.json): exact count (24) and all 17 consecutive strict regularities $9 \le r \le 25$, strict McKay `graph6` decoding (rejecting invalid lengths, padding bits, or trailing bytes), simplicity and regularity, vertex $K_3$-degrees via **both** $O(n^3)$ triple enumeration and $(A^3)_{uu}/2$, BFS connectivity and all-pairs diameter, exact Tomita-pivoted Bron–Kerbosch clique number $\omega$, deterministic bipartition cut verification via stored `cut_L` (checking `approx_max_cut`, `cut_split`, and exact crossing vs. monochromatic triangle counts: across the 16 graphs with $r \ge 14$, crossing edges range from $6/7 = 85.7\%$ at $G_{34,14}$ to $33/35 = 94.3\%$ at $G_{56,25}$, crossing triangles range from $189/202 \approx 93.56\%$ ($93.6\%$) at $G_{34,14}$ to $100.0\%$, and exactly $G_{42,18}$ and $G_{54,24}$ have zero monochromatic triangles; across all 24 graphs the minimum crossing-triangle share is $98/108 \approx 90.74\%$ at $G_{24,10}$), all arithmetic metadata fields, and **explicit construction** of every complement graph $\overline{G}$ (regularity, $\vert E\vert$, $T$, $K_3$-degrees, connectivity, and diameter). Note: `verify_k3.py` verifies the *achieved* cut values of `cut_L`, **not** maximum-cut optimality (including for $G_{22,9}$).
- All symbolic certificate conditions (C1)–(C5) and stored summary fields in [`infinite_family_cert.json`](infinite_family_cert.json) for all $s \ge 0$ (both odd and even regularities).
- Exact full-matrix $(A^3)_{uu}/2$ sanity tests of Lemmas 4.1 and 4.2 at both odd $k = 3$ ($150\times 150$) and even $k = 4$ ($200\times 200$) using the exact base graphs $H_L^{(0)}, H_R^{(0)}$.
- Full concrete verification of both $\mathcal{G}_0$ ($s = 0$, $k = 14{,}555$, **odd** $r = 276{,}545$, $n = 727{,}750$, $\vert E\vert = 100{,}627{,}811{,}875$, $T = 93{,}634{,}381{,}810$, all 727,750 distinct) and $\mathcal{G}_1$ ($s = 1$, $k = 29{,}110$, **even** $r = 553{,}090$, $n = 1{,}455{,}500$, $\vert E\vert = 402{,}511{,}247{,}500$, $T = 374{,}542{,}417{,}720$, all 1,455,500 distinct):
  - All 325 cells' row and column sums are computed explicitly via $O(k)$ cyclic interval difference arrays (without assuming Lemma 4.2).
  - All $50k$ vertex $K_3$-degrees are evaluated from those verified row/column sums using the linear zero-overlap formula (Lemma 4.1) and checked for pairwise distinctness.
  - **Two** direct entry-level 0/1 cross-adjacency triangle-degree comparisons per instance — on `X1[9, k//3]` (left side) and `Y2[14, k//3]` (right side) — are evaluated directly from the running-sum bit formula against that linear formula (without invoking Lemma 4.1 or Lemma 4.2).

---

## Lean 4 Statement & Definition Audit

Every proof file builds directly on Mathlib's `SimpleGraph`, `SimpleGraph.IsRegularOfDegree`, `SimpleGraph.Connected`, `SimpleGraph.edgeFinset`, and `SimpleGraph.cliqueFinset 3`, importing the shared core definitions and two counting identities (`sum_triangleDegree_eq_three_mul_card_triangles`, `two_mul_triangleDegree_eq_sum_common`) from [`Defs.lean`](Defs.lean) ([`Defs.lean#L20-L28`](Defs.lean#L20-L28)):

```lean
def triangleDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  ((G.cliqueFinset 3).filter (fun s => v ∈ s)).card

def IsK3Irregular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  Function.Injective (triangleDegree G)
```

Plus the transparent shorthand [`HasConnectedWitness`](RefutationOpenProblem2.lean#L8061) in `RefutationOpenProblem2.lean`. [`Checks.lean`](Checks.lean) checks all three definitions by `rfl`, guards the exact top-level signatures of all 17 exported theorems, and checks their `#print axioms` output with `#guard_msgs`.

### Exported Theorems & Author-Side Lean 4.34.1 Verification Record

All 17 exported theorems sit in namespace `RegularK3Irregular` (cached Mathlib `v4.34.1`, rev `d13f23b723b8a846827a245b89c10fc7d3f11612`, `autoImplicit = false`, `warningAsError = true`, 0 errors, 0 warnings; sequential timings measured on the author's build host):

| File | Role / Exported Theorems | `lake build` | `leanchecker --fresh` | Axioms |
|---|---|---:|---:|---|
| [`Defs.lean`](Defs.lean) | Shared `triangleDegree`, `IsK3Irregular`, `sum_triangleDegree_eq_three_mul_card_triangles`, `two_mul_triangleDegree_eq_sum_common` | `0.92 s` (`1.56 s` wall) | `92.02 s` (`rc=0`) | — |
| [`GeneralTheorems.lean`](GeneralTheorems.lean) | [`isRegular_and_isK3Irregular_compl`](GeneralTheorems.lean#L470), [`order_window_of_triangles_le_edges`](GeneralTheorems.lean#L520), [`no_triangle_free_vertex_of_card_eq_two_mul_add_one`](GeneralTheorems.lean#L546), [`six_mul_triangles_ge_four_mul_edges_add_card`](GeneralTheorems.lean#L722), [`three_mul_triangles_ge_two_mul_edges`](GeneralTheorems.lean#L769), [`connected_of_triangles_le_edges`](GeneralTheorems.lean#L837) | `3.6 s` (`4.37 s` wall) | `103.22 s` (`rc=0`) | `propext, Classical.choice, Quot.sound` |
| [`RefutationOpenProblem2.lean`](RefutationOpenProblem2.lean) | [`counterexample_24_9`](RefutationOpenProblem2.lean#L8069), [`not_always_triangles_gt_edges`](RefutationOpenProblem2.lean#L8081), [`not_always_triangles_ge_edges`](RefutationOpenProblem2.lean#L8091), [`strict_counterexamples_regularities_9_to_25`](RefutationOpenProblem2.lean#L8103), [`all_twentyfour_witnesses`](RefutationOpenProblem2.lean#L8130), [`exists_22_9_with_12_regular_complement`](RefutationOpenProblem2.lean#L8184), [`exists_highlighted_witnesses`](RefutationOpenProblem2.lean#L8216) | `26 s` (`27.80 s` wall) | `108.68 s` (`rc=0`) | `propext, Classical.choice, Quot.sound` |
| [`InfiniteFamily.lean`](InfiniteFamily.lean) | [`infinite_family_strict_ratio`](InfiniteFamily.lean#L2235), [`infinitely_many_odd_and_even_regularities`](InfiniteFamily.lean#L2263), [`infinitely_many_counterexamples`](InfiniteFamily.lean#L2280), [`unbounded_edge_triangle_deficit`](InfiniteFamily.lean#L2288) | `8.7 s` (`9.47 s` wall) | `106.55 s` (`rc=0`) | `propext, Classical.choice, Quot.sound` |
| [`Checks.lean`](Checks.lean) | 3 `rfl` unfolding checks, 17 signature guards, 17 `#guard_msgs in #print axioms` guards | `0.86 s` (`1.56 s` wall) | `114.28 s` (`rc=0`) | (audits all 17 above) |

Total sequential `lake build`: `~40.1 s` Lean compile (`44.76 s` wall; `1,273` jobs in default `lake build`, down from `~116 s` in v1). Each `leanchecker --fresh` column time includes ~92 s of single-threaded fresh verification of the transitive imported Mathlib `.olean` closure; because `Checks` imports all four proof/definition modules, `lake env leanchecker --fresh Checks` replays the entire project in one `114.28 s` pass. SHA-256 digests of the verified Lean/Lake files (exact v2 file-content record; independent replay attaches to the v2 release commit):

```text
519b16d43214ae6010b551dd8a8b482c78cd9bd583aec07e415e822ddbceffad  Defs.lean
771ccb63a28e836a209d205fe00a539a917a29f22a052115e77282333afbeade  GeneralTheorems.lean
149059a10f79e8877f7801b918aff9ef7ceb34ccf10744cc2a4838cd22baeaca  RefutationOpenProblem2.lean
4ba328165f972ab1235ecfb9df2504464a0df8b764ec2fc1515baf51c832ff29  InfiniteFamily.lean
c8a3cc5808dc0276c2f751a66746bc697724102b820d7ba1f68d8f85e2ae8f91  Checks.lean
2f09706223673e89b1a8925b09e649017d5b32da987660d0d1ee922d1b4024cc  lakefile.toml
ba26fcb51fb638eb6cfa32481a2d383c9aa2683696517f828b1711e8f861c8cd  lake-manifest.json
d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b  lean-toolchain
```

Note: auxiliary invariants in the table below — diameter, $\omega$, and bipartition cuts (including crossing/monochromatic triangles) — are verified by `verify_k3.py`.

---

## All 24 Verified Concrete Witnesses ([`witnesses.json`](witnesses.json))

All 24 graphs below are formally verified in Lean 4 ([`RefutationOpenProblem2.lean`](RefutationOpenProblem2.lean)) and independently verified by [`verify_k3.py`](verify_k3.py). **Bold** rows mark the graphs highlighted in the text and in Theorem 1.6; `*` marks consecutive $K_3$-degree intervals; $T_{\min} = \lceil n(n-1)/6 \rceil$; Cut reports a bipartition cut $(\vert L\vert, \vert R\vert)$ stored explicitly as `cut_L` in `witnesses.json` (part sizes attaining a given cut value are not always unique). All graphs are connected and labeled in strictly increasing $K_3$-degree order.

| $(n, r)$ | $\vert E\vert$ | $T$ | $T - \vert E\vert$ | $T / \vert E\vert$ | $T_{\min}$ | $\mathrm{diam}$ | $\omega$ | Cut (%) | $(\vert L\vert, \vert R\vert)$ | $K_3$-deg range |
|---|---:|---:|---:|---|---:|---:|---:|---:|:---:|---|
| **(22, 9)** | 99 | 99 | `0` | `1` (1.0000) | 77 | 3 | 6 | 77 (77.8%) | (11, 11) | `[3..24]*` |
| **(24, 9)** | 108 | 100 | `-8` | `25/27` (0.9259) | 92 | 3 | 6 | 86 (79.6%) | (12, 12) | `[1..24]*` |
| (23, 10) | 115 | 115 | `0` | `1` (1.0000) | 85 | 3 | 6 | 94 (81.7%) | (11, 12) | `[4..26]*` |
| **(24, 10)** | 120 | 108 | `-12` | `9/10` (0.9000) | 92 | 3 | 5 | 98 (81.7%) | (11, 13) | `[2..25]*` |
| (26, 10) | 130 | 127 | `-3` | `127/130` (0.9769) | 109 | 3 | 6 | 102 (78.5%) | (13, 13) | `[2..28]` |
| (28, 11) | 154 | 150 | `-4` | `75/77` (0.9740) | 126 | 3 | 6 | 124 (80.5%) | (14, 14) | `[2..32]` |
| (28, 12) | 168 | 164 | `-4` | `41/42` (0.9762) | 126 | 2 | 5 | 140 (83.3%) | (13, 15) | `[4..33]` |
| (32, 13) | 208 | 190 | `-18` | `95/104` (0.9135) | 166 | 3 | 5 | 175 (84.1%) | (15, 17) | `[1..37]` |
| (32, 14) | 224 | 198 | `-26` | `99/112` (0.8839) | 166 | 3 | 5 | 198 (88.4%) | (15, 17) | `[3..36]` |
| (34, 14) | 238 | 202 | `-36` | `101/119` (0.8487) | 187 | 3 | 4 | 204 (85.7%) | (16, 18) | `[1..39]` |
| (36, 15) | 270 | 224 | `-46` | `112/135` (0.8296) | 210 | 3 | 5 | 234 (86.7%) | (18, 18) | `[1..37]` |
| **(38, 16)** | 304 | 240 | `-64` | **`15/19` (0.7895)** | 235 | 3 | 5 | 276 (90.8%) | (18, 20) | `[0..47]` |
| **(40, 17)** | 340 | 272 | `-68` | `4/5` (0.8000) | 260 | 3 | 4 | 309 (90.9%) | (19, 21) | `[0..48]` |
| (42, 18) | 378 | 312 | `-66` | `52/63` (0.8254) | 287 | 3 | 4 | 342 (90.5%) | (20, 22) | `[1..52]` |
| (44, 19) | 418 | 355 | `-63` | `355/418` (0.8493) | 316 | 3 | 5 | 384 (91.9%) | (22, 22) | `[1..70]` |
| (44, 20) | 440 | 391 | `-49` | `391/440` (0.8886) | 316 | 3 | 4 | 406 (92.3%) | (21, 23) | `[3..82]` |
| (46, 20) | 460 | 390 | `-70` | `39/46` (0.8478) | 345 | 3 | 4 | 424 (92.2%) | (22, 24) | `[1..70]` |
| (48, 20) | 480 | 412 | `-68` | `103/120` (0.8583) | 376 | 3 | 4 | 434 (90.4%) | (23, 25) | `[0..75]` |
| (48, 21) | 504 | 426 | `-78` | `71/84` (0.8452) | 376 | 3 | 4 | 469 (93.1%) | (23, 25) | `[1..77]` |
| **(50, 21)** | 525 | 444 | **`-81`** | `148/175` (0.8457) | 409 | 3 | 5 | 487 (92.8%) | (25, 25) | `[0..85]` |
| (50, 22) | 550 | 498 | `-52` | `249/275` (0.9055) | 409 | 3 | 4 | 512 (93.1%) | (24, 26) | `[1..97]` |
| (52, 23) | 598 | 532 | `-66` | `266/299` (0.8896) | 442 | 3 | 4 | 553 (92.5%) | (25, 27) | `[1..102]` |
| (54, 24) | 648 | 584 | `-64` | `73/81` (0.9012) | 477 | 3 | 4 | 608 (93.8%) | (27, 27) | `[2..111]` |
| (56, 25) | 700 | 639 | `-61` | `639/700` (0.9129) | 514 | 3 | 5 | 660 (94.3%) | (28, 28) | `[3..129]` |

Note: four witnesses — $G_{38,16}$, $G_{40,17}$, $G_{48,20}$, and $G_{50,21}$ — contain a triangle-free vertex $t(0) = 0$; $G_{38,16}$ is only 5 triangles above the distinctness floor 235; $G_{22,9}$'s complement $\overline{G_{22,9}}$ is connected, $12$-regular, $\vert E\vert = 132$, $T = 253$, diameter 2, $K_3$-degrees `[24..45]*`.

<details>
<summary><strong>Expand all 24 <code>graph6</code> encodings</strong></summary>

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
- **(38, 16):** `` e??F~z{~FwZ_~?~?^?Fg?}?B{?Fw?Fw?Bk??n???F}p_^dm?x^{?q^{?Zu^?F}\C?~mW?B~KS?D|m?ODndb?@\}OR?L~s`bG?Az^?K^|H@F?Bj|o?A{\FN? ``
- **(40, 17):** `` g??F~z{~Fw^_~?~?Z_Fw??~zk?Ng?Vw?Bw??~?AFo?O?\]}n?A@?~tE_^snGFzNo?t\~?Bsui?FxnC?FuLSCANriA?Nm]e?Ffeo`K_@@|}?\|ohW?Bt|`bb_@mKn_?VduyP ``
- **(42, 18):** `` i?{GVnu|fk]o|_|_@N~k?A]ve?nk@Vk@Rs?g|?IEk@O]oC?A^PZA\c~@NyE_R{kOAJ|}?H~SSNc@OErk?AVwH}TS@AQtz?|c@OD}@MiQ_ZA^RM?o?Et~TJ?CW~uToA{nv?s?@TzLj_E?IvuuG ``
- **(44, 19):** `` k??F~wB~Nx^c~G~G^CFX?~GB[_Fx?Fx?B{???s~~h??~c?A?u^x~??C~c??OE^zY?F~ZSBNvh?E~tJ?E~LX?B^vGanG?@fOCzz\?_Yv{CB?vMbWC?vnqX?_WztgIGAuZZCk[?@SbnwK_Ax|mW?{Fzj`?@BofVLs ``
- **(44, 20):** `` k?B~vrw}Fo?~}@}@^?_Nv}@FwCV_GfoG_Fzm}@CGNvY~?AD@}Jt@yxt?~XWfo?`V@}zscFxisVoG@F^OG_TGErnSR@}wsCOMf]gE?~[oeWu@CMxDm@CG~f?nPygWoNU]WFU]@?JZ]wBZ|SPr_@t]guwo?J]Vnt? ``
- **(46, 20):** `` m??F~z{~Fw^_~??~~_NwA~?R{@FwA?F|WB{}?~ffwA@]_GK}?O[?~mBZ_GMNW?Aa?zkbkA}uIoFtcLfo?AaKB}[KP|?O[AgFhw[i_ZttsGn??\Ra?~abkSL_GMLvoF|{gcF?]Jb|[_[@@r^sO@k}[qk?EDk\aRK?D}Jrv@?AnaI]ro ``
- **(48, 20):** `` oFwWvNex_rbMx`p`BM^KXE[sXrVKWWrefeKcxb?VKXO[Pd_xaH?xbBOBIWU~KPQ@EWsMvcGl?nGXY??reC{KWrQ}AhbIOGZKHY@RbMITaPE[_FTEwbJOAAaEYVqeGBed~cMEOsHtaGXR?uWW?RAduM_WKWIPvm[?pQZUvk?BJPZjx_?CVvmMW??Euxijp ``
- **(48, 21):** `` o???F~}~f{]o~_~_^oFw?~_B}??B}~{?B{?A}_?_B|x?N}i~_?b?^~O~O?Pn{?CQ~_?bO@~xo|{??YGBvbds@~Hyqr_?b@WBxzc]_L~eTA|_?aWY?^~SGClo?Ph\gBxXdsD?H~Wic{@~xoq@OAyjc{lOAnj`e`??v|pQQPF_?bdNvW?R~kolJ??Pm~Uww ``
- **(50, 21):** `` q??F~z{~Fw^_~?~??^~w@~?B{?ew?Fg@?B}^~?GGF}}~_CC~??G?~Vd_^XioFwmkn?G?[B~JTNW@@QGF]}KVw??`p?}Fpano@?Rg?]yaPT|?GIHD?tutaM?^YQdTOF][cRC?LrpaigAvZAGiBO@@Pylw?}uKS[k@M^uAeI?vvu?aB?g@@phyz`_C@yY]m?IPTf}o`??No[j\F_ ``
- **(50, 22):** `` q???F~}~f{^o~_~_^oF{?~_?@~^{?N{?Jw?C?^}^w?G_L~[~_@@~_@D?N~T^k?Gg~_?DG@{zj^{?GhV{?G@G@}YyZt_@DHGBvFUuTO?acd?^}Xsd?^}o_t?Nv|ZIGBnFOug?N}yqBO@|Yj\COAvpTug?BfrQsgDM?CSDn^?B{yUTcWBjEUegQ_@|\QZCTN_?DsMVn??EyZ|tR? ``
- **(52, 23):** `` s?{NngJ|GU}d|IAt}dNhO|IRs`FhQ?Ud{JU{|IO^hQB@Yvb|AOX|IOX]cGK_Ul{eApfezsh@cOUh{dGUlKuJsh@cYATNexNhQAGu`YrrScxIOGEt{IOH?pU`GKbW_Ul|r?BAsnaX@wJUqJCJ_Ul{R@RGSLwvLVBSg@_JS}AdkcwIw_El{T?]BMDGKB^fb?TBel[w]@I?RVSv~??LQvlZv??Cin\uxc ``
- **(54, 24):** `` u???F~}~f{^o~_~_^oF{??^z}??B}F{?V}?I~_Afs?S^o@O?^|^~_A__Nqnm{?S@z_A_g@|t\OB~jqvk?SCK@~p{P~_A_gNw?SDH^o?OC_~?A_Hg?]|V]T?L]lzJoB~hoQ|?\|JUF_@}ttW]OBZjqr[D{?SDNFo@vD{X[@?\|ZET_?@zjyQ[P?F]bjIo]?VlDUV`U?V|ZSqAO?@}mJjwEJc?SNl?d^B_A_jnzkS??JwE|^^O ``
- **(56, 25):** `` w???F~}~f{^o~_?^~oNwA?^jy?F{AV{AR}@G~?QF{AO?Ju~~_Q??^D}?Nq}V{AOJ~_Q@W@}TyGB|msfsA?JK?}viP?^l}eOBxn`q]oH?kf~_Q@Xi~_A@PM]oH?kuD{?OBLp?]huaX{@}uqGFOBtmsaKf[AOJLO\]@GDehN?^lmeD[WBDhsuNbXoH?kpPx?^lueOKL?XLyePwP_MunHGMKg?|jsaN|I?ZlgfOwZG}@GDz{MHg?|n{qIkKO?AVsL~kv? ``

</details>

---

## Balanced Infinite Family ([`infinite_family_cert.json`](infinite_family_cert.json), [`InfiniteFamily.lean`](InfiniteFamily.lean))

A balanced zero-overlap bipartite-cut construction (`|L| = |R| = 25k`) using two-scale running-sum matrices and the parity-uniform centered coordinate $\varphi_Q$ (skipping $0$ when $Q$ is even), with parameters $m = 25 = 10 + 15$, $\delta = 6$, $e = 17$, $r_0 = 19$ (**odd**), $c_0 = 13$, $\sum d_L^2 = 92$, $\sum d_R^2 = 76$ ($\sum d^2 = 168$), $D = 205$, $W = 71$ ($h = 35$), **$DW = 14{,}555$**.

For every integer $s \ge 0$, setting $\tau = s + 1$ and $k = 14555\tau$:
- $n = 50k$, $r = 19k = 276545(s+1)$ (**odd** for even $s$, **even** for odd $s$)
- $\vert E(\mathcal{G}_s)\vert = 475k^2$
- $T(\mathcal{G}_s) = 442k^2 - 168k$
- $475 T(\mathcal{G}_s) - 442 \vert E(\mathcal{G}_s)\vert = -79800 k < 0$
- $\vert E(\mathcal{G}_s)\vert - T(\mathcal{G}_s) = 33k^2 + 168k = \frac{33}{2500} n^2 + \frac{84}{25} n$

First two members:
- $\mathcal{G}_0$ ($s = 0, k = 14{,}555$, **odd** $r = 276{,}545$): $n = 727{,}750$, $\vert E\vert = 100{,}627{,}811{,}875$, $T = 93{,}634{,}381{,}810$, $T/\vert E\vert \approx 0.93050202$;
- $\mathcal{G}_1$ ($s = 1, k = 29{,}110$, **even** $r = 553{,}090$): $n = 1{,}455{,}500$, $\vert E\vert = 402{,}511{,}247{,}500$, $T = 374{,}542{,}417{,}720$, $T/\vert E\vert \approx 0.93051417$.

---

## C++17 Solver ([`k3_vns_pro.cpp`](k3_vns_pro.cpp))

Standard C++17 (compiles cleanly with GCC and Clang with `-Wall -Wextra -Werror`):

```bash
g++ -O3 -std=c++17 -pthread k3_vns_pro.cpp -o k3_vns_pro
./k3_vns_pro <find|minT> <threads> <secs> <n> <r> [init_cap_T] [seed_file] [stop_on_first] [rng_seed]
# Example: search for (24, 9) minimizing triangles below 108 on 8 threads for 30s
./k3_vns_pro minT 8 30 24 9 108 - 0 42
```

---

## Repository Contents

| File | Description |
|---|---|
| [`paper.pdf`](paper.pdf) / [`paper.tex`](paper.tex) | Complete preprint (unchanged from v1) with full proofs, adjacency tables for $G_{24,9}$ and $G_{22,9}/\overline{G_{22,9}}$, all 24 `graph6` strings (Appendix A), and full balanced integer certificate (Appendix B). |
| [`Defs.lean`](Defs.lean) | Shared Lean 4 definitions (`triangleDegree`, `IsK3Irregular`) and triangle-counting identities imported by the three proof modules and `Checks.lean`. |
| [`GeneralTheorems.lean`](GeneralTheorems.lean) | Lean 4 formalization of complementation (Lemma 2.1(a)), Lemma 2.3, Theorem 1.3 ($6T \ge 4\vert E\vert + n$), weak form ($3T \ge 2\vert E\vert$ for $n \ge 0$ regular $K_3$-irregular graphs), and Propositions 1.4–1.5 ($2r \le n \le 3r+1$ and connectivity). |
| [`RefutationOpenProblem2.lean`](RefutationOpenProblem2.lean) | Lean 4 formalization of all 24 small-regularity witnesses ($9 \le r \le 25$), $\overline{G_{22,9}}$, and Theorems 1.1 and 1.6. |
| [`InfiniteFamily.lean`](InfiniteFamily.lean) | Lean 4 formalization of Theorem 1.2 for all $s \in \mathbb{N}$ ($k = 14555(s+1)$, odd and even regularities). |
| [`Checks.lean`](Checks.lean) | Audit target in `defaultTargets`: 3 `rfl` definitional unfolding checks, 17 exact top-level signature guards, and 17 `#guard_msgs in #print axioms` guards. |
| [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json), [`lean-toolchain`](lean-toolchain) | Reproducible Lake project pinned to `leanprover/lean4:v4.34.1` and Mathlib `v4.34.1` (`autoImplicit = false`, `warningAsError = true`). |
| [`certxiv.json`](certxiv.json) | certXiv verification manifest declaring `verify_k3.py` and the root Lean 4 package. |
| [`witnesses.json`](witnesses.json) | All 24 verified connected witnesses (edge lists, `sorted_td`, `graph6`, ratios, diameters, clique numbers, explicit `cut_L` bipartitions, complements). |
| [`infinite_family_cert.json`](infinite_family_cert.json) | Complete exact balanced integer certificate for $\mathcal{G}_s$. |
| [`verify_k3.py`](verify_k3.py) | Standalone Python 3 (stdlib-only, `-BO`-safe) verifier for `witnesses.json` (including crossing/monochromatic triangles on stored `cut_L`), `infinite_family_cert.json`, $150\times 150$ & $200\times 200$ $(A^3)/2$ tests, and concrete $\mathcal{G}_0, \mathcal{G}_1$. |
| [`k3_vns_pro.cpp`](k3_vns_pro.cpp) | Multithreaded C++17 steepest-descent + VNS solver (discovery tool only; not part of verification). |
| [`.github/workflows/verify.yml`](.github/workflows/verify.yml) | Automated CI verifying `verify_k3.py` (`-B` and `-BO`), tokenized Lean hygiene + `Checks.lean` coverage, strict C++ build, sequential `lake build`, and `lake env leanchecker --fresh Checks`. |

---

## v2 Errata & Verification Note

[`paper.pdf`](paper.pdf) and [`paper.tex`](paper.tex) are kept **unchanged from v1** in this package. The following notes address the points raised in the certXiv v1 review (`certxiv:2612.00155v1`):

1. **Weak lower-bound hypotheses (`paper.tex` §6.2, line 610):** The unchanged sentence in `paper.tex` line 610 reads *"(including $3T(G) \ge 2\vert E(G)\vert$ for all finite graphs and connectivity for $n \ge 1$)"* (and v1 `README.md` line 25 similarly omitted the graph-class hypotheses). Both statements apply **only to finite simple $r$-regular $K_3$-irregular graphs** (with $T(G) \le \vert E(G)\vert$ also required for connectivity), matching the actual Lean signatures [`three_mul_triangles_ge_two_mul_edges`](GeneralTheorems.lean#L769) and [`connected_of_triangles_le_edges`](GeneralTheorems.lean#L837) — dropping regularity and $K_3$-irregularity makes $3T \ge 2\vert E\vert$ false (e.g., $K_2$). Fixed in `README.md` above; `paper.tex` retains the v1 text.
2. **Independent replay vs. author-side Lean verification:** In v1 (commit `e9870ae27936ea7754c4b4cfdb0a24547942d7ba`), certXiv recorded an independently replayed Docker-sandboxed Python check (`verify_k3.py`, **TCB-2**), while its GitHub Actions Lean replay (`job-560162100a88`) stayed stuck in `queued` without completing. The Lean timings and `leanchecker --fresh` passes in the table above are **author-side** on the exact SHA-256-pinned v2 files; independent TCB-0 confirmation depends on certXiv's v2 replay (and `.github/workflows/verify.yml` on the v2 release commit). Note also that Table 3 of the unchanged v1 manuscript still lists the original three-file layout and ~116 s umbrella-import timings rather than the v2 five-file layout (`Defs.lean` + `Checks.lean` + three proof modules).
3. **`verify_k3.py` scope and v2 updates:** `verify_k3.py` now checks exact crossing vs. monochromatic triangle counts for every stored bipartition `cut_L` (confirming $189/202 \approx 93.56\%$ to $100.0\%$ across the 16 graphs with $r \ge 14$, and monochromatic-triangle-free cuts in $G_{42,18}$ and $G_{54,24}$), clarifies that the $\mathcal{G}_0, \mathcal{G}_1$ checks evaluate all $50k$ vertex $K_3$-degrees via the linear zero-overlap formula (Lemma 4.1) from explicitly verified $O(k)$ cell row/column sums plus **two** direct entry-level 0/1 comparisons (`X1[9, k//3]` and `Y2[14, k//3]`, fixing the v1 comment that listed four classes `X1[9], X2[14], Y1[9], Y2[14]`), and replaces all `assert` statements with an explicit `check()` helper so checks remain active under `python3 -BO`. Maximum-cut optimality (including for $G_{22,9}$) is outside the verifier.
4. **Heuristic solver details (`k3_vns_pro.cpp`) and discovery package versions:** In `k3_vns_pro.cpp`, the initial greedy triangle-reduction loop (line 637) triggers when `total_3T > cap_3T + 9`, i.e., when $T(G) > T_{\mathrm{cap}} + 3$ (exceeding the cap by more than $3$, rather than any $T(G) > T_{\mathrm{cap}}$), running up to $5{,}000$ random non-increasing $2$-switches until $T(G) \le T_{\mathrm{cap}}$ (and shaking at line 603 rejects triangle-increasing moves only when `total_3T > cap_3T + 24`, i.e., $T(G) > T_{\mathrm{cap}} + 8$). In `stevanovic_f3_scaled()` (line 174), `(1000000LL * n) / ((int64_t)gap * n + 1)` uses C++ integer division (truncation / `floor`), rather than `round` as stated in the inline comment on line 160. Exact versions of the Python packages (`scipy` / HiGHS and `ortools` / CP-SAT) used during offline v1 certificate discovery were not recorded at discovery time; verification of `infinite_family_cert.json` does not depend on them.
5. **Self-contained derivation of $n \ge 20$:** Combining the regularity threshold $r \ge 9$ with complement invariance (`isRegular_and_isK3Irregular_compl`) gives $n - 1 - r \ge 9$, hence $n \ge 19$. At $n = 19$ the unique remaining value $r = 9$ is excluded by handshaking parity ($nr = 171$ is odd), so every regular $K_3$-irregular graph of order $n \ge 2$ satisfies $n \ge 20$.

---

## Citation

```bibtex
@article{quintero2026regulark3irregular,
  author  = {Bernardo Quintero},
  title   = {Regular {$K_3$}-irregular graphs with fewer triangles than edges, and a {$9$}-regular example of order {$22$}},
  journal = {AIRR.SCIENCE},
  year    = {2026},
  month   = dec,
  note    = {AIRR ID: ARR-2026-4VAZYHXK6791B9TF (v1); ARK: ark:/77985/a1arr20264vazyhxk6791b9tf.v1},
  url     = {https://airr.science/papers/ARR-2026-4VAZYHXK6791B9TF/}
}
```

## AI-Assistance Disclosure & References

During the preparation of this work, the author made substantial use of an AI research assistant (Antigravity / Gemini) to design and run computational search scripts, formulate and refine the balanced analytic infinite-family construction, author the Lean 4 formal proofs, and draft and polish the manuscript. All main theorems compile and pass `Checks.lean` and `lake env leanchecker --fresh` under the Lean 4 proof kernel (`v4.34.1`, zero `sorry`, zero `native_decide`, standard axioms only; see the v2 verification record above distinguishing author-side Lean checks from independent certXiv replay), and the explicit graphs and integer certificate behind Theorems 1.1, 1.2, and 1.6 are additionally checked independently by [`verify_k3.py`](verify_k3.py). See the dedicated disclosure section in [`paper.tex`](paper.tex).

- A. Hak, S. Kozerenko, A. Serdiuk, *Regular K₃-irregular graphs*, [arXiv:2507.18776v2](https://arxiv.org/abs/2507.18776).
- A. Hak, S. Kozerenko, A. Serdiuk, *There is no 8-regular K₃-irregular graph*, [arXiv:2609.37978v3](https://arxiv.org/abs/2609.37978).
- Z. Zhang, *Regular K₃-irregular graphs of every regularity at least nine*, [arXiv:2610.08478](https://arxiv.org/abs/2610.08478).
- D. Stevanović et al., *On regular triangle-distinct graphs*, *Comput. Appl. Math.* **43** (2024), article no. 336.

## License

Code and Lean 4 formalizations are released under the **MIT License**; paper and datasets are released under **CC BY 4.0** (see [`LICENSE`](LICENSE)).
