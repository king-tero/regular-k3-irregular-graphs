import Mathlib

/-!
# Explicit Balanced Infinite Family of Regular `K₃`-Irregular Graphs with `T(G) < (442/475) |E(G)|`

Self-contained, pure-kernel formal proof (zero `sorry`, zero `native_decide`, standard Lean
axioms `[propext, Classical.choice, Quot.sound]` only) of a completely balanced explicit
infinite family of connected regular `K₃`-irregular graphs answering Question 2 of Hak,
Kozerenko, and Serdiuk (*Regular K₃-irregular graphs*, `arXiv:2507.18776v2`, Section 8,
Question 2) in the negative across **both odd and even regularities**.

For every `s : ℕ`, let `t := s + 1`, `M := 205 * t`, and `k := 14555 * t` (`D = 205`, `W = 71`,
`D * W = 14555`). Using the parity-uniform centered coordinate `φ_M` (skipping `0` when `M` is
even), we construct an explicit balanced simple graph `G` (`|L| = |R| = 25 * k`) on
`n = 50 * k` vertices with:
- `G.Connected` (diameter at most `3`),
- `G.IsRegularOfDegree (19 * k)` (**odd** for every even `s`, **even** for every odd `s`),
- `IsK3Irregular G` (all `n` vertex triangle-degrees are pairwise distinct),
- `|E(G)| = 475 * k²`,
- `T(G) = 442 * k² - 168 * k`,
- `475 * T(G) < 442 * |E(G)|` (`T(G) / |E(G)| → 442/475 ≈ 0.9305` from below),
- `|E(G)| - T(G) = 33 * k² + 168 * k = Ω(n²)`.

The first two graphs in the family are:
- `s = 0` (`t = 1`, `k = 14555`, **odd** regularity): `n = 727750`, `r = 276545`,
  `|E| = 100627811875`, `T = 93634381810`;
- `s = 1` (`t = 2`, `k = 29110`, **even** regularity): `n = 1455500`, `r = 553090`,
  `|E| = 402511247500`, `T = 374542417720`.
-/

open SimpleGraph Finset

namespace RegularK3Irregular

/-! ### Core Definitions -/

/-- The `K₃`-degree (triangle-degree) of a vertex `v` in a finite simple graph `G`:
the number of triangles (`3`-cliques) of `G` that contain `v`. -/
def triangleDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  ((G.cliqueFinset 3).filter (fun s => v ∈ s)).card

/-- A finite simple graph `G` is `K₃`-irregular (triangle-distinct) if all vertices have
pairwise distinct `K₃`-degrees. -/
def IsK3Irregular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  Function.Injective (triangleDegree G)

/-! ### Helper Identities -/

private lemma card_nbr_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (v : V) :
    (G.neighborFinset v).card = r := by
  rw [G.card_neighborFinset_eq_degree, hreg v]

private lemma twice_card_edges_of_reg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) :
    2 * G.edgeFinset.card = Fintype.card V * r := by
  have h := G.sum_degrees_eq_twice_card_edges
  have hs : ∑ v : V, G.degree v = Fintype.card V * r := by
    rw [Finset.sum_congr rfl (fun v _ => hreg v), Finset.sum_const, Finset.card_univ, smul_eq_mul]
  omega

/-- Double-counting triangles by vertices: `∑ v, triangleDegree G v = 3 * T(G)`. -/
theorem sum_triangleDegree_eq_three_mul_card_triangles {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ v : V, triangleDegree G v) = 3 * (G.cliqueFinset 3).card := by
  unfold triangleDegree
  have hdouble := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (r := fun (v : V) (s : Finset V) => v ∈ s) (s := Finset.univ) (t := G.cliqueFinset 3)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hdouble
  rw [hdouble]
  have h3 : ∀ s ∈ G.cliqueFinset 3, (Finset.univ.filter (fun v => v ∈ s)).card = 3 := by
    intro s hs
    have hfilt : Finset.univ.filter (fun v => v ∈ s) = s := by ext x; simp
    rw [hfilt]
    exact (SimpleGraph.mem_cliqueFinset_iff.mp hs).2
  rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Twice the `K₃`-degree of `v` equals the sum of common-neighbor counts over `N(v)`:
`2 * triangleDegree G v = ∑ u ∈ N(v), (N(u) ∩ N(v)).card`. -/
theorem two_mul_triangleDegree_eq_sum_common {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    2 * triangleDegree G v =
      ∑ u ∈ G.neighborFinset v, (G.neighborFinset u ∩ G.neighborFinset v).card := by
  set Nv := G.neighborFinset v
  set P : Finset (V × V) := (Nv ×ˢ Nv).filter (fun p => G.Adj p.1 p.2)
  set Tv : Finset (Finset V) := (G.cliqueFinset 3).filter (fun s => v ∈ s)
  -- Express P.card by fibers over Prod.fst
  have hP_card : P.card = ∑ u ∈ Nv, (G.neighborFinset u ∩ Nv).card := by
    have hf := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := P) (t := Nv)
      (fun p hp => by have h' : (p.1 ∈ Nv ∧ p.2 ∈ Nv) ∧ G.Adj p.1 p.2 := by simpa [P] using hp
                      exact h'.1.1)
    rw [hf]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.card_bij (fun p _ => p.2)
    · intro ⟨a, w⟩ hp
      simp only [P, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨⟨_, hwn⟩, haw⟩, rfl⟩ := hp
      exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G a w).mpr haw, hwn⟩
    · intro ⟨a₁, w₁⟩ h1 ⟨a₂, w₂⟩ h2 hw
      simp only [Finset.mem_filter] at h1 h2
      ext <;> simp_all
    · intro w hw
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
      exact ⟨(u, w), by simp [P, hu, hw.1, hw.2], rfl⟩
  rw [← hP_card]
  unfold triangleDegree
  change 2 * Tv.card = P.card
  symm
  have hfib_sum := Finset.card_eq_sum_card_fiberwise
    (f := fun p : V × V => ({v, p.1, p.2} : Finset V)) (s := P) (t := Tv) (by
      intro ⟨u, w⟩ hp
      have hp' : (u ∈ Nv ∧ w ∈ Nv) ∧ G.Adj u w := by
        simpa [P] using hp
      have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hp'.1.1
      have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hp'.1.2
      have huw : G.Adj u w := hp'.2
      have h1 : v ≠ u := G.ne_of_adj hvu
      have h2 : v ≠ w := G.ne_of_adj hvw
      have h3 : u ≠ w := G.ne_of_adj huw
      simp only [Tv, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff,
        SimpleGraph.isClique_iff, Set.Pairwise, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨⟨?_, ?_⟩, Or.inl trivial⟩
      · rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy
        · exact absurd rfl hxy
        · exact hvu
        · exact hvw
        · exact hvu.symm
        · exact absurd rfl hxy
        · exact huw
        · exact hvw.symm
        · exact huw.symm
        · exact absurd rfl hxy
      · rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
            Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton])
  rw [hfib_sum]
  have hfib : ∀ s ∈ Tv, (P.filter (fun p => ({v, p.1, p.2} : Finset V) = s)).card = 2 := by
    intro s hs
    simp only [Tv, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff,
      SimpleGraph.isNClique_iff] at hs
    rcases hs with ⟨⟨hcl, hcard⟩, hvs⟩
    have herase : (s.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvs, hcard]
    rcases Finset.card_eq_two.mp herase with ⟨a, b, hab, hset⟩
    have hae : a ∈ s.erase v := by rw [hset]; simp
    have hbe : b ∈ s.erase v := by rw [hset]; simp
    have has : a ∈ s := Finset.mem_of_mem_erase hae
    have hbs : b ∈ s := Finset.mem_of_mem_erase hbe
    have hva : v ≠ a := (Finset.ne_of_mem_erase hae).symm
    have hvb : v ≠ b := (Finset.ne_of_mem_erase hbe).symm
    have hGva : G.Adj v a := hcl hvs has hva
    have hGvb : G.Adj v b := hcl hvs hbs hvb
    have hGab : G.Adj a b := hcl has hbs hab
    have hs_eq : s = {v, a, b} := by rw [← Finset.insert_erase hvs, hset]
    have hfilt : P.filter (fun p => ({v, p.1, p.2} : Finset V) = s) = {(a, b), (b, a)} := by
      ext ⟨u, w⟩
      simp only [P, Nv, Finset.mem_filter, Finset.mem_product, SimpleGraph.mem_neighborFinset,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hvu, hvw⟩, huw⟩, heq⟩
        have hu_in : u ∈ ({a, b} : Finset V) := by
          rw [← hset, Finset.mem_erase, ← heq]
          exact ⟨G.ne_of_adj hvu.symm, by simp⟩
        have hw_in : w ∈ ({a, b} : Finset V) := by
          rw [← hset, Finset.mem_erase, ← heq]
          exact ⟨G.ne_of_adj hvw.symm, by simp⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hw_in
        rcases hu_in with rfl | rfl <;> rcases hw_in with rfl | rfl
        · exact absurd rfl (G.ne_of_adj huw)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl (G.ne_of_adj huw)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨hGva, hGvb⟩, hGab⟩, hs_eq.symm⟩
        · refine ⟨⟨⟨hGvb, hGva⟩, hGab.symm⟩, ?_⟩
          rw [hs_eq]; ext x; simp [or_comm]
    rw [hfilt, Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]


/-! ### Part 1: Fast Kernel Checkers & Isomorphism Transport -/

private def allFinB (P : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allFinB P n && P n

private lemma allFinB_spec (P : ℕ → Bool) :
    ∀ n, allFinB P n = true → ∀ i < n, P i = true
  | 0, _, _, hi => by omega
  | n + 1, h, i, hi => by
    simp only [allFinB, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · exact allFinB_spec P n h.1 i hlt
    · exact h.2

private def sumFinN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumFinN f n + f n

private lemma sum_fin_eq_sumFinN {n : ℕ} (f : ℕ → ℕ) :
    (∑ i : Fin n, f i.val) = sumFinN f n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, sumFinN]
    simp only [Fin.val_castSucc, Fin.val_last, ih]

private def sumFinZ (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumFinZ f n + f n

private lemma sum_fin_eq_sumFinZ {n : ℕ} (f : ℕ → ℤ) :
    (∑ i : Fin n, f i.val) = sumFinZ f n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, sumFinZ]
    simp only [Fin.val_castSucc, Fin.val_last, ih]

private lemma two_mul_triangleDegree_eq_sum_triple {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    2 * triangleDegree G v =
      ∑ u : V, ∑ w : V, if G.Adj v u ∧ G.Adj v w ∧ G.Adj u w then 1 else 0 := by
  rw [two_mul_triangleDegree_eq_sum_common]
  have hnv : G.neighborFinset v = Finset.univ.filter (fun u => G.Adj v u) := by
    ext u; simp [SimpleGraph.mem_neighborFinset]
  rw [hnv, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : G.Adj v u
  · simp only [h, ↓reduceIte, true_and, ← Finset.card_filter]
    congr 1; ext w
    simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_comm]
  · simp [h]

private lemma triangleDegree_congr {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : V) : triangleDegree G v = triangleDegree H (e v) := by
  have h1 := two_mul_triangleDegree_eq_sum_triple G v
  have h2 := two_mul_triangleDegree_eq_sum_triple H (e v)
  have hsum :
      (∑ u : V, ∑ w : V, if G.Adj v u ∧ G.Adj v w ∧ G.Adj u w then 1 else 0) =
      (∑ u' : W, ∑ w' : W, if H.Adj (e v) u' ∧ H.Adj (e v) w' ∧ H.Adj u' w' then 1 else 0) := by
    rw [← Equiv.sum_comp e.toEquiv]
    apply Finset.sum_congr rfl; intro u _
    rw [← Equiv.sum_comp e.toEquiv]
    apply Finset.sum_congr rfl; intro w _
    simp only [RelIso.coe_fn_toEquiv, e.map_rel_iff]
  omega

private lemma isK3Irregular_of_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (hG : IsK3Irregular G) : IsK3Irregular H := by
  intro x y hxy
  have h1 : triangleDegree G (e.symm x) = triangleDegree G (e.symm y) := by
    rw [triangleDegree_congr e (e.symm x), triangleDegree_congr e (e.symm y)]
    simpa using hxy
  exact e.symm.injective (hG h1)

private lemma card_edges_of_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.edgeFinset.card = H.edgeFinset.card := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 := H.sum_degrees_eq_twice_card_edges
  have hs : ∑ v : V, G.degree v = ∑ w : W, H.degree w := by
    rw [← Equiv.sum_comp e.toEquiv]
    apply Finset.sum_congr rfl; intro v _
    exact (e.degree_eq v).symm
  omega

private lemma card_triangles_of_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : (G.cliqueFinset 3).card = (H.cliqueFinset 3).card := by
  have h1 := sum_triangleDegree_eq_three_mul_card_triangles G
  have h2 := sum_triangleDegree_eq_three_mul_card_triangles H
  have hs : ∑ v : V, triangleDegree G v = ∑ w : W, triangleDegree H w := by
    rw [← Equiv.sum_comp e.toEquiv]
    apply Finset.sum_congr rfl; intro v _
    exact triangleDegree_congr e v
  omega

/-! ### Part 2: Running-Sum Matrix Lemma -/

private def prefixSum {k : ℕ} (r : Fin k → ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 => prefixSum r x + if h : x < k then r ⟨x, h⟩ else 0

private lemma prefixSum_eq_sum {k : ℕ} (r : Fin k → ℕ) :
    prefixSum r k = ∑ x : Fin k, r x := by
  have h : ∀ m, m ≤ k →
      prefixSum r m = ∑ x ∈ Finset.range m, (if hx : x < k then r ⟨x, hx⟩ else 0) := by
    intro m
    induction m with
    | zero => intro _; simp [prefixSum]
    | succ m ih =>
      intro hm
      rw [prefixSum, Finset.sum_range_succ, ih (by omega)]
  rw [h k (le_refl k)]
  rw [← Fin.sum_univ_eq_sum_range (fun x => if hx : x < k then r ⟨x, hx⟩ else 0) k]
  apply Finset.sum_congr rfl; intro x _; simp [x.isLt]

private def wrapHit (k a len y : ℕ) : ℕ :=
  if (y + k - a % k) % k < len then 1 else 0

private lemma nat_div_of_bounds {k z c : ℕ} (hk : 0 < k) (h1 : k * c ≤ z) (h2 : z < k * (c + 1)) :
    z / k = c := by
  rw [Nat.mul_add, Nat.mul_one] at h2
  have hz : z = k * c + (z - k * c) := by omega
  rw [hz, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), Nat.add_zero]

private lemma nat_mod_of_ge {k z : ℕ} (h1 : k ≤ z) (h2 : z < 2 * k) : z % k = z - k := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

/-- Telescoping floor-difference identity for cyclic interval membership. -/
private lemma wrapHit_add_div {k a len y : ℕ} (hk : 0 < k) (hy : y < k) (hlen : len ≤ k) :
    wrapHit k a len y + (a + (k - 1 - y)) / k = (a + len + (k - 1 - y)) / k := by
  set q := a / k
  set p := a % k
  have ha : a = k * q + p := (Nat.div_add_mod a k).symm
  have hp : p < k := Nat.mod_lt a hk
  have hd1 : (a + (k - 1 - y)) / k = q + (p + (k - 1 - y)) / k := by
    rw [ha, Nat.add_assoc, Nat.mul_add_div hk]
  have hd2 : (a + len + (k - 1 - y)) / k = q + (p + len + (k - 1 - y)) / k := by
    have : a + len + (k - 1 - y) = k * q + (p + len + (k - 1 - y)) := by omega
    rw [this, Nat.mul_add_div hk]
  unfold wrapHit
  change (if (y + k - p) % k < len then 1 else 0) + _ = _
  rw [hd1, hd2]
  by_cases hpy : p ≤ y
  · have hm : (y + k - p) % k = y - p := by
      have := nat_mod_of_ge (k := k) (z := y + k - p) (by omega) (by omega); omega
    have hq1 : (p + (k - 1 - y)) / k = 0 := Nat.div_eq_of_lt (by omega)
    rw [hm, hq1]
    by_cases hlt : y - p < len
    · have hq2 : (p + len + (k - 1 - y)) / k = 1 :=
        nat_div_of_bounds hk (by omega) (by omega)
      simp [hlt, hq2]; omega
    · have hq2 : (p + len + (k - 1 - y)) / k = 0 := Nat.div_eq_of_lt (by omega)
      simp [hlt, hq2]
  · have hm : (y + k - p) % k = y + k - p := Nat.mod_eq_of_lt (by omega)
    have hq1 : (p + (k - 1 - y)) / k = 1 := nat_div_of_bounds hk (by omega) (by omega)
    rw [hm, hq1]
    by_cases hlt : y + k - p < len
    · have hq2 : (p + len + (k - 1 - y)) / k = 2 :=
        nat_div_of_bounds hk (by omega) (by omega)
      simp [hlt, hq2]; omega
    · have hq2 : (p + len + (k - 1 - y)) / k = 1 :=
        nat_div_of_bounds hk (by omega) (by omega)
      simp [hlt, hq2]

/-- Running-sum `k × k` Boolean matrix with exact row sums `r x` and constant column sums `c`
whenever `∑ x, r x = c * k`. -/
def rsMat {k : ℕ} (r : Fin k → ℕ) (x y : Fin k) : Bool :=
  decide ((y.val + k - prefixSum r x.val % k) % k < r x)

private lemma rsMat_row_sum {k : ℕ} (hk : 0 < k) (r : Fin k → ℕ)
    (x : Fin k) (hr : r x ≤ k) :
    (∑ y : Fin k, if rsMat r x y = true then (1 : ℤ) else 0) = (r x : ℤ) := by
  have hnat : (∑ y : Fin k, if rsMat r x y = true then (1 : ℕ) else 0) = r x := by
    rw [← Finset.card_filter]
    set p := prefixSum r x.val % k
    have hp : p < k := Nat.mod_lt _ hk
    symm; rw [← Finset.card_range (r x)]
    refine Finset.card_bij (fun z _ => (⟨(p + z) % k, Nat.mod_lt _ hk⟩ : Fin k)) ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_range] at hz; rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [rsMat, decide_eq_true_eq]
      change ((p + z) % k + k - p) % k < r x
      by_cases hlt : p + z < k
      · have h1 : (p + z) % k = p + z := Nat.mod_eq_of_lt hlt
        have h2 : (p + z + k - p) % k = z := by
          have := nat_mod_of_ge (k := k) (z := p + z + k - p) (by omega) (by omega); omega
        rw [h1, h2]; exact hz
      · have h1 : (p + z) % k = p + z - k := nat_mod_of_ge (by omega) (by omega)
        have h2 : (p + z - k + k - p) % k = z := by
          rw [show p + z - k + k - p = z by omega]; exact Nat.mod_eq_of_lt (by omega)
        rw [h1, h2]; exact hz
    · intro z1 h1 z2 h2 heq
      rw [Finset.mem_range] at h1 h2
      have hv : (p + z1) % k = (p + z2) % k := congrArg Fin.val heq
      by_cases c1 : p + z1 < k <;> by_cases c2 : p + z2 < k
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
      · rw [Nat.mod_eq_of_lt c1, nat_mod_of_ge (k := k) (z := p + z2) (by omega) (by omega)] at hv; omega
      · rw [nat_mod_of_ge (k := k) (z := p + z1) (by omega) (by omega), Nat.mod_eq_of_lt c2] at hv; omega
      · rw [nat_mod_of_ge (k := k) (z := p + z1) (by omega) (by omega),
            nat_mod_of_ge (k := k) (z := p + z2) (by omega) (by omega)] at hv; omega
    · intro y hy
      rw [Finset.mem_filter] at hy; simp only [rsMat, decide_eq_true_eq] at hy
      have hlt : (y.val + k - p) % k < r x := hy.2
      refine ⟨(y.val + k - p) % k, Finset.mem_range.mpr hlt, Fin.ext ?_⟩
      dsimp only
      by_cases hpy : p ≤ y.val
      · have h1 : (y.val + k - p) % k = y.val - p := by
          have := nat_mod_of_ge (k := k) (z := y.val + k - p) (by omega) (by omega); omega
        rw [h1, show p + (y.val - p) = y.val by omega, Nat.mod_eq_of_lt y.isLt]
      · have h1 : (y.val + k - p) % k = y.val + k - p := Nat.mod_eq_of_lt (by omega)
        rw [h1, show p + (y.val + k - p) = y.val + k by omega]
        have := nat_mod_of_ge (k := k) (z := y.val + k) (by omega) (by omega); omega
  have hcast := congrArg (Nat.cast (R := ℤ)) hnat
  push_cast at hcast
  simpa only [apply_ite (Nat.cast (R := ℤ)), Nat.cast_one, Nat.cast_zero] using hcast

private lemma rsMat_col_sum {k : ℕ} (hk : 0 < k) (r : Fin k → ℕ)
    (hr : ∀ x, r x ≤ k) {c : ℕ} (hsum : (∑ x : Fin k, r x) = c * k) (y : Fin k) :
    (∑ x : Fin k, if rsMat r x y = true then (1 : ℤ) else 0) = (c : ℤ) := by
  have htel : ∀ m, m ≤ k →
      (∑ x ∈ Finset.range m, wrapHit k (prefixSum r x) (if hx : x < k then r ⟨x, hx⟩ else 0) y.val) +
        (k - 1 - y.val) / k = (prefixSum r m + (k - 1 - y.val)) / k := by
    intro m
    induction m with
    | zero => intro _; simp [prefixSum]
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, prefixSum]
      have hlen : (if hx : m < k then r ⟨m, hx⟩ else 0) ≤ k := by simp [show m < k by omega, hr]
      have hstep := wrapHit_add_div (a := prefixSum r m) hk y.isLt hlen
      have hih := ih (by omega)
      omega
  have hk_tel := htel k (le_refl k)
  rw [prefixSum_eq_sum, hsum] at hk_tel
  have hdiv : (c * k + (k - 1 - y.val)) / k = c + (k - 1 - y.val) / k := by
    rw [Nat.mul_comm c k, Nat.mul_add_div hk]
  have hsum_nat : (∑ x : Fin k, if rsMat r x y = true then (1 : ℕ) else 0) = c := by
    have heq : (∑ x : Fin k, if rsMat r x y = true then (1 : ℕ) else 0) =
        ∑ x ∈ Finset.range k, wrapHit k (prefixSum r x) (if hx : x < k then r ⟨x, hx⟩ else 0) y.val := by
      rw [← Fin.sum_univ_eq_sum_range (fun x => wrapHit k (prefixSum r x) (if hx : x < k then r ⟨x, hx⟩ else 0) y.val) k]
      apply Finset.sum_congr rfl; intro x _; simp [rsMat, wrapHit, x.isLt]
    rw [heq]; omega
  have hcast := congrArg (Nat.cast (R := ℤ)) hsum_nat
  push_cast at hcast
  simpa only [apply_ite (Nat.cast (R := ℤ)), Nat.cast_one, Nat.cast_zero] using hcast

/-- Integer-valued wrapper around `rsMat`. -/
abbrev rsMatZ {k : ℕ} (rf : Fin k → ℤ) (x y : Fin k) : Bool :=
  rsMat (fun a => (rf a).toNat) x y

private lemma rsMatZ_row_sum {k : ℕ} (hk : 0 < k) (rf : Fin k → ℤ)
    (hb : ∀ x, 0 ≤ rf x ∧ rf x ≤ k) (x : Fin k) :
    (∑ y : Fin k, if rsMatZ rf x y = true then (1 : ℤ) else 0) = rf x := by
  rw [rsMat_row_sum hk _ x (by have := hb x; omega)]
  have := hb x; omega

private lemma rsMatZ_col_sum {k : ℕ} (hk : 0 < k) (rf : Fin k → ℤ)
    (hb : ∀ x, 0 ≤ rf x ∧ rf x ≤ k) {c : ℤ} (hsum : (∑ x : Fin k, rf x) = c * k) (y : Fin k) :
    (∑ x : Fin k, if rsMatZ rf x y = true then (1 : ℤ) else 0) = c := by
  have hnn : 0 ≤ ∑ x : Fin k, rf x := Finset.sum_nonneg (fun x _ => (hb x).1)
  have hcn : 0 ≤ c := by
    by_contra hlt
    have hc1 : c ≤ -1 := by omega
    have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    have hck : c * (k : ℤ) ≤ -(k : ℤ) := by nlinarith
    omega
  have hsN : (∑ x : Fin k, (rf x).toNat) = c.toNat * k := by
    have : ((∑ x : Fin k, (rf x).toNat : ℕ) : ℤ) = ((c.toNat * k : ℕ) : ℤ) := by
      push_cast
      have h1 : ∀ x : Fin k, ((rf x).toNat : ℤ) = rf x := fun x => by have := hb x; omega
      simp_rw [h1, hsum, show (c.toNat : ℤ) = c by omega]
    omega
  rw [rsMat_col_sum hk _ (fun x => by have := hb x; omega) hsN y, show (c.toNat : ℤ) = c by omega]

/-! ### Part 3: Zero-Overlap Bipartite-Cut Linear Reduction Lemma -/

def zeroOverlapGraph {L R : Type*} (HL : SimpleGraph L) (HR : SimpleGraph R)
    (M : L → R → Bool) : SimpleGraph (L ⊕ R) where
  Adj
    | .inl u, .inl u' => HL.Adj u u'
    | .inr v, .inr v' => HR.Adj v v'
    | .inl u, .inr v  => M u v = false
    | .inr v, .inl u  => M u v = false
  symm := ⟨by rintro (u | v) (u' | v') h; exact h.symm; exact h; exact h; exact h.symm⟩
  loopless := ⟨by rintro (u | v) h; exact HL.loopless.irrefl u h; exact HR.loopless.irrefl v h⟩

instance instDecZeroOverlapGraph {L R : Type*} (HL : SimpleGraph L) (HR : SimpleGraph R)
    [DecidableRel HL.Adj] [DecidableRel HR.Adj] (M : L → R → Bool) :
    DecidableRel (zeroOverlapGraph HL HR M).Adj
  | .inl u, .inl u' => inferInstanceAs (Decidable (HL.Adj u u'))
  | .inr v, .inr v' => inferInstanceAs (Decidable (HR.Adj v v'))
  | .inl u, .inr v  => inferInstanceAs (Decidable (M u v = false))
  | .inr v, .inl u  => inferInstanceAs (Decidable (M u v = false))

private def zeroOverlapGraph_swapIso {L R : Type*} (HL : SimpleGraph L) (HR : SimpleGraph R)
    (M : L → R → Bool) :
    zeroOverlapGraph HL HR M ≃g zeroOverlapGraph HR HL (fun v u => M u v) where
  toEquiv := Equiv.sumComm L R
  map_rel_iff' := by rintro (u | v) (u' | v') <;> rfl

private lemma zeroOverlapGraph_degree_inl {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    (HL : SimpleGraph L) (HR : SimpleGraph R) [DecidableRel HL.Adj] [DecidableRel HR.Adj]
    (M : L → R → Bool) (u : L) :
    ((zeroOverlapGraph HL HR M).degree (.inl u) : ℤ) =
      (HL.degree u : ℤ) + (Fintype.card R : ℤ) - (∑ v : R, if M u v = true then (1 : ℤ) else 0) := by
  have h1 : (zeroOverlapGraph HL HR M).degree (.inl u) =
      ∑ w : L ⊕ R, if (zeroOverlapGraph HL HR M).Adj (.inl u) w then 1 else 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  have h2 : HL.degree u = ∑ u' : L, if HL.Adj u u' then 1 else 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1; ext u'; simp [SimpleGraph.mem_neighborFinset]
  rw [h1, Fintype.sum_sum_type]
  have hL : (∑ u' : L, if (zeroOverlapGraph HL HR M).Adj (.inl u) (.inl u') then 1 else 0) = HL.degree u := by
    rw [h2]; rfl
  have hR : (∑ v : R, if (zeroOverlapGraph HL HR M).Adj (.inl u) (.inr v) then (1 : ℤ) else 0) +
      (∑ v : R, if M u v = true then (1 : ℤ) else 0) = (Fintype.card R : ℤ) := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ v : R, (if (zeroOverlapGraph HL HR M).Adj (.inl u) (.inr v) then (1 : ℤ) else 0) +
        (if M u v = true then 1 else 0) = 1 := fun v => by
      change (if M u v = false then (1 : ℤ) else 0) + (if M u v = true then 1 else 0) = 1
      cases M u v <;> simp
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hL]; push_cast; linarith

private lemma zeroOverlapGraph_degree_inr {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    (HL : SimpleGraph L) (HR : SimpleGraph R) [DecidableRel HL.Adj] [DecidableRel HR.Adj]
    (M : L → R → Bool) (v : R) :
    ((zeroOverlapGraph HL HR M).degree (.inr v) : ℤ) =
      (HR.degree v : ℤ) + (Fintype.card L : ℤ) - (∑ u : L, if M u v = true then (1 : ℤ) else 0) := by
  have := (zeroOverlapGraph_swapIso HL HR M).degree_eq (.inr v)
  rw [← this]
  exact zeroOverlapGraph_degree_inl HR HL (fun b a => M a b) v

/-- **Exact Linear Triangle-Degree Formula (Left Side).** -/
private lemma zeroOverlapGraph_triangleDegree_inl {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    (HL : SimpleGraph L) (HR : SimpleGraph R) [DecidableRel HL.Adj] [DecidableRel HR.Adj]
    (M : L → R → Bool) (sideL : L → Bool) (sideR : R → Bool)
    (hbipL : ∀ u u', HL.Adj u u' → sideL u ≠ sideL u')
    (hbipR : ∀ v v', HR.Adj v v' → sideR v ≠ sideR v')
    (hzo : ∀ u v, M u v = true → sideL u = sideR v)
    (u : L) :
    (triangleDegree (zeroOverlapGraph HL HR M) (.inl u) : ℤ) =
      (HR.edgeFinset.card : ℤ) +
      (HL.degree u : ℤ) * ((Fintype.card R : ℤ) - ∑ v : R, if M u v = true then (1 : ℤ) else 0) -
      (∑ u' : L, if HL.Adj u u' then ∑ v : R, if M u' v = true then (1 : ℤ) else 0 else 0) -
      (∑ v : R, if M u v = true then (HR.degree v : ℤ) else 0) := by
  set G := zeroOverlapGraph HL HR M
  have h2t := congrArg (Nat.cast (R := ℤ)) (two_mul_triangleDegree_eq_sum_triple G (.inl u))
  push_cast at h2t
  rw [Fintype.sum_sum_type] at h2t
  simp_rw [Fintype.sum_sum_type] at h2t
  simp only [Finset.sum_add_distrib] at h2t
  have hLL : (∑ u1 : L, ∑ u2 : L, if G.Adj (.inl u) (.inl u1) ∧ G.Adj (.inl u) (.inl u2) ∧
      G.Adj (.inl u1) (.inl u2) then (1 : ℤ) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro u1 _; apply Finset.sum_eq_zero; intro u2 _
    split_ifs with h
    · exfalso
      have c1 := hbipL u u1 h.1; have c2 := hbipL u u2 h.2.1; have c3 := hbipL u1 u2 h.2.2
      cases h0 : sideL u <;> cases h1 : sideL u1 <;> cases h2 : sideL u2 <;> simp_all
    · rfl
  have hRL : (∑ v : R, ∑ u1 : L, if G.Adj (.inl u) (.inr v) ∧ G.Adj (.inl u) (.inl u1) ∧
      G.Adj (.inr v) (.inl u1) then (1 : ℤ) else 0) =
      (∑ u1 : L, ∑ v : R, if G.Adj (.inl u) (.inl u1) ∧ G.Adj (.inl u) (.inr v) ∧
      G.Adj (.inl u1) (.inr v) then (1 : ℤ) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u1 _; apply Finset.sum_congr rfl; intro v _
    refine if_congr ?_ rfl rfl
    simp only [G, zeroOverlapGraph]; tauto
  have hLR : (∑ u1 : L, ∑ v : R, if G.Adj (.inl u) (.inl u1) ∧ G.Adj (.inl u) (.inr v) ∧
      G.Adj (.inl u1) (.inr v) then (1 : ℤ) else 0) =
      (HL.degree u : ℤ) * ((Fintype.card R : ℤ) - ∑ v : R, if M u v = true then (1 : ℤ) else 0) -
      (∑ u1 : L, if HL.Adj u u1 then ∑ v : R, if M u1 v = true then (1 : ℤ) else 0 else 0) := by
    have hinner : ∀ u1 : L,
        (∑ v : R, if G.Adj (.inl u) (.inl u1) ∧ G.Adj (.inl u) (.inr v) ∧
          G.Adj (.inl u1) (.inr v) then (1 : ℤ) else 0) =
        if HL.Adj u u1 then
          (Fintype.card R : ℤ) - (∑ v : R, if M u v = true then (1 : ℤ) else 0) -
            (∑ v : R, if M u1 v = true then (1 : ℤ) else 0)
        else 0 := by
      intro u1
      by_cases hadj : HL.Adj u u1
      · simp only [hadj, ↓reduceIte]
        have hpt : ∀ v : R, (if G.Adj (.inl u) (.inl u1) ∧ G.Adj (.inl u) (.inr v) ∧
            G.Adj (.inl u1) (.inr v) then (1 : ℤ) else 0) =
            1 - (if M u v = true then 1 else 0) - (if M u1 v = true then 1 else 0) := by
          intro v
          change (if HL.Adj u u1 ∧ M u v = false ∧ M u1 v = false then (1 : ℤ) else 0) = _
          cases hm1 : M u v <;> cases hm2 : M u1 v <;> simp [hadj]
          exact absurd ((hzo u v hm1).trans (hzo u1 v hm2).symm) (hbipL u u1 hadj)
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      · simp only [hadj, ↓reduceIte]; apply Finset.sum_eq_zero; intro v _; exact ite_eq_right_iff.mpr (fun h => absurd h.1 hadj)
    simp_rw [hinner]
    have hsplit : ∀ u1 : L,
        (if HL.Adj u u1 then ((Fintype.card R : ℤ) - ∑ v : R, if M u v = true then 1 else 0) -
            (∑ v : R, if M u1 v = true then 1 else 0) else 0) =
        (if HL.Adj u u1 then ((Fintype.card R : ℤ) - ∑ v : R, if M u v = true then 1 else 0) else 0) -
        (if HL.Adj u u1 then ∑ v : R, if M u1 v = true then 1 else 0 else 0) := fun u1 => by
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hd : (Finset.univ.filter (fun u1 => HL.Adj u u1)).card = HL.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext x; simp [SimpleGraph.mem_neighborFinset]
    exact congrArg (Nat.cast (R := ℤ)) hd
  have hRR : (∑ v1 : R, ∑ v2 : R, if G.Adj (.inl u) (.inr v1) ∧ G.Adj (.inl u) (.inr v2) ∧
      G.Adj (.inr v1) (.inr v2) then (1 : ℤ) else 0) =
      2 * (HR.edgeFinset.card : ℤ) - 2 * (∑ v : R, if M u v = true then (HR.degree v : ℤ) else 0) := by
    have hpt : ∀ v1 v2 : R,
        (if G.Adj (.inl u) (.inr v1) ∧ G.Adj (.inl u) (.inr v2) ∧ G.Adj (.inr v1) (.inr v2)
          then (1 : ℤ) else 0) =
        (if HR.Adj v1 v2 then (1 : ℤ) else 0) -
        (if M u v1 = true ∧ HR.Adj v1 v2 then (1 : ℤ) else 0) -
        (if M u v2 = true ∧ HR.Adj v1 v2 then (1 : ℤ) else 0) := by
      intro v1 v2
      change (if M u v1 = false ∧ M u v2 = false ∧ HR.Adj v1 v2 then (1 : ℤ) else 0) = _
      by_cases hadj : HR.Adj v1 v2
      · cases h1 : M u v1 <;> cases h2 : M u v2 <;> simp [hadj]
        exact absurd ((hzo u v1 h1).symm.trans (hzo u v2 h2)) (hbipR v1 v2 hadj)
      · simp [hadj]
    simp_rw [hpt, Finset.sum_sub_distrib]
    have hdegR : ∀ v1 : R, (∑ v2 : R, if HR.Adj v1 v2 then (1 : ℤ) else 0) = (HR.degree v1 : ℤ) := by
      intro v1
      have : (∑ v2 : R, if HR.Adj v1 v2 then (1 : ℕ) else 0) = HR.degree v1 := by
        rw [← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext x; simp [SimpleGraph.mem_neighborFinset]
      have hc := congrArg (Nat.cast (R := ℤ)) this
      push_cast at hc
      simpa only [apply_ite (Nat.cast (R := ℤ)), Nat.cast_one, Nat.cast_zero] using hc
    have htot : (∑ v1 : R, ∑ v2 : R, if HR.Adj v1 v2 then (1 : ℤ) else 0) =
        2 * (HR.edgeFinset.card : ℤ) := by
      simp_rw [hdegR]
      have := congrArg (Nat.cast (R := ℤ)) HR.sum_degrees_eq_twice_card_edges
      push_cast at this; exact this
    have hs1 : (∑ v1 : R, ∑ v2 : R, if M u v1 = true ∧ HR.Adj v1 v2 then (1 : ℤ) else 0) =
        ∑ v : R, if M u v = true then (HR.degree v : ℤ) else 0 := by
      apply Finset.sum_congr rfl; intro v1 _
      cases hm : M u v1 <;> simp [hdegR v1]
    have hs2 : (∑ v1 : R, ∑ v2 : R, if M u v2 = true ∧ HR.Adj v1 v2 then (1 : ℤ) else 0) =
        ∑ v : R, if M u v = true then (HR.degree v : ℤ) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v2 _
      cases hm : M u v2
      · simp
      · simp only [true_and, ↓reduceIte]
        have : ∀ v1 : R, HR.Adj v1 v2 ↔ HR.Adj v2 v1 := fun v1 => HR.adj_comm v1 v2
        simp_rw [this, hdegR v2]
    rw [htot, hs1, hs2]; ring
  linarith

private lemma zeroOverlapGraph_triangleDegree_inr {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    (HL : SimpleGraph L) (HR : SimpleGraph R) [DecidableRel HL.Adj] [DecidableRel HR.Adj]
    (M : L → R → Bool) (sideL : L → Bool) (sideR : R → Bool)
    (hbipL : ∀ u u', HL.Adj u u' → sideL u ≠ sideL u')
    (hbipR : ∀ v v', HR.Adj v v' → sideR v ≠ sideR v')
    (hzo : ∀ u v, M u v = true → sideL u = sideR v)
    (v : R) :
    (triangleDegree (zeroOverlapGraph HL HR M) (.inr v) : ℤ) =
      (HL.edgeFinset.card : ℤ) +
      (HR.degree v : ℤ) * ((Fintype.card L : ℤ) - ∑ u : L, if M u v = true then (1 : ℤ) else 0) -
      (∑ v' : R, if HR.Adj v v' then ∑ u : L, if M u v' = true then (1 : ℤ) else 0 else 0) -
      (∑ u : L, if M u v = true then (HL.degree u : ℤ) else 0) := by
  rw [triangleDegree_congr (zeroOverlapGraph_swapIso HL HR M) (.inr v)]
  exact zeroOverlapGraph_triangleDegree_inl HR HL (fun b a => M a b) sideR sideL
    hbipR hbipL (fun b a h => (hzo a b h).symm) v

private lemma zeroOverlapGraph_connected {L R : Type*}
    (HL : SimpleGraph L) (HR : SimpleGraph R)
    (M : L → R → Bool) (sideL : L → Bool) (sideR : R → Bool)
    (hzo : ∀ u v, M u v = true → sideL u = sideR v)
    (u1 u2 : L) (v1 v2 : R)
    (hu1 : sideL u1 = false) (hu2 : sideL u2 = true)
    (hv1 : sideR v1 = false) (hv2 : sideR v2 = true)
    (hedge : M u1 v1 = false) :
    (zeroOverlapGraph HL HR M).Connected := by
  set G := zeroOverlapGraph HL HR M
  have hcross : ∀ u v, sideL u ≠ sideR v → G.Adj (.inl u) (.inr v) := by
    intro u v hne; change M u v = false
    cases hm : M u v; rfl; exact absurd (hzo u v hm) hne
  have h12 : G.Adj (.inl u1) (.inr v2) := hcross u1 v2 (by simp [hu1, hv2])
  have h11 : G.Adj (.inl u1) (.inr v1) := hedge
  have h21 : G.Adj (.inl u2) (.inr v1) := hcross u2 v1 (by simp [hu2, hv1])
  have hreach : ∀ w : L ⊕ R, G.Reachable w (.inr v2) := by
    rintro (u | v)
    · cases hs : sideL u
      · exact (hcross u v2 (by simp [hs, hv2])).reachable
      · exact (hcross u v1 (by simp [hs, hv1])).reachable.trans
          (h11.symm.reachable.trans h12.reachable)
    · cases hs : sideR v
      · exact (hcross u2 v (by simp [hu2, hs])).symm.reachable.trans
          (h21.reachable.trans (h11.symm.reachable.trans h12.reachable))
      · exact (hcross u1 v (by simp [hu1, hs])).symm.reachable.trans h12.reachable
  have : Nonempty (L ⊕ R) := ⟨.inr v2⟩
  exact ⟨fun a b => (hreach a).trans (hreach b).symm⟩

/-! ### Part 4: Parity-Uniform Centered `(a, b)` Coordinates & Cell Bound Lemma -/

/-- Centered integer offset on `{0, …, M-1}`: symmetric about `0` for BOTH odd and even `M`
(skipping `0` when `M` is even). -/
private def phiM (M q : ℕ) : ℤ :=
  if M % 2 = 1 then (q : ℤ) - (M / 2 : ℕ)
  else if q < M / 2 then (q : ℤ) - (M / 2 : ℕ)
  else (q : ℤ) - (M / 2 : ℕ) + 1

private def aVal (M W x : ℕ) : ℤ := phiM M (x / W)
private def bVal (W h x : ℕ) : ℤ := ((x % W : ℕ) : ℤ) - (h : ℤ)
private def psiVal (M W h x : ℕ) : ℤ := (W : ℤ) * aVal M W x + bVal W h x

private lemma phiM_rev {M q : ℕ} (hq : q < M) :
    phiM M (M - 1 - q) = -phiM M q := by
  unfold phiM; split_ifs <;> omega

private lemma phiM_bounds {M q : ℕ} (hq : q < M) :
    -(M : ℤ) ≤ 2 * phiM M q ∧ 2 * phiM M q ≤ (M : ℤ) := by
  unfold phiM; split_ifs <;> omega

private lemma phiM_inj {M q1 q2 : ℕ} (heq : phiM M q1 = phiM M q2) :
    q1 = q2 := by
  unfold phiM at heq; split_ifs at heq <;> omega

private lemma ab_bounds {M W h k x : ℕ} (hW : W = 2 * h + 1) (hk : k = W * M) (hx : x < k) :
    -(M : ℤ) ≤ 2 * aVal M W x ∧ 2 * aVal M W x ≤ (M : ℤ) ∧
    -(h : ℤ) ≤ bVal W h x ∧ bVal W h x ≤ (h : ℤ) := by
  have hW0 : 0 < W := by omega
  have hdm := Nat.div_add_mod x W
  have hq : x / W < M := Nat.lt_of_mul_lt_mul_left (by omega : W * (x / W) < W * M)
  have hr : x % W ≤ 2 * h := by have := Nat.mod_lt x hW0; omega
  have ⟨h1, h2⟩ := phiM_bounds hq
  unfold aVal bVal
  exact ⟨h1, h2, by omega, by omega⟩

private lemma psiVal_bounds {M W h k x : ℕ} (hW : W = 2 * h + 1) (hk : k = W * M) (hx : x < k) :
    -((k : ℤ) + 2 * (h : ℤ)) ≤ 2 * psiVal M W h x ∧ 2 * psiVal M W h x ≤ (k : ℤ) + 2 * (h : ℤ) := by
  have ⟨ha1, ha2, hb1, hb2⟩ := ab_bounds hW hk hx
  have hW0 : (0 : ℤ) ≤ W := Int.natCast_nonneg W
  have hkZ : (k : ℤ) = (W : ℤ) * (M : ℤ) := by exact_mod_cast hk
  have hWa1 : -(k : ℤ) ≤ (W : ℤ) * (2 * aVal M W x) := by
    have := mul_le_mul_of_nonneg_left ha1 hW0; linarith
  have hWa2 : (W : ℤ) * (2 * aVal M W x) ≤ (k : ℤ) := by
    have := mul_le_mul_of_nonneg_left ha2 hW0; linarith
  unfold psiVal
  constructor <;> linarith

private lemma psiVal_inj {M W h k x1 x2 : ℕ} (hW : W = 2 * h + 1) (hk : k = W * M)
    (hx1 : x1 < k) (hx2 : x2 < k) (heq : psiVal M W h x1 = psiVal M W h x2) : x1 = x2 := by
  have ⟨_, _, hb1_lo, hb1_hi⟩ := ab_bounds hW hk hx1
  have ⟨_, _, hb2_lo, hb2_hi⟩ := ab_bounds hW hk hx2
  have hdm1 := Nat.div_add_mod x1 W
  have hdm2 := Nat.div_add_mod x2 W
  unfold psiVal at heq
  have ha_eq : aVal M W x1 = aVal M W x2 := by
    set d := aVal M W x1 - aVal M W x2
    have hd : (W : ℤ) * d = bVal W h x2 - bVal W h x1 := by linarith
    have hWZ : (W : ℤ) = 2 * (h : ℤ) + 1 := by exact_mod_cast hW
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : d ≤ -1 := by omega
      have : (W : ℤ) * d ≤ -(W : ℤ) := by nlinarith
      linarith
    · have : 1 ≤ d := by omega
      have : (W : ℤ) ≤ (W : ℤ) * d := by nlinarith
      linarith
  rw [ha_eq] at heq
  have hb_eq : bVal W h x1 = bVal W h x2 := by linarith
  have hq_eq : x1 / W = x2 / W := phiM_inj ha_eq
  have hr_eq : x1 % W = x2 % W := by unfold bVal at hb_eq; omega
  rw [← hdm1, ← hdm2, hq_eq, hr_eq]

private lemma ab_rev {M W h k x : ℕ} (hW : W = 2 * h + 1) (hk : k = W * M) (hx : x < k) :
    aVal M W (k - 1 - x) = -aVal M W x ∧ bVal W h (k - 1 - x) = -bVal W h x := by
  have hW0 : 0 < W := by omega
  set q := x / W; set r := x % W
  have hdm : W * q + r = x := Nat.div_add_mod x W
  have hr : r ≤ 2 * h := by have := Nat.mod_lt x hW0; omega
  have hq : q < M := Nat.lt_of_mul_lt_mul_left (by omega : W * q < W * M)
  have hrev : k - 1 - x = W * (M - 1 - q) + (2 * h - r) := by
    have h1 : W * (M - 1 - q) + W * q + W = W * M := by
      have : (M - 1 - q) + q + 1 = M := by omega
      calc W * (M - 1 - q) + W * q + W = W * ((M - 1 - q) + q + 1) := by ring
        _ = W * M := by rw [this]
    omega
  have hd : (k - 1 - x) / W = M - 1 - q := by
    rw [hrev, Nat.mul_add_div hW0, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hm : (k - 1 - x) % W = 2 * h - r := by
    rw [hrev, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  unfold aVal bVal; rw [hd, hm]
  exact ⟨phiM_rev hq, by omega⟩

private lemma sum_odd_involution {k : ℕ} (f : Fin k → ℤ)
    (hodd : ∀ x : Fin k, f (Fin.rev x) = -f x) : (∑ x : Fin k, f x) = 0 := by
  have h1 : (∑ x : Fin k, f (Fin.rev x)) = ∑ x : Fin k, f x := Equiv.sum_comp Fin.revPerm f
  have h2 : (∑ x : Fin k, f (Fin.rev x)) = -(∑ x : Fin k, f x) := by
    simp_rw [hodd, Finset.sum_neg_distrib]
  linarith

private lemma sum_aVal_zero {M W h k : ℕ} (hW : W = 2 * h + 1) (hk : k = W * M) :
    (∑ x : Fin k, aVal M W x.val) = 0 :=
  sum_odd_involution _ (fun x => by
    rw [Fin.val_rev, show k - (x.val + 1) = k - 1 - x.val by omega]
    exact (ab_rev hW hk x.isLt).1)

private lemma sum_bVal_zero {M W h k : ℕ} (hW : W = 2 * h + 1) (hk : k = W * M) :
    (∑ x : Fin k, bVal W h x.val) = 0 :=
  sum_odd_involution _ (fun x => by
    rw [Fin.val_rev, show k - (x.val + 1) = k - 1 - x.val by omega]
    exact (ab_rev hW hk x.isLt).2)

private lemma sum_psiVal_zero {M W h k : ℕ} (hW : W = 2 * h + 1) (hk : k = W * M) :
    (∑ x : Fin k, psiVal M W h x.val) = 0 := by
  unfold psiVal
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_aVal_zero hW hk, sum_bVal_zero hW hk, mul_zero, add_zero]

private lemma mul_abs_bounds {x M v : ℤ} (h1 : -M ≤ x) (h2 : x ≤ M) :
    -(M * |v|) ≤ x * v ∧ x * v ≤ M * |v| := by
  rcases le_or_gt 0 v with hv | hv
  · rw [abs_of_nonneg hv]
    have a := mul_le_mul_of_nonneg_right h1 hv
    have b := mul_le_mul_of_nonneg_right h2 hv
    exact ⟨by linarith, by linarith⟩
  · rw [abs_of_neg hv]
    have hv' : 0 ≤ -v := by linarith
    have a := mul_le_mul_of_nonneg_right h1 hv'
    have b := mul_le_mul_of_nonneg_right h2 hv'
    exact ⟨by linarith, by linarith⟩

/-- Parity-uniform cell validity bound for ALL `s ≥ 0` (`t = s + 1`, `M = D * t`). -/
private lemma cell_val_bounds {D W h s : ℤ} {N dl v e a b : ℤ}
    (hs : 0 ≤ s)
    (hslLo : 1 ≤ 2 * N * W - D * |v|)
    (hslHi : 1 ≤ 2 * (D - N) * W - D * |v|)
    (hlo0 : 0 ≤ 2 * (N * W + dl) - D * |v| - 2 * h * |e|)
    (hhi0 : 2 * (N * W + dl) + D * |v| + 2 * h * |e| ≤ 2 * D * W)
    (ha1 : -(D * (s + 1)) ≤ 2 * a) (ha2 : 2 * a ≤ D * (s + 1))
    (hb1 : -h ≤ b) (hb2 : b ≤ h) :
    0 ≤ N * W * (s + 1) + dl + a * v + b * e ∧
    N * W * (s + 1) + dl + a * v + b * e ≤ D * W * (s + 1) := by
  have ⟨av1, av2⟩ := mul_abs_bounds ha1 ha2 (v := v)
  have ⟨be1, be2⟩ := mul_abs_bounds hb1 hb2 (v := e)
  have hg1 : 0 ≤ s * (2 * N * W - D * |v|) := mul_nonneg hs (by linarith)
  have hg2 : 0 ≤ s * (2 * (D - N) * W - D * |v|) := mul_nonneg hs (by linarith)
  have hid1 : 2 * (N * W * (s + 1) + dl) - D * (s + 1) * |v| - 2 * h * |e| =
      (2 * (N * W + dl) - D * |v| - 2 * h * |e|) + s * (2 * N * W - D * |v|) := by ring
  have hid2 : 2 * D * W * (s + 1) - (2 * (N * W * (s + 1) + dl) + D * (s + 1) * |v| + 2 * h * |e|) =
      (2 * D * W - (2 * (N * W + dl) + D * |v| + 2 * h * |e|)) + s * (2 * (D - N) * W - D * |v|) := by ring
  constructor <;> linarith

/-! ### Part 5: Explicit Verified Balanced Certificate (`m = 25, r₀ = 19, D = 205, W = 71`) -/

private def cdX1 (i : ℕ) : ℕ :=
  (if i < 5 then (if i < 2 then (if i < 1 then 0 else 0) else (if i < 3 then 0 else (if i < 4 then 0 else 1))) else (if i < 7 then (if i < 6 then 2 else 3) else (if i < 8 then 3 else (if i < 9 then 4 else 4))))
private def cdY1 (i : ℕ) : ℕ :=
  (if i < 5 then (if i < 2 then (if i < 1 then 0 else 0) else (if i < 3 then 1 else (if i < 4 then 1 else 2))) else (if i < 7 then (if i < 6 then 2 else 2) else (if i < 8 then 3 else (if i < 9 then 3 else 3))))
private def cdX2 (i : ℕ) : ℕ :=
  (if i < 7 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 0 else 0)) else (if i < 5 then (if i < 4 then 0 else 1) else (if i < 6 then 1 else 1))) else (if i < 11 then (if i < 9 then (if i < 8 then 1 else 1) else (if i < 10 then 1 else 1)) else (if i < 13 then (if i < 12 then 1 else 2) else (if i < 14 then 3 else 4))))
private def cdY2 (i : ℕ) : ℕ :=
  (if i < 7 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 0 else 0)) else (if i < 5 then (if i < 4 then 0 else 0) else (if i < 6 then 0 else 1))) else (if i < 11 then (if i < 9 then (if i < 8 then 1 else 2) else (if i < 10 then 2 else 2)) else (if i < 13 then (if i < 12 then 2 else 2) else (if i < 14 then 2 else 3))))
private def csigX1 (i : ℕ) : ℕ :=
  (if i < 5 then (if i < 2 then (if i < 1 then 0 else 0) else (if i < 3 then 0 else (if i < 4 then 0 else 4))) else (if i < 7 then (if i < 6 then 5 else 6) else (if i < 8 then 3 else (if i < 9 then 10 else 9))))
private def csigY1 (i : ℕ) : ℕ :=
  (if i < 5 then (if i < 2 then (if i < 1 then 0 else 0) else (if i < 3 then 2 else (if i < 4 then 3 else 3))) else (if i < 7 then (if i < 6 then 4 else 4) else (if i < 8 then 7 else (if i < 9 then 6 else 6))))
private def csigX2 (i : ℕ) : ℕ :=
  (if i < 7 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 0 else 0)) else (if i < 5 then (if i < 4 then 0 else 4) else (if i < 6 then 4 else 4))) else (if i < 11 then (if i < 9 then (if i < 8 then 3 else 3) else (if i < 10 then 3 else 3)) else (if i < 13 then (if i < 12 then 3 else 6) else (if i < 14 then 10 else 12))))
private def csigY2 (i : ℕ) : ℕ :=
  (if i < 7 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 0 else 0)) else (if i < 5 then (if i < 4 then 0 else 0) else (if i < 6 then 0 else 3))) else (if i < 11 then (if i < 9 then (if i < 8 then 2 else 5) else (if i < 10 then 5 else 5)) else (if i < 13 then (if i < 12 then 5 else 5) else (if i < 14 then 4 else 7))))

private def ceHL (i j : ℕ) : Bool :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then false else false))))
      else
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then false else false))))
    else
      if i < 3 then
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then false else false))))
      else
        if i < 4 then
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then false else false))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then false else true))))
  else
    if i < 7 then
      if i < 6 then
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else true) else (if j < 14 then true else false))))
      else
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then true else true) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then false else true))))
    else
      if i < 8 then
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then true else true)) else (if j < 13 then (if j < 12 then true else false) else (if j < 14 then false else false))))
      else
        if i < 9 then
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else true) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else true) else (if j < 14 then true else true))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then true else true))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then true else true))))
private def ceHR (i j : ℕ) : Bool :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then false else false))))
      else
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then false else false))))
    else
      if i < 3 then
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then true else false))))
      else
        if i < 4 then
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then false else true))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then true else true) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then false else false))))
  else
    if i < 7 then
      if i < 6 then
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then true else true)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then false else false))))
      else
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then true else true) else (if j < 14 then false else false))))
    else
      if i < 8 then
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else true) else (if j < 10 then true else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then false else true))))
      else
        if i < 9 then
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else true)) else (if j < 13 then (if j < 12 then true else true) else (if j < 14 then false else false))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else true))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then true else true))))
private def cisRow1 (i j : ℕ) : Bool :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        (if j < 5 then (if j < 2 then (if j < 1 then true else false) else (if j < 3 then true else (if j < 4 then false else true))) else (if j < 7 then (if j < 6 then false else true) else (if j < 8 then false else (if j < 9 then true else false))))
      else
        (if j < 5 then (if j < 2 then (if j < 1 then false else true) else (if j < 3 then false else (if j < 4 then true else false))) else (if j < 7 then (if j < 6 then true else false) else (if j < 8 then true else (if j < 9 then false else true))))
    else
      if i < 3 then
        (if j < 5 then (if j < 2 then (if j < 1 then true else false) else (if j < 3 then true else (if j < 4 then false else true))) else (if j < 7 then (if j < 6 then false else true) else (if j < 8 then false else (if j < 9 then true else false))))
      else
        if i < 4 then
          (if j < 5 then (if j < 2 then (if j < 1 then false else true) else (if j < 3 then false else (if j < 4 then true else false))) else (if j < 7 then (if j < 6 then true else false) else (if j < 8 then true else (if j < 9 then false else true))))
        else
          (if j < 5 then (if j < 2 then (if j < 1 then true else false) else (if j < 3 then true else (if j < 4 then false else true))) else (if j < 7 then (if j < 6 then false else true) else (if j < 8 then false else (if j < 9 then true else false))))
  else
    if i < 7 then
      if i < 6 then
        (if j < 5 then (if j < 2 then (if j < 1 then false else true) else (if j < 3 then false else (if j < 4 then true else false))) else (if j < 7 then (if j < 6 then true else false) else (if j < 8 then true else (if j < 9 then false else true))))
      else
        (if j < 5 then (if j < 2 then (if j < 1 then true else false) else (if j < 3 then true else (if j < 4 then false else true))) else (if j < 7 then (if j < 6 then false else true) else (if j < 8 then false else (if j < 9 then true else false))))
    else
      if i < 8 then
        (if j < 5 then (if j < 2 then (if j < 1 then false else true) else (if j < 3 then false else (if j < 4 then true else false))) else (if j < 7 then (if j < 6 then true else false) else (if j < 8 then true else (if j < 9 then false else true))))
      else
        if i < 9 then
          (if j < 5 then (if j < 2 then (if j < 1 then true else false) else (if j < 3 then true else (if j < 4 then false else true))) else (if j < 7 then (if j < 6 then false else true) else (if j < 8 then false else (if j < 9 then true else false))))
        else
          (if j < 5 then (if j < 2 then (if j < 1 then false else true) else (if j < 3 then false else (if j < 4 then true else false))) else (if j < 7 then (if j < 6 then true else false) else (if j < 8 then true else (if j < 9 then false else true))))
private def cisRow2 (i j : ℕ) : Bool :=
  if i < 7 then
    if i < 3 then
      if i < 1 then
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else true) else (if j < 6 then true else true))) else (if j < 11 then (if j < 9 then (if j < 8 then true else true) else (if j < 10 then true else true)) else (if j < 13 then (if j < 12 then true else true) else (if j < 14 then true else true))))
      else
        if i < 2 then
          (if j < 7 then (if j < 3 then (if j < 1 then true else (if j < 2 then true else true)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else true) else (if j < 14 then false else true))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then true else (if j < 2 then false else true)) else (if j < 5 then (if j < 4 then true else true) else (if j < 6 then true else true))) else (if j < 11 then (if j < 9 then (if j < 8 then true else true) else (if j < 10 then true else false)) else (if j < 13 then (if j < 12 then true else false) else (if j < 14 then false else false))))
    else
      if i < 5 then
        if i < 4 then
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then true else true) else (if j < 6 then true else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then true else false)) else (if j < 13 then (if j < 12 then true else false) else (if j < 14 then true else true))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then true else false) else (if j < 6 then true else true))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then true else false) else (if j < 14 then true else true))))
      else
        if i < 6 then
          (if j < 7 then (if j < 3 then (if j < 1 then true else (if j < 2 then true else false)) else (if j < 5 then (if j < 4 then true else false) else (if j < 6 then true else true))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then true else false))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then true else false) else (if j < 6 then true else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else true) else (if j < 10 then true else true)) else (if j < 13 then (if j < 12 then false else true) else (if j < 14 then true else true))))
  else
    if i < 11 then
      if i < 9 then
        if i < 8 then
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else true)) else (if j < 5 then (if j < 4 then true else false) else (if j < 6 then false else true))) else (if j < 11 then (if j < 9 then (if j < 8 then true else true) else (if j < 10 then true else true)) else (if j < 13 then (if j < 12 then true else true) else (if j < 14 then true else false))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then true else false) else (if j < 6 then true else true))) else (if j < 11 then (if j < 9 then (if j < 8 then true else true) else (if j < 10 then true else true)) else (if j < 13 then (if j < 12 then false else true) else (if j < 14 then false else false))))
      else
        if i < 10 then
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else true)) else (if j < 5 then (if j < 4 then true else false) else (if j < 6 then false else true))) else (if j < 11 then (if j < 9 then (if j < 8 then true else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then true else true) else (if j < 14 then false else true))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then true else true)) else (if j < 5 then (if j < 4 then false else true) else (if j < 6 then true else true))) else (if j < 11 then (if j < 9 then (if j < 8 then true else true) else (if j < 10 then true else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then true else true))))
    else
      if i < 13 then
        if i < 12 then
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then true else false)) else (if j < 5 then (if j < 4 then true else false) else (if j < 6 then false else true))) else (if j < 11 then (if j < 9 then (if j < 8 then false else true) else (if j < 10 then true else false)) else (if j < 13 then (if j < 12 then false else true) else (if j < 14 then false else true))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then true else true) else (if j < 6 then true else true))) else (if j < 11 then (if j < 9 then (if j < 8 then true else false) else (if j < 10 then true else false)) else (if j < 13 then (if j < 12 then true else false) else (if j < 14 then false else false))))
      else
        if i < 14 then
          (if j < 7 then (if j < 3 then (if j < 1 then true else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then true else false))) else (if j < 11 then (if j < 9 then (if j < 8 then true else false) else (if j < 10 then false else true)) else (if j < 13 then (if j < 12 then true else true) else (if j < 14 then true else false))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then true else (if j < 2 then true else true)) else (if j < 5 then (if j < 4 then true else true) else (if j < 6 then false else true))) else (if j < 11 then (if j < 9 then (if j < 8 then true else false) else (if j < 10 then true else false)) else (if j < 13 then (if j < 12 then false else true) else (if j < 14 then false else false))))

private def cN1 (i j : ℕ) : ℤ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        (if j < 5 then (if j < 2 then (if j < 1 then 2 else 1) else (if j < 3 then 64 else (if j < 4 then 21 else 161))) else (if j < 7 then (if j < 6 then 203 else 203) else (if j < 8 then 204 else (if j < 9 then 168 else 203))))
      else
        (if j < 5 then (if j < 2 then (if j < 1 then 1 else 32) else (if j < 3 then 1 else (if j < 4 then 203 else 42))) else (if j < 7 then (if j < 6 then 200 else 203) else (if j < 8 then 142 else (if j < 9 then 203 else 203))))
    else
      if i < 3 then
        (if j < 5 then (if j < 2 then (if j < 1 then 2 else 76) else (if j < 3 then 110 else (if j < 4 then 203 else 97))) else (if j < 7 then (if j < 6 then 203 else 204) else (if j < 8 then 34 else (if j < 9 then 98 else 203))))
      else
        if i < 4 then
          (if j < 5 then (if j < 2 then (if j < 1 then 56 else 91) else (if j < 3 then 162 else (if j < 4 then 203 else 198))) else (if j < 7 then (if j < 6 then 204 else 203) else (if j < 8 then 1 else (if j < 9 then 18 else 94))))
        else
          (if j < 5 then (if j < 2 then (if j < 1 then 200 else 117) else (if j < 3 then 153 else (if j < 4 then 189 else 3))) else (if j < 7 then (if j < 6 then 173 else 204) else (if j < 8 then 9 else (if j < 9 then 81 else 101))))
  else
    if i < 7 then
      if i < 6 then
        (if j < 5 then (if j < 2 then (if j < 1 then 157 else 112) else (if j < 3 then 24 else (if j < 4 then 120 else 2))) else (if j < 7 then (if j < 6 then 69 else 137) else (if j < 8 then 203 else (if j < 9 then 203 else 203))))
      else
        (if j < 5 then (if j < 2 then (if j < 1 then 203 else 192) else (if j < 3 then 173 else (if j < 4 then 29 else 153))) else (if j < 7 then (if j < 6 then 1 else 5) else (if j < 8 then 169 else (if j < 9 then 136 else 169))))
    else
      if i < 8 then
        (if j < 5 then (if j < 2 then (if j < 1 then 203 else 203) else (if j < 3 then 185 else (if j < 4 then 190 else 168))) else (if j < 7 then (if j < 6 then 79 else 40) else (if j < 8 then 121 else (if j < 9 then 39 else 2))))
      else
        if i < 9 then
          (if j < 5 then (if j < 2 then (if j < 1 then 203 else 203) else (if j < 3 then 155 else (if j < 4 then 15 else 202))) else (if j < 7 then (if j < 6 then 51 else 1) else (if j < 8 then 204 else (if j < 9 then 153 else 43))))
        else
          (if j < 5 then (if j < 2 then (if j < 1 then 203 else 203) else (if j < 3 then 203 else (if j < 4 then 57 else 204))) else (if j < 7 then (if j < 6 then 47 else 30) else (if j < 8 then 143 else (if j < 9 then 131 else 9))))
private def cV1 (i j : ℕ) : ℤ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        (if j < 5 then (if j < 2 then (if j < 1 then (-1 : ℤ) else 0) else (if j < 3 then (-44 : ℤ) else (if j < 4 then 0 else 19))) else (if j < 7 then (if j < 6 then 0 else 1) else (if j < 8 then 0 else (if j < 9 then 25 else 0))))
      else
        (if j < 5 then (if j < 2 then (if j < 1 then 0 else (-22 : ℤ)) else (if j < 3 then 0 else (if j < 4 then (-1 : ℤ) else 0))) else (if j < 7 then (if j < 6 then (-3 : ℤ) else 0) else (if j < 8 then 25 else (if j < 9 then 0 else 1))))
    else
      if i < 3 then
        (if j < 5 then (if j < 2 then (if j < 1 then (-1 : ℤ) else 0) else (if j < 3 then (-34 : ℤ) else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then 0 else 0) else (if j < 8 then 0 else (if j < 9 then 35 else 0))))
      else
        if i < 4 then
          (if j < 5 then (if j < 2 then (if j < 1 then 0 else (-23 : ℤ)) else (if j < 3 then 0 else (if j < 4 then (-1 : ℤ) else 0))) else (if j < 7 then (if j < 6 then 0 else 0) else (if j < 8 then 0 else (if j < 9 then 0 else 24))))
        else
          (if j < 5 then (if j < 2 then (if j < 1 then (-3 : ℤ) else 0) else (if j < 3 then (-31 : ℤ) else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then 0 else 0) else (if j < 8 then 0 else (if j < 9 then 34 else 0))))
  else
    if i < 7 then
      if i < 6 then
        (if j < 5 then (if j < 2 then (if j < 1 then 0 else (-35 : ℤ)) else (if j < 3 then 0 else (if j < 4 then 1 else 0))) else (if j < 7 then (if j < 6 then 32 else 0) else (if j < 8 then 1 else (if j < 9 then 0 else 1))))
      else
        (if j < 5 then (if j < 2 then (if j < 1 then (-1 : ℤ) else 0) else (if j < 3 then (-22 : ℤ) else (if j < 4 then 0 else (-21 : ℤ)))) else (if j < 7 then (if j < 6 then 0 else (-3 : ℤ)) else (if j < 8 then 0 else (if j < 9 then 47 else 0))))
    else
      if i < 8 then
        (if j < 5 then (if j < 2 then (if j < 1 then 0 else (-1 : ℤ)) else (if j < 3 then 0 else (if j < 4 then (-10 : ℤ) else 0))) else (if j < 7 then (if j < 6 then (-48 : ℤ) else 0) else (if j < 8 then 58 else (if j < 9 then 0 else 1))))
      else
        if i < 9 then
          (if j < 5 then (if j < 2 then (if j < 1 then (-1 : ℤ) else 0) else (if j < 3 then (-34 : ℤ) else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then 0 else 0) else (if j < 8 then 0 else (if j < 9 then 35 else 0))))
        else
          (if j < 5 then (if j < 2 then (if j < 1 then 0 else (-1 : ℤ)) else (if j < 3 then 0 else (if j < 4 then (-34 : ℤ) else 0))) else (if j < 7 then (if j < 6 then 0 else 0) else (if j < 8 then 34 else (if j < 9 then 0 else 1))))
private def cU1 (i j : ℕ) : ℤ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then (-12 : ℤ) else 0))) else (if j < 7 then (if j < 6 then (-1 : ℤ) else 0) else (if j < 8 then 0 else (if j < 9 then 0 else (-1 : ℤ)))))
      else
        (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else (-23 : ℤ)))) else (if j < 7 then (if j < 6 then 0 else (-1 : ℤ)) else (if j < 8 then 0 else (if j < 9 then (-1 : ℤ) else 0))))
    else
      if i < 3 then
        (if j < 5 then (if j < 2 then (if j < 1 then 0 else (-52 : ℤ)) else (if j < 3 then 0 else (if j < 4 then (-1 : ℤ) else 0))) else (if j < 7 then (if j < 6 then (-1 : ℤ) else 0) else (if j < 8 then (-23 : ℤ) else (if j < 9 then 0 else (-1 : ℤ)))))
      else
        if i < 4 then
          (if j < 5 then (if j < 2 then (if j < 1 then (-34 : ℤ) else 0) else (if j < 3 then (-28 : ℤ) else (if j < 4 then 0 else (-1 : ℤ)))) else (if j < 7 then (if j < 6 then 0 else (-1 : ℤ)) else (if j < 8 then 0 else (if j < 9 then (-12 : ℤ) else 0))))
        else
          (if j < 5 then (if j < 2 then (if j < 1 then 0 else 43) else (if j < 3 then 0 else (if j < 4 then (-11 : ℤ) else 0))) else (if j < 7 then (if j < 6 then (-21 : ℤ) else 0) else (if j < 8 then (-1 : ℤ) else (if j < 9 then 0 else (-21 : ℤ)))))
  else
    if i < 7 then
      if i < 6 then
        (if j < 5 then (if j < 2 then (if j < 1 then 32 else 0) else (if j < 3 then 14 else (if j < 4 then 0 else 1))) else (if j < 7 then (if j < 6 then 0 else (-45 : ℤ)) else (if j < 8 then 0 else (if j < 9 then (-1 : ℤ) else 0))))
      else
        (if j < 5 then (if j < 2 then (if j < 1 then 0 else 8) else (if j < 3 then 0 else (if j < 4 then 14 else 0))) else (if j < 7 then (if j < 6 then 0 else 0) else (if j < 8 then 24 else (if j < 9 then 0 else 0))))
    else
      if i < 8 then
        (if j < 5 then (if j < 2 then (if j < 1 then 1 else 0) else (if j < 3 then 13 else (if j < 4 then 0 else 23))) else (if j < 7 then (if j < 6 then 0 else 27) else (if j < 8 then 0 else (if j < 9 then (-17 : ℤ) else 0))))
      else
        if i < 9 then
          (if j < 5 then (if j < 2 then (if j < 1 then 0 else 1) else (if j < 3 then 0 else (if j < 4 then 10 else 0))) else (if j < 7 then (if j < 6 then 23 else 0) else (if j < 8 then 0 else (if j < 9 then 0 else 23))))
        else
          (if j < 5 then (if j < 2 then (if j < 1 then 1 else 0) else (if j < 3 then 1 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then 0 else 20) else (if j < 8 then 0 else (if j < 9 then 31 else 0))))
private def cE1 (i j : ℕ) : ℤ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then 0 else (-1 : ℤ)) else (if j < 8 then 0 else (if j < 9 then 1 else 0))))
      else
        (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then (-1 : ℤ) else 0) else (if j < 8 then 0 else (if j < 9 then 0 else 1))))
    else
      if i < 3 then
        (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then 0 else (-1 : ℤ)) else (if j < 8 then 0 else (if j < 9 then 1 else 0))))
      else
        if i < 4 then
          (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then (-1 : ℤ) else 0) else (if j < 8 then 0 else (if j < 9 then 0 else 1))))
        else
          (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then 0 else (-1 : ℤ)) else (if j < 8 then 0 else (if j < 9 then 1 else 0))))
  else
    if i < 7 then
      if i < 6 then
        (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then (-1 : ℤ) else 0) else (if j < 8 then 0 else (if j < 9 then 0 else 1))))
      else
        (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then 0 else (-1 : ℤ)) else (if j < 8 then 0 else (if j < 9 then 1 else 0))))
    else
      if i < 8 then
        (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then (-1 : ℤ) else 0) else (if j < 8 then 0 else (if j < 9 then 0 else 1))))
      else
        if i < 9 then
          (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then 0 else (-1 : ℤ)) else (if j < 8 then 0 else (if j < 9 then 1 else 0))))
        else
          (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then (-1 : ℤ) else 0) else (if j < 8 then 0 else (if j < 9 then 0 else 1))))
private def cF1 (i j : ℕ) : ℤ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then 0 else 0) else (if j < 8 then 0 else (if j < 9 then 0 else 0))))
      else
        (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then 0 else 0) else (if j < 8 then 0 else (if j < 9 then 0 else 0))))
    else
      if i < 3 then
        (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then 0 else 0) else (if j < 8 then 0 else (if j < 9 then 0 else 0))))
      else
        if i < 4 then
          (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then 0 else 0) else (if j < 8 then 0 else (if j < 9 then 0 else 0))))
        else
          (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then 0 else 0) else (if j < 8 then 0 else (if j < 9 then 0 else 0))))
  else
    if i < 7 then
      if i < 6 then
        (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then 0 else 0) else (if j < 8 then 0 else (if j < 9 then 0 else 0))))
      else
        (if j < 5 then (if j < 2 then (if j < 1 then 0 else (-1 : ℤ)) else (if j < 3 then 0 else (if j < 4 then (-1 : ℤ) else 0))) else (if j < 7 then (if j < 6 then (-1 : ℤ) else 0) else (if j < 8 then (-1 : ℤ) else (if j < 9 then 0 else (-1 : ℤ)))))
    else
      if i < 8 then
        (if j < 5 then (if j < 2 then (if j < 1 then (-1 : ℤ) else 0) else (if j < 3 then (-1 : ℤ) else (if j < 4 then 0 else (-1 : ℤ)))) else (if j < 7 then (if j < 6 then 0 else (-1 : ℤ)) else (if j < 8 then 0 else (if j < 9 then (-1 : ℤ) else 0))))
      else
        if i < 9 then
          (if j < 5 then (if j < 2 then (if j < 1 then 0 else 1) else (if j < 3 then 0 else (if j < 4 then 1 else 0))) else (if j < 7 then (if j < 6 then 1 else 0) else (if j < 8 then 1 else (if j < 9 then 0 else 1))))
        else
          (if j < 5 then (if j < 2 then (if j < 1 then 1 else 0) else (if j < 3 then 1 else (if j < 4 then 0 else 1))) else (if j < 7 then (if j < 6 then 0 else 1) else (if j < 8 then 0 else (if j < 9 then 1 else 0))))
private def cDel1 (i j : ℕ) : ℤ :=
  if i < 5 then
    if i < 2 then
      if i < 1 then
        (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then 0 else 0) else (if j < 8 then 0 else (if j < 9 then 0 else 0))))
      else
        (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then 0 else 0) else (if j < 8 then 0 else (if j < 9 then 0 else 0))))
    else
      if i < 3 then
        (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then 0 else 0) else (if j < 8 then 0 else (if j < 9 then 0 else 0))))
      else
        if i < 4 then
          (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then 0 else 0) else (if j < 8 then 0 else (if j < 9 then 0 else 0))))
        else
          (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then 0 else 0) else (if j < 8 then 1 else (if j < 9 then 0 else 0))))
  else
    if i < 7 then
      if i < 6 then
        (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then 0 else 0) else (if j < 8 then 0 else (if j < 9 then 1 else 1))))
      else
        (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 1))) else (if j < 7 then (if j < 6 then 1 else 1) else (if j < 8 then 0 else (if j < 9 then 0 else 0))))
    else
      if i < 8 then
        (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then 0 else 0) else (if j < 8 then 1 else (if j < 9 then 1 else 1))))
      else
        if i < 9 then
          (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 1 else (if j < 4 then 1 else 1))) else (if j < 7 then (if j < 6 then 1 else 0) else (if j < 8 then 0 else (if j < 9 then 0 else 0))))
        else
          (if j < 5 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (if j < 4 then 0 else 0))) else (if j < 7 then (if j < 6 then 0 else 1) else (if j < 8 then 1 else (if j < 9 then 1 else 1))))

private def cN2 (i j : ℕ) : ℤ :=
  if i < 7 then
    if i < 3 then
      if i < 1 then
        (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else 1)) else (if j < 5 then (if j < 4 then 5 else 1) else (if j < 6 then 55 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 2 else 57) else (if j < 10 then 171 else 187)) else (if j < 13 then (if j < 12 then 139 else 203) else (if j < 14 then 203 else 203))))
      else
        if i < 2 then
          (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else 35)) else (if j < 5 then (if j < 4 then 29 else 75) else (if j < 6 then 106 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 16 else 48) else (if j < 10 then 83 else 135)) else (if j < 13 then (if j < 12 then 202 else 125) else (if j < 14 then 202 else 171))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 4 else (if j < 2 then 108 else 89)) else (if j < 5 then (if j < 4 then 203 else 203) else (if j < 6 then 203 else 169))) else (if j < 11 then (if j < 9 then (if j < 8 then 202 else 2) else (if j < 10 then 2 else 2)) else (if j < 13 then (if j < 12 then 37 else 3) else (if j < 14 then 2 else 1))))
    else
      if i < 5 then
        if i < 4 then
          (if j < 7 then (if j < 3 then (if j < 1 then 102 else (if j < 2 then 199 else 165)) else (if j < 5 then (if j < 4 then 173 else 203) else (if j < 6 then 203 else 52))) else (if j < 11 then (if j < 9 then (if j < 8 then 88 else 2) else (if j < 10 then 1 else 2)) else (if j < 13 then (if j < 12 then 1 else 3) else (if j < 14 then 2 else 34))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else 1)) else (if j < 5 then (if j < 4 then 2 else 1) else (if j < 6 then 13 else 96))) else (if j < 11 then (if j < 9 then (if j < 8 then 3 else 45) else (if j < 10 then 161 else 203)) else (if j < 13 then (if j < 12 then 202 else 153) else (if j < 14 then 171 else 177))))
      else
        if i < 6 then
          (if j < 7 then (if j < 3 then (if j < 1 then 12 else (if j < 2 then 1 else 1)) else (if j < 5 then (if j < 4 then 1 else 11) else (if j < 6 then 52 else 6))) else (if j < 11 then (if j < 9 then (if j < 8 then 204 else 169) else (if j < 10 then 175 else 3)) else (if j < 13 then (if j < 12 then 83 else 159) else (if j < 14 then 153 else 200))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else 34)) else (if j < 5 then (if j < 4 then 1 else 5) else (if j < 6 then 35 else 175))) else (if j < 11 then (if j < 9 then (if j < 8 then 101 else 202) else (if j < 10 then 3 else 135)) else (if j < 13 then (if j < 12 then 77 else 202) else (if j < 14 then 200 else 58))))
  else
    if i < 11 then
      if i < 9 then
        if i < 8 then
          (if j < 7 then (if j < 3 then (if j < 1 then 24 else (if j < 2 then 1 else 2)) else (if j < 5 then (if j < 4 then 51 else 24) else (if j < 6 then 84 else 199))) else (if j < 11 then (if j < 9 then (if j < 8 then 42 else 199) else (if j < 10 then 200 else 200)) else (if j < 13 then (if j < 12 then 1 else 53) else (if j < 14 then 115 else 35))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 203 else (if j < 2 then 108 else 202)) else (if j < 5 then (if j < 4 then 1 else 167) else (if j < 6 then 69 else 6))) else (if j < 11 then (if j < 9 then (if j < 8 then 203 else 48) else (if j < 10 then 6 else 2)) else (if j < 13 then (if j < 12 then 166 else 17) else (if j < 14 then 28 else 4))))
      else
        if i < 10 then
          (if j < 7 then (if j < 3 then (if j < 1 then 200 else (if j < 2 then 106 else 133)) else (if j < 5 then (if j < 4 then 196 else 21) else (if j < 6 then 145 else 179))) else (if j < 11 then (if j < 9 then (if j < 8 then 132 else 2) else (if j < 10 then 24 else 1)) else (if j < 13 then (if j < 12 then 1 else 86) else (if j < 14 then 2 else 2))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 132 else (if j < 2 then 204 else 100)) else (if j < 5 then (if j < 4 then 197 else 203) else (if j < 6 then 67 else 118))) else (if j < 11 then (if j < 9 then (if j < 8 then 195 else 2) else (if j < 10 then 2 else 1)) else (if j < 13 then (if j < 12 then 2 else 3) else (if j < 14 then 2 else 2))))
    else
      if i < 13 then
        if i < 12 then
          (if j < 7 then (if j < 3 then (if j < 1 then 203 else (if j < 2 then 170 else 203)) else (if j < 5 then (if j < 4 then 144 else 201) else (if j < 6 then 191 else 95))) else (if j < 11 then (if j < 9 then (if j < 8 then 8 else 2) else (if j < 10 then 2 else 2)) else (if j < 13 then (if j < 12 then 2 else 2) else (if j < 14 then 2 else 3))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 202 else (if j < 2 then 203 else 203)) else (if j < 5 then (if j < 4 then 188 else 98) else (if j < 6 then 3 else 106))) else (if j < 11 then (if j < 9 then (if j < 8 then 30 else 47) else (if j < 10 then 2 else 1)) else (if j < 13 then (if j < 12 then 46 else 99) else (if j < 14 then 1 else 1))))
      else
        if i < 14 then
          (if j < 7 then (if j < 3 then (if j < 1 then 50 else (if j < 2 then 2 else 32)) else (if j < 5 then (if j < 4 then 37 else 15) else (if j < 6 then 2 else 26))) else (if j < 11 then (if j < 9 then (if j < 8 then 2 else 202) else (if j < 10 then 194 else 204)) else (if j < 13 then (if j < 12 then 148 else 5) else (if j < 14 then 113 else 198))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 94 else (if j < 2 then 124 else 29)) else (if j < 5 then (if j < 4 then 2 else 2) else (if j < 6 then 2 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 2 else 203) else (if j < 10 then 204 else 152)) else (if j < 13 then (if j < 12 then 123 else 117) else (if j < 14 then 34 else 141))))
private def cV2 (i j : ℕ) : ℤ :=
  if i < 7 then
    if i < 3 then
      if i < 1 then
        (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then (-35 : ℤ) else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 19 else 12)) else (if j < 13 then (if j < 12 then 1 else 1) else (if j < 14 then 1 else 1))))
      else
        if i < 2 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else (-24 : ℤ))) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 1) else (if j < 14 then 0 else 23))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else (-41 : ℤ))) else (if j < 5 then (if j < 4 then (-1 : ℤ) else (-1 : ℤ)) else (if j < 6 then (-1 : ℤ) else 16))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 1) else (if j < 10 then 1 else 0)) else (if j < 13 then (if j < 12 then 25 else 0) else (if j < 14 then 0 else 0))))
    else
      if i < 5 then
        if i < 4 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then (-22 : ℤ) else (-1 : ℤ)) else (if j < 6 then (-1 : ℤ) else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 1 else 23))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then (-1 : ℤ) else 0) else (if j < 6 then (-9 : ℤ) else (-32 : ℤ)))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 23 else 19))))
      else
        if i < 6 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then (-36 : ℤ) else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 35 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then (-24 : ℤ) else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 1 else 23))))
  else
    if i < 11 then
      if i < 9 then
        if i < 8 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then (-35 : ℤ) else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-1 : ℤ) else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 35) else (if j < 14 then 1 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then (-35 : ℤ) else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-1 : ℤ) else 33) else (if j < 10 then 1 else 1)) else (if j < 13 then (if j < 12 then 0 else 1) else (if j < 14 then 0 else 0))))
      else
        if i < 10 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else (-9 : ℤ))) else (if j < 5 then (if j < 4 then (-1 : ℤ) else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-50 : ℤ) else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 59) else (if j < 14 then 0 else 1))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else (-19 : ℤ))) else (if j < 5 then (if j < 4 then 0 else (-1 : ℤ)) else (if j < 6 then (-46 : ℤ) else 60))) else (if j < 11 then (if j < 9 then (if j < 8 then 2 else 1) else (if j < 10 then 1 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 1 else 1))))
    else
      if i < 13 then
        if i < 12 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then (-24 : ℤ) else 0)) else (if j < 5 then (if j < 4 then (-42 : ℤ) else 0) else (if j < 6 then 0 else 62))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 1) else (if j < 10 then 1 else 0)) else (if j < 13 then (if j < 12 then 0 else 1) else (if j < 14 then 0 else 1))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else (-38 : ℤ)) else (if j < 6 then (-1 : ℤ) else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 7 else 0) else (if j < 10 then 1 else 0)) else (if j < 13 then (if j < 12 then 31 else 0) else (if j < 14 then 0 else 0))))
      else
        if i < 14 then
          (if j < 7 then (if j < 3 then (if j < 1 then (-34 : ℤ) else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then (-1 : ℤ) else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-1 : ℤ) else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 36 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then (-13 : ℤ) else (-20 : ℤ))) else (if j < 5 then (if j < 4 then (-1 : ℤ) else (-1 : ℤ)) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-1 : ℤ) else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 36) else (if j < 14 then 0 else 0))))
private def cU2 (i j : ℕ) : ℤ :=
  if i < 7 then
    if i < 3 then
      if i < 1 then
        (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then (-3 : ℤ) else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
      else
        if i < 2 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then (-18 : ℤ) else (-51 : ℤ)) else (if j < 6 then (-68 : ℤ) else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-11 : ℤ) else (-33 : ℤ)) else (if j < 10 then (-57 : ℤ) else (-15 : ℤ))) else (if j < 13 then (if j < 12 then 1 else 0) else (if j < 14 then (-1 : ℤ) else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then (-67 : ℤ) else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else (-1 : ℤ))) else (if j < 13 then (if j < 12 then 0 else (-2 : ℤ)) else (if j < 14 then (-1 : ℤ) else 0))))
    else
      if i < 5 then
        if i < 4 then
          (if j < 7 then (if j < 3 then (if j < 1 then (-69 : ℤ) else (if j < 2 then (-1 : ℤ) else (-26 : ℤ))) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else (-35 : ℤ)))) else (if j < 11 then (if j < 9 then (if j < 8 then (-60 : ℤ) else (-1 : ℤ)) else (if j < 10 then 0 else (-1 : ℤ))) else (if j < 13 then (if j < 12 then 0 else (-1 : ℤ)) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 30 else 0)) else (if j < 13 then (if j < 12 then 0 else (-36 : ℤ)) else (if j < 14 then 0 else 0))))
      else
        if i < 6 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 19 else 0)) else (if j < 13 then (if j < 12 then 0 else (-28 : ℤ)) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 17))) else (if j < 11 then (if j < 9 then (if j < 8 then 66 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
  else
    if i < 11 then
      if i < 9 then
        if i < 8 then
          (if j < 7 then (if j < 3 then (if j < 1 then 14 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 13) else (if j < 6 then 58 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else (-23 : ℤ)))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 65 else 2)) else (if j < 5 then (if j < 4 then 0 else 26) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then (-23 : ℤ) else 0) else (if j < 14 then (-19 : ℤ) else (-1 : ℤ)))))
      else
        if i < 10 then
          (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else 0)) else (if j < 5 then (if j < 4 then 0 else 1) else (if j < 6 then 1 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 1 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then (-1 : ℤ) else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 50 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then (-4 : ℤ) else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then (-1 : ℤ) else (-1 : ℤ)) else (if j < 14 then 0 else 0))))
    else
      if i < 13 then
        if i < 12 then
          (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 0 else 1)) else (if j < 5 then (if j < 4 then 0 else 1) else (if j < 6 then 8 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 5 else 0) else (if j < 10 then 0 else (-1 : ℤ))) else (if j < 13 then (if j < 12 then (-1 : ℤ) else 0) else (if j < 14 then (-1 : ℤ) else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 2 else (if j < 2 then 1 else 1)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 32) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 68) else (if j < 14 then 0 else 0))))
      else
        if i < 14 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 1 else 22)) else (if j < 5 then (if j < 4 then 25 else 10) else (if j < 6 then 0 else 18))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 1) else (if j < 10 then 7 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 1))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 1 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 1) else (if j < 10 then 0 else 18)) else (if j < 13 then (if j < 12 then 24 else 0) else (if j < 14 then 23 else 23))))
private def cE2 (i j : ℕ) : ℤ :=
  if i < 7 then
    if i < 3 then
      if i < 1 then
        (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then (-1 : ℤ) else 1))))
      else
        if i < 2 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else (-1 : ℤ)) else (if j < 14 then 0 else 1))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-1 : ℤ) else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 1 else 0) else (if j < 14 then 0 else 0))))
    else
      if i < 5 then
        if i < 4 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then (-1 : ℤ) else 1))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then (-1 : ℤ) else 1))))
      else
        if i < 6 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else (-1 : ℤ)))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 1 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then (-1 : ℤ) else 1))))
  else
    if i < 11 then
      if i < 9 then
        if i < 8 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-1 : ℤ) else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 1 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-1 : ℤ) else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 1) else (if j < 14 then 0 else 0))))
      else
        if i < 10 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else (-1 : ℤ)) else (if j < 14 then 0 else 1))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then (-1 : ℤ) else 1))))
    else
      if i < 13 then
        if i < 12 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else (-1 : ℤ)) else (if j < 14 then 0 else 1))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-1 : ℤ) else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 1 else 0) else (if j < 14 then 0 else 0))))
      else
        if i < 14 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-1 : ℤ) else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 1 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-1 : ℤ) else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 1) else (if j < 14 then 0 else 0))))
private def cF2 (i j : ℕ) : ℤ :=
  if i < 7 then
    if i < 3 then
      if i < 1 then
        (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
      else
        if i < 2 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then (-1 : ℤ) else (-1 : ℤ)) else (if j < 6 then (-1 : ℤ) else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then (-1 : ℤ) else 0)) else (if j < 13 then (if j < 12 then (-1 : ℤ) else 0) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then (-1 : ℤ) else (-1 : ℤ)))))
    else
      if i < 5 then
        if i < 4 then
          (if j < 7 then (if j < 3 then (if j < 1 then (-1 : ℤ) else (if j < 2 then (-1 : ℤ) else (-1 : ℤ))) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else (-1 : ℤ)))) else (if j < 11 then (if j < 9 then (if j < 8 then (-1 : ℤ) else (-1 : ℤ)) else (if j < 10 then 0 else (-1 : ℤ))) else (if j < 13 then (if j < 12 then 0 else (-1 : ℤ)) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
      else
        if i < 6 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
  else
    if i < 11 then
      if i < 9 then
        if i < 8 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 1))))
      else
        if i < 10 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 1 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 1) else (if j < 10 then 1 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 1 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 1) else (if j < 14 then 0 else 0))))
    else
      if i < 13 then
        if i < 12 then
          (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 0 else 1)) else (if j < 5 then (if j < 4 then 0 else 1) else (if j < 6 then 1 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 0) else (if j < 10 then 0 else 1)) else (if j < 13 then (if j < 12 then 1 else 0) else (if j < 14 then 1 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
      else
        if i < 14 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
private def cDel2 (i j : ℕ) : ℤ :=
  if i < 7 then
    if i < 3 then
      if i < 1 then
        (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
      else
        if i < 2 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
    else
      if i < 5 then
        if i < 4 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 1))))
      else
        if i < 6 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 1) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 1 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
  else
    if i < 11 then
      if i < 9 then
        if i < 8 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 1)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 1 else 0) else (if j < 14 then 0 else 0))))
      else
        if i < 10 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 1) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 1 else 0))))
    else
      if i < 13 then
        if i < 12 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 1))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
      else
        if i < 14 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 1) else (if j < 10 then 1 else 1)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 1 else 1) else (if j < 14 then 1 else 1))))

private def cBlkTag (i : ℕ) : ℕ :=
  (if i < 25 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 1 else (if i < 2 then 1 else 0)) else (if i < 4 then 0 else (if i < 5 then 2 else 0))) else (if i < 9 then (if i < 7 then 2 else (if i < 8 then 0 else 3)) else (if i < 10 then 3 else (if i < 11 then 3 else 3)))) else (if i < 18 then (if i < 15 then (if i < 13 then 3 else (if i < 14 then 3 else 2)) else (if i < 16 then 2 else (if i < 17 then 1 else 2))) else (if i < 21 then (if i < 19 then 2 else (if i < 20 then 2 else 2)) else (if i < 23 then (if i < 22 then 0 else 1) else (if i < 24 then 3 else 3))))) else (if i < 37 then (if i < 31 then (if i < 28 then (if i < 26 then 2 else (if i < 27 then 2 else 2)) else (if i < 29 then 2 else (if i < 30 then 1 else 0))) else (if i < 34 then (if i < 32 then 3 else (if i < 33 then 3 else 3)) else (if i < 35 then 3 else (if i < 36 then 3 else 3)))) else (if i < 43 then (if i < 40 then (if i < 38 then 1 else (if i < 39 then 1 else 2)) else (if i < 41 then 1 else (if i < 42 then 2 else 1))) else (if i < 46 then (if i < 44 then 0 else (if i < 45 then 3 else 0)) else (if i < 48 then (if i < 47 then 1 else 2) else (if i < 49 then 0 else 0))))))
private def cBlkIdx (i : ℕ) : ℕ :=
  (if i < 25 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 1 else 0)) else (if i < 4 then 1 else (if i < 5 then 0 else 2))) else (if i < 9 then (if i < 7 then 1 else (if i < 8 then 3 else 0)) else (if i < 10 then 1 else (if i < 11 then 2 else 3)))) else (if i < 18 then (if i < 15 then (if i < 13 then 4 else (if i < 14 then 5 else 2)) else (if i < 16 then 3 else (if i < 17 then 2 else 4))) else (if i < 21 then (if i < 19 then 5 else (if i < 20 then 6 else 7)) else (if i < 23 then (if i < 22 then 4 else 3) else (if i < 24 then 6 else 7))))) else (if i < 37 then (if i < 31 then (if i < 28 then (if i < 26 then 8 else (if i < 27 then 9 else 10)) else (if i < 29 then 11 else (if i < 30 then 4 else 5))) else (if i < 34 then (if i < 32 then 8 else (if i < 33 then 9 else 10)) else (if i < 35 then 11 else (if i < 36 then 12 else 13)))) else (if i < 43 then (if i < 40 then (if i < 38 then 5 else (if i < 39 then 6 else 12)) else (if i < 41 then 7 else (if i < 42 then 13 else 8))) else (if i < 46 then (if i < 44 then 6 else (if i < 45 then 14 else 7)) else (if i < 48 then (if i < 47 then 9 else 14) else (if i < 49 then 8 else 9))))))
private def cBlkT (i : ℕ) : ℤ :=
  (if i < 25 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 129 else (if i < 2 then 335 else 541)) else (if i < 4 then 747 else (if i < 5 then 953 else 1159))) else (if i < 9 then (if i < 7 then 1365 else (if i < 8 then 1571 else 1779)) else (if i < 10 then 1985 else (if i < 11 then 2191 else 2397)))) else (if i < 18 then (if i < 15 then (if i < 13 then 2603 else (if i < 14 then 2809 else 3015)) else (if i < 16 then 3221 else (if i < 17 then 3443 else 3650))) else (if i < 21 then (if i < 19 then 3856 else (if i < 20 then 4062 else 4268)) else (if i < 23 then (if i < 22 then 4475 else 4776) else (if i < 24 then 4982 else 5188))))) else (if i < 37 then (if i < 31 then (if i < 28 then (if i < 26 then 5395 else (if i < 27 then 5601 else 5807)) else (if i < 29 then 6014 else (if i < 30 then 6221 else 6428))) else (if i < 34 then (if i < 32 then 6634 else (if i < 33 then 6840 else 7046)) else (if i < 35 then 7253 else (if i < 36 then 7459 else 7665)))) else (if i < 43 then (if i < 40 then (if i < 38 then 7872 else (if i < 39 then 8078 else 8284)) else (if i < 41 then 8807 else (if i < 42 then 9126 else 9332))) else (if i < 46 then (if i < 44 then 9538 else (if i < 45 then 9839 else 10045)) else (if i < 48 then (if i < 47 then 10252 else 12053) else (if i < 49 then 12267 else 12474))))))
private def cBlkC (i : ℕ) : ℤ :=
  (if i < 25 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 0 else 0)) else (if i < 4 then 0 else (if i < 5 then 0 else 0))) else (if i < 9 then (if i < 7 then 0 else (if i < 8 then 0 else 0)) else (if i < 10 then 0 else (if i < 11 then 0 else 0)))) else (if i < 18 then (if i < 15 then (if i < 13 then 0 else (if i < 14 then 0 else 0)) else (if i < 16 then 0 else (if i < 17 then (-7 : ℤ) else (-8 : ℤ)))) else (if i < 21 then (if i < 19 then (-7 : ℤ) else (if i < 20 then (-7 : ℤ) else (-6 : ℤ))) else (if i < 23 then (if i < 22 then (-8 : ℤ) else (-8 : ℤ)) else (if i < 24 then (-6 : ℤ) else (-5 : ℤ)))))) else (if i < 37 then (if i < 31 then (if i < 28 then (if i < 26 then (-6 : ℤ) else (if i < 27 then (-6 : ℤ) else (-6 : ℤ))) else (if i < 29 then (-7 : ℤ) else (if i < 30 then (-14 : ℤ) else (-15 : ℤ)))) else (if i < 34 then (if i < 32 then (-13 : ℤ) else (if i < 33 then (-13 : ℤ) else (-13 : ℤ))) else (if i < 35 then (-14 : ℤ) else (if i < 36 then (-14 : ℤ) else (-13 : ℤ))))) else (if i < 43 then (if i < 40 then (if i < 38 then (-15 : ℤ) else (if i < 39 then (-15 : ℤ) else (-12 : ℤ))) else (if i < 41 then (-24 : ℤ) else (if i < 42 then (-25 : ℤ) else (-24 : ℤ)))) else (if i < 46 then (if i < 44 then (-21 : ℤ) else (if i < 45 then (-22 : ℤ) else (-21 : ℤ))) else (if i < 48 then (if i < 47 then (-24 : ℤ) else (-37 : ℤ)) else (if i < 49 then (-32 : ℤ) else (-36 : ℤ)))))))
private def cRankX1 (i : ℕ) : ℕ :=
  (if i < 5 then (if i < 2 then (if i < 1 then 2 else 3) else (if i < 3 then 5 else (if i < 4 then 7 else 21))) else (if i < 7 then (if i < 6 then 30 else 43) else (if i < 8 then 45 else (if i < 9 then 48 else 49))))
private def cRankY1 (i : ℕ) : ℕ :=
  (if i < 5 then (if i < 2 then (if i < 1 then 0 else 1) else (if i < 3 then 16 else (if i < 4 then 22 else 29))) else (if i < 7 then (if i < 6 then 37 else 38) else (if i < 8 then 40 else (if i < 9 then 42 else 46))))
private def cRankX2 (i : ℕ) : ℕ :=
  (if i < 7 then (if i < 3 then (if i < 1 then 4 else (if i < 2 then 6 else 14)) else (if i < 5 then (if i < 4 then 15 else 17) else (if i < 6 then 18 else 19))) else (if i < 11 then (if i < 9 then (if i < 8 then 20 else 25) else (if i < 10 then 26 else 27)) else (if i < 13 then (if i < 12 then 28 else 39) else (if i < 14 then 41 else 47))))
private def cRankY2 (i : ℕ) : ℕ :=
  (if i < 7 then (if i < 3 then (if i < 1 then 8 else (if i < 2 then 9 else 10)) else (if i < 5 then (if i < 4 then 11 else 12) else (if i < 6 then 13 else 23))) else (if i < 11 then (if i < 9 then (if i < 8 then 24 else 31) else (if i < 10 then 32 else 33)) else (if i < 13 then (if i < 12 then 34 else 35) else (if i < 14 then 36 else 44))))

private def tx1 (i : ℕ) : ℤ := (205 : ℤ) * (17 + cdX1 i * 13) - sumFinZ (fun j => cN1 i j * (cdY1 j : ℤ)) 10
private def cx1 (i : ℕ) : ℤ := -((cdX1 i * cdX1 i + csigX1 i : ℕ) : ℤ) - sumFinZ (fun j => cDel1 i j * (cdY1 j : ℤ)) 10
private def ty1 (j : ℕ) : ℤ := (205 : ℤ) * (17 + cdY1 j * 13) - sumFinZ (fun i => cN1 i j * (cdX1 i : ℤ)) 10
private def cy1 (j : ℕ) : ℤ := -((cdY1 j * cdY1 j + csigY1 j : ℕ) : ℤ) - sumFinZ (fun i => cDel1 i j * (cdX1 i : ℤ)) 10
private def tx2 (i : ℕ) : ℤ := (205 : ℤ) * (17 + cdX2 i * 13) - sumFinZ (fun j => cN2 i j * (cdY2 j : ℤ)) 15
private def cx2 (i : ℕ) : ℤ := -((cdX2 i * cdX2 i + csigX2 i : ℕ) : ℤ) - sumFinZ (fun j => cDel2 i j * (cdY2 j : ℤ)) 15
private def ty2 (j : ℕ) : ℤ := (205 : ℤ) * (17 + cdY2 j * 13) - sumFinZ (fun i => cN2 i j * (cdX2 i : ℤ)) 15
private def cy2 (j : ℕ) : ℤ := -((cdY2 j * cdY2 j + csigY2 j : ℕ) : ℤ) - sumFinZ (fun i => cDel2 i j * (cdX2 i : ℤ)) 15

-- Individual pure-kernel `rfl` certificate verifications (zero `native_decide`!)
private lemma hHL_d1 (i : Fin 10) : (∑ j : Fin 15, if ceHL i.val j.val = true then 1 else 0) = cdX1 i.val := by
  rw [sum_fin_eq_sumFinN (fun b => if ceHL i.val b = true then 1 else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 10 (rfl : allFinB (fun a => sumFinN (fun b => if ceHL a b then 1 else 0) 15 == cdX1 a) 10 = true) i.val i.isLt)
private lemma hHL_s1 (i : Fin 10) : (∑ j : Fin 15, if ceHL i.val j.val = true then cdX2 j.val else 0) = csigX1 i.val := by
  rw [sum_fin_eq_sumFinN (fun b => if ceHL i.val b = true then cdX2 b else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 10 (rfl : allFinB (fun a => sumFinN (fun b => if ceHL a b then cdX2 b else 0) 15 == csigX1 a) 10 = true) i.val i.isLt)
private lemma hHL_d2 (j : Fin 15) : (∑ i : Fin 10, if ceHL i.val j.val = true then 1 else 0) = cdX2 j.val := by
  rw [sum_fin_eq_sumFinN (fun a => if ceHL a j.val = true then 1 else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun b => sumFinN (fun a => if ceHL a b then 1 else 0) 10 == cdX2 b) 15 = true) j.val j.isLt)
private lemma hHL_s2 (j : Fin 15) : (∑ i : Fin 10, if ceHL i.val j.val = true then cdX1 i.val else 0) = csigX2 j.val := by
  rw [sum_fin_eq_sumFinN (fun a => if ceHL a j.val = true then cdX1 a else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun b => sumFinN (fun a => if ceHL a b then cdX1 a else 0) 10 == csigX2 b) 15 = true) j.val j.isLt)
private lemma hHR_d1 (i : Fin 10) : (∑ j : Fin 15, if ceHR i.val j.val = true then 1 else 0) = cdY1 i.val := by
  rw [sum_fin_eq_sumFinN (fun b => if ceHR i.val b = true then 1 else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 10 (rfl : allFinB (fun a => sumFinN (fun b => if ceHR a b then 1 else 0) 15 == cdY1 a) 10 = true) i.val i.isLt)
private lemma hHR_s1 (i : Fin 10) : (∑ j : Fin 15, if ceHR i.val j.val = true then cdY2 j.val else 0) = csigY1 i.val := by
  rw [sum_fin_eq_sumFinN (fun b => if ceHR i.val b = true then cdY2 b else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 10 (rfl : allFinB (fun a => sumFinN (fun b => if ceHR a b then cdY2 b else 0) 15 == csigY1 a) 10 = true) i.val i.isLt)
private lemma hHR_d2 (j : Fin 15) : (∑ i : Fin 10, if ceHR i.val j.val = true then 1 else 0) = cdY2 j.val := by
  rw [sum_fin_eq_sumFinN (fun a => if ceHR a j.val = true then 1 else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun b => sumFinN (fun a => if ceHR a b then 1 else 0) 10 == cdY2 b) 15 = true) j.val j.isLt)
private lemma hHR_s2 (j : Fin 15) : (∑ i : Fin 10, if ceHR i.val j.val = true then cdY1 i.val else 0) = csigY2 j.val := by
  rw [sum_fin_eq_sumFinN (fun a => if ceHR a j.val = true then cdY1 a else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun b => sumFinN (fun a => if ceHR a b then cdY1 a else 0) 10 == csigY2 b) 15 = true) j.val j.isLt)

private lemma hSum_dX1 : (∑ i : Fin 10, cdX1 i.val) = 17 := by
  rw [sum_fin_eq_sumFinN (fun a => cdX1 a)]; rfl
private lemma hSum_dX2 : (∑ j : Fin 15, cdX2 j.val) = 17 := by
  rw [sum_fin_eq_sumFinN (fun b => cdX2 b)]; rfl
private lemma hSum_dY1 : (∑ i : Fin 10, cdY1 i.val) = 17 := by
  rw [sum_fin_eq_sumFinN (fun a => cdY1 a)]; rfl
private lemma hSum_dY2 : (∑ j : Fin 15, cdY2 j.val) = 17 := by
  rw [sum_fin_eq_sumFinN (fun b => cdY2 b)]; rfl

-- Block 1 row/col sums
private lemma hB1_rN (i : Fin 10) : (∑ j : Fin 10, cN1 i.val j.val) = 1230 := by
  rw [sum_fin_eq_sumFinZ (fun b => cN1 i.val b)]; exact beq_iff_eq.mp (allFinB_spec _ 10 (rfl : allFinB (fun a => sumFinZ (fun b => cN1 a b) 10 == 1230) 10 = true) i.val i.isLt)
private lemma hB1_rD (i : Fin 10) : (∑ j : Fin 10, cDel1 i.val j.val) = (cdX1 i.val : ℤ) := by
  rw [sum_fin_eq_sumFinZ (fun b => cDel1 i.val b)]; exact beq_iff_eq.mp (allFinB_spec _ 10 (rfl : allFinB (fun a => sumFinZ (fun b => cDel1 a b) 10 == (cdX1 a : ℤ)) 10 = true) i.val i.isLt)
private lemma hB1_rV (i : Fin 10) : (∑ j : Fin 10, if cisRow1 i.val j.val = true then cV1 i.val j.val else 0) = 0 := by
  rw [sum_fin_eq_sumFinZ (fun b => if cisRow1 i.val b = true then cV1 i.val b else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 10 (rfl : allFinB (fun a => sumFinZ (fun b => if cisRow1 a b then cV1 a b else 0) 10 == 0) 10 = true) i.val i.isLt)
private lemma hB1_rdV (i : Fin 10) : (∑ j : Fin 10, if cisRow1 i.val j.val = true then (cdY1 j.val : ℤ) * cV1 i.val j.val else 0) = 71 := by
  rw [sum_fin_eq_sumFinZ (fun b => if cisRow1 i.val b = true then (cdY1 b : ℤ) * cV1 i.val b else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 10 (rfl : allFinB (fun a => sumFinZ (fun b => if cisRow1 a b then (cdY1 b : ℤ) * cV1 a b else 0) 10 == 71) 10 = true) i.val i.isLt)
private lemma hB1_rE (i : Fin 10) : (∑ j : Fin 10, if cisRow1 i.val j.val = true then cE1 i.val j.val else 0) = 0 := by
  rw [sum_fin_eq_sumFinZ (fun b => if cisRow1 i.val b = true then cE1 i.val b else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 10 (rfl : allFinB (fun a => sumFinZ (fun b => if cisRow1 a b then cE1 a b else 0) 10 == 0) 10 = true) i.val i.isLt)
private lemma hB1_rdE (i : Fin 10) : (∑ j : Fin 10, if cisRow1 i.val j.val = true then (cdY1 j.val : ℤ) * cE1 i.val j.val else 0) = 1 := by
  rw [sum_fin_eq_sumFinZ (fun b => if cisRow1 i.val b = true then (cdY1 b : ℤ) * cE1 i.val b else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 10 (rfl : allFinB (fun a => sumFinZ (fun b => if cisRow1 a b then (cdY1 b : ℤ) * cE1 a b else 0) 10 == 1) 10 = true) i.val i.isLt)

private lemma hB1_cN (j : Fin 10) : (∑ i : Fin 10, cN1 i.val j.val) = 1230 := by
  rw [sum_fin_eq_sumFinZ (fun a => cN1 a j.val)]; exact beq_iff_eq.mp (allFinB_spec _ 10 (rfl : allFinB (fun b => sumFinZ (fun a => cN1 a b) 10 == 1230) 10 = true) j.val j.isLt)
private lemma hB1_cD (j : Fin 10) : (∑ i : Fin 10, cDel1 i.val j.val) = (cdY1 j.val : ℤ) := by
  rw [sum_fin_eq_sumFinZ (fun a => cDel1 a j.val)]; exact beq_iff_eq.mp (allFinB_spec _ 10 (rfl : allFinB (fun b => sumFinZ (fun a => cDel1 a b) 10 == (cdY1 b : ℤ)) 10 = true) j.val j.isLt)
private lemma hB1_cU (j : Fin 10) : (∑ i : Fin 10, if cisRow1 i.val j.val = true then 0 else cU1 i.val j.val) = 0 := by
  rw [sum_fin_eq_sumFinZ (fun a => if cisRow1 a j.val = true then 0 else cU1 a j.val)]; exact beq_iff_eq.mp (allFinB_spec _ 10 (rfl : allFinB (fun b => sumFinZ (fun a => if cisRow1 a b then 0 else cU1 a b) 10 == 0) 10 = true) j.val j.isLt)
private lemma hB1_cdU (j : Fin 10) : (∑ i : Fin 10, if cisRow1 i.val j.val = true then 0 else (cdX1 i.val : ℤ) * cU1 i.val j.val) = 71 := by
  rw [sum_fin_eq_sumFinZ (fun a => if cisRow1 a j.val = true then 0 else (cdX1 a : ℤ) * cU1 a j.val)]; exact beq_iff_eq.mp (allFinB_spec _ 10 (rfl : allFinB (fun b => sumFinZ (fun a => if cisRow1 a b then 0 else (cdX1 a : ℤ) * cU1 a b) 10 == 71) 10 = true) j.val j.isLt)
private lemma hB1_cF (j : Fin 10) : (∑ i : Fin 10, if cisRow1 i.val j.val = true then 0 else cF1 i.val j.val) = 0 := by
  rw [sum_fin_eq_sumFinZ (fun a => if cisRow1 a j.val = true then 0 else cF1 a j.val)]; exact beq_iff_eq.mp (allFinB_spec _ 10 (rfl : allFinB (fun b => sumFinZ (fun a => if cisRow1 a b then 0 else cF1 a b) 10 == 0) 10 = true) j.val j.isLt)
private lemma hB1_cdF (j : Fin 10) : (∑ i : Fin 10, if cisRow1 i.val j.val = true then 0 else (cdX1 i.val : ℤ) * cF1 i.val j.val) = 1 := by
  rw [sum_fin_eq_sumFinZ (fun a => if cisRow1 a j.val = true then 0 else (cdX1 a : ℤ) * cF1 a j.val)]; exact beq_iff_eq.mp (allFinB_spec _ 10 (rfl : allFinB (fun b => sumFinZ (fun a => if cisRow1 a b then 0 else (cdX1 a : ℤ) * cF1 a b) 10 == 1) 10 = true) j.val j.isLt)

private lemma hB1_cell (i j : Fin 10) :
    let N := cN1 i.val j.val; let dl := cDel1 i.val j.val
    let v := if cisRow1 i.val j.val = true then cV1 i.val j.val else cU1 i.val j.val
    let e := if cisRow1 i.val j.val = true then cE1 i.val j.val else cF1 i.val j.val
    1 ≤ 2 * N * 71 - 205 * |v| ∧
    1 ≤ 2 * (205 - N) * 71 - 205 * |v| ∧
    0 ≤ 2 * (N * 71 + dl) - 205 * |v| - 2 * 35 * |e| ∧
    2 * (N * 71 + dl) + 205 * |v| + 2 * 35 * |e| ≤ 2 * 205 * 71 := by
  have hchk : allFinB (fun a => allFinB (fun b =>
    let N := cN1 a b; let dl := cDel1 a b
    let v := if cisRow1 a b then cV1 a b else cU1 a b
    let e := if cisRow1 a b then cE1 a b else cF1 a b
    decide (1 ≤ 2 * N * 71 - 205 * |v|) &&
    decide (1 ≤ 2 * (205 - N) * 71 - 205 * |v|) &&
    decide (0 ≤ 2 * (N * 71 + dl) - 205 * |v| - 2 * 35 * |e|) &&
    decide (2 * (N * 71 + dl) + 205 * |v| + 2 * 35 * |e| ≤ 2 * 205 * 71)) 10) 10 = true := rfl
  have hij := allFinB_spec _ 10 (allFinB_spec _ 10 hchk i.val i.isLt) j.val j.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hij
  exact ⟨hij.1.1.1, hij.1.1.2, hij.1.2, hij.2⟩

-- Block 2 row/col sums
private lemma hB2_rN (i : Fin 15) : (∑ j : Fin 15, cN2 i.val j.val) = 1230 := by
  rw [sum_fin_eq_sumFinZ (fun b => cN2 i.val b)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun a => sumFinZ (fun b => cN2 a b) 15 == 1230) 15 = true) i.val i.isLt)
private lemma hB2_rD (i : Fin 15) : (∑ j : Fin 15, cDel2 i.val j.val) = (cdX2 i.val : ℤ) := by
  rw [sum_fin_eq_sumFinZ (fun b => cDel2 i.val b)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun a => sumFinZ (fun b => cDel2 a b) 15 == (cdX2 a : ℤ)) 15 = true) i.val i.isLt)
private lemma hB2_rV (i : Fin 15) : (∑ j : Fin 15, if cisRow2 i.val j.val = true then cV2 i.val j.val else 0) = 0 := by
  rw [sum_fin_eq_sumFinZ (fun b => if cisRow2 i.val b = true then cV2 i.val b else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun a => sumFinZ (fun b => if cisRow2 a b then cV2 a b else 0) 15 == 0) 15 = true) i.val i.isLt)
private lemma hB2_rdV (i : Fin 15) : (∑ j : Fin 15, if cisRow2 i.val j.val = true then (cdY2 j.val : ℤ) * cV2 i.val j.val else 0) = 71 := by
  rw [sum_fin_eq_sumFinZ (fun b => if cisRow2 i.val b = true then (cdY2 b : ℤ) * cV2 i.val b else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun a => sumFinZ (fun b => if cisRow2 a b then (cdY2 b : ℤ) * cV2 a b else 0) 15 == 71) 15 = true) i.val i.isLt)
private lemma hB2_rE (i : Fin 15) : (∑ j : Fin 15, if cisRow2 i.val j.val = true then cE2 i.val j.val else 0) = 0 := by
  rw [sum_fin_eq_sumFinZ (fun b => if cisRow2 i.val b = true then cE2 i.val b else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun a => sumFinZ (fun b => if cisRow2 a b then cE2 a b else 0) 15 == 0) 15 = true) i.val i.isLt)
private lemma hB2_rdE (i : Fin 15) : (∑ j : Fin 15, if cisRow2 i.val j.val = true then (cdY2 j.val : ℤ) * cE2 i.val j.val else 0) = 1 := by
  rw [sum_fin_eq_sumFinZ (fun b => if cisRow2 i.val b = true then (cdY2 b : ℤ) * cE2 i.val b else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun a => sumFinZ (fun b => if cisRow2 a b then (cdY2 b : ℤ) * cE2 a b else 0) 15 == 1) 15 = true) i.val i.isLt)

private lemma hB2_cN (j : Fin 15) : (∑ i : Fin 15, cN2 i.val j.val) = 1230 := by
  rw [sum_fin_eq_sumFinZ (fun a => cN2 a j.val)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun b => sumFinZ (fun a => cN2 a b) 15 == 1230) 15 = true) j.val j.isLt)
private lemma hB2_cD (j : Fin 15) : (∑ i : Fin 15, cDel2 i.val j.val) = (cdY2 j.val : ℤ) := by
  rw [sum_fin_eq_sumFinZ (fun a => cDel2 a j.val)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun b => sumFinZ (fun a => cDel2 a b) 15 == (cdY2 b : ℤ)) 15 = true) j.val j.isLt)
private lemma hB2_cU (j : Fin 15) : (∑ i : Fin 15, if cisRow2 i.val j.val = true then 0 else cU2 i.val j.val) = 0 := by
  rw [sum_fin_eq_sumFinZ (fun a => if cisRow2 a j.val = true then 0 else cU2 a j.val)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun b => sumFinZ (fun a => if cisRow2 a b then 0 else cU2 a b) 15 == 0) 15 = true) j.val j.isLt)
private lemma hB2_cdU (j : Fin 15) : (∑ i : Fin 15, if cisRow2 i.val j.val = true then 0 else (cdX2 i.val : ℤ) * cU2 i.val j.val) = 71 := by
  rw [sum_fin_eq_sumFinZ (fun a => if cisRow2 a j.val = true then 0 else (cdX2 a : ℤ) * cU2 a j.val)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun b => sumFinZ (fun a => if cisRow2 a b then 0 else (cdX2 a : ℤ) * cU2 a b) 15 == 71) 15 = true) j.val j.isLt)
private lemma hB2_cF (j : Fin 15) : (∑ i : Fin 15, if cisRow2 i.val j.val = true then 0 else cF2 i.val j.val) = 0 := by
  rw [sum_fin_eq_sumFinZ (fun a => if cisRow2 a j.val = true then 0 else cF2 a j.val)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun b => sumFinZ (fun a => if cisRow2 a b then 0 else cF2 a b) 15 == 0) 15 = true) j.val j.isLt)
private lemma hB2_cdF (j : Fin 15) : (∑ i : Fin 15, if cisRow2 i.val j.val = true then 0 else (cdX2 i.val : ℤ) * cF2 i.val j.val) = 1 := by
  rw [sum_fin_eq_sumFinZ (fun a => if cisRow2 a j.val = true then 0 else (cdX2 a : ℤ) * cF2 a j.val)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun b => sumFinZ (fun a => if cisRow2 a b then 0 else (cdX2 a : ℤ) * cF2 a b) 15 == 1) 15 = true) j.val j.isLt)

private lemma hB2_cell (i j : Fin 15) :
    let N := cN2 i.val j.val; let dl := cDel2 i.val j.val
    let v := if cisRow2 i.val j.val = true then cV2 i.val j.val else cU2 i.val j.val
    let e := if cisRow2 i.val j.val = true then cE2 i.val j.val else cF2 i.val j.val
    1 ≤ 2 * N * 71 - 205 * |v| ∧
    1 ≤ 2 * (205 - N) * 71 - 205 * |v| ∧
    0 ≤ 2 * (N * 71 + dl) - 205 * |v| - 2 * 35 * |e| ∧
    2 * (N * 71 + dl) + 205 * |v| + 2 * 35 * |e| ≤ 2 * 205 * 71 := by
  have hchk : allFinB (fun a => allFinB (fun b =>
    let N := cN2 a b; let dl := cDel2 a b
    let v := if cisRow2 a b then cV2 a b else cU2 a b
    let e := if cisRow2 a b then cE2 a b else cF2 a b
    decide (1 ≤ 2 * N * 71 - 205 * |v|) &&
    decide (1 ≤ 2 * (205 - N) * 71 - 205 * |v|) &&
    decide (0 ≤ 2 * (N * 71 + dl) - 205 * |v| - 2 * 35 * |e|) &&
    decide (2 * (N * 71 + dl) + 205 * |v| + 2 * 35 * |e| ≤ 2 * 205 * 71)) 15) 15 = true := rfl
  have hij := allFinB_spec _ 15 (allFinB_spec _ 15 hchk i.val i.isLt) j.val j.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hij
  exact ⟨hij.1.1.1, hij.1.1.2, hij.1.2, hij.2⟩

-- Block ranking, uniform separation, and polynomial sum checks (all pure `rfl`!)
private lemma hRkX1 (i : Fin 10) :
    let r := cRankX1 i.val
    r < 50 ∧ cBlkTag r = 0 ∧ cBlkIdx r = i.val ∧ cBlkT r = tx1 i.val ∧ cBlkC r = cx1 i.val := by
  have hchk : allFinB (fun a => let r := cRankX1 a
    decide (r < 50) && (cBlkTag r == 0) && (cBlkIdx r == a) &&
    (cBlkT r == tx1 a) && (cBlkC r == cx1 a)) 10 = true := rfl
  have h := allFinB_spec _ 10 hchk i.val i.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private lemma hRkY1 (j : Fin 10) :
    let r := cRankY1 j.val
    r < 50 ∧ cBlkTag r = 1 ∧ cBlkIdx r = j.val ∧ cBlkT r = ty1 j.val ∧ cBlkC r = cy1 j.val := by
  have hchk : allFinB (fun a => let r := cRankY1 a
    decide (r < 50) && (cBlkTag r == 1) && (cBlkIdx r == a) &&
    (cBlkT r == ty1 a) && (cBlkC r == cy1 a)) 10 = true := rfl
  have h := allFinB_spec _ 10 hchk j.val j.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private lemma hRkX2 (i : Fin 15) :
    let r := cRankX2 i.val
    r < 50 ∧ cBlkTag r = 2 ∧ cBlkIdx r = i.val ∧ cBlkT r = tx2 i.val ∧ cBlkC r = cx2 i.val := by
  have hchk : allFinB (fun a => let r := cRankX2 a
    decide (r < 50) && (cBlkTag r == 2) && (cBlkIdx r == a) &&
    (cBlkT r == tx2 a) && (cBlkC r == cx2 a)) 15 = true := rfl
  have h := allFinB_spec _ 15 hchk i.val i.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private lemma hRkY2 (j : Fin 15) :
    let r := cRankY2 j.val
    r < 50 ∧ cBlkTag r = 3 ∧ cBlkIdx r = j.val ∧ cBlkT r = ty2 j.val ∧ cBlkC r = cy2 j.val := by
  have hchk : allFinB (fun a => let r := cRankY2 a
    decide (r < 50) && (cBlkTag r == 3) && (cBlkIdx r == a) &&
    (cBlkT r == ty2 a) && (cBlkC r == cy2 a)) 15 = true := rfl
  have h := allFinB_spec _ 15 hchk j.val j.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private lemma hBlkStep (r : ℕ) (hr : r + 1 < 50) :
    1 ≤ cBlkT (r + 1) - cBlkT r - 205 ∧
    1 ≤ (cBlkT (r + 1) - cBlkT r) * 71 + (cBlkC (r + 1) - cBlkC r) - (14555 + 70) := by
  have hchk : allFinB (fun a =>
    decide (1 ≤ cBlkT (a + 1) - cBlkT a - 205) &&
    decide (1 ≤ (cBlkT (a + 1) - cBlkT a) * 71 + (cBlkC (a + 1) - cBlkC a) - (14555 + 70))) 49 = true := rfl
  have h := allFinB_spec _ 49 hchk r (by omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

private lemma hSumT :
    (∑ i : Fin 10, tx1 i.val) + (∑ j : Fin 10, ty1 j.val) +
    (∑ i : Fin 15, tx2 i.val) + (∑ j : Fin 15, ty2 j.val) = 271830 := by
  rw [sum_fin_eq_sumFinZ tx1, sum_fin_eq_sumFinZ ty1, sum_fin_eq_sumFinZ tx2, sum_fin_eq_sumFinZ ty2]; rfl

private lemma hSumC :
    (∑ i : Fin 10, cx1 i.val) + (∑ j : Fin 10, cy1 j.val) +
    (∑ i : Fin 15, cx2 i.val) + (∑ j : Fin 15, cy2 j.val) = -504 := by
  rw [sum_fin_eq_sumFinZ cx1, sum_fin_eq_sumFinZ cy1, sum_fin_eq_sumFinZ cx2, sum_fin_eq_sumFinZ cy2]; rfl

/-! ### Part 6: Concrete Balanced Family Construction & Formal Proof for ALL `s : ℕ` -/

private def famT (s : ℕ) : ℕ := s + 1
private def famM (s : ℕ) : ℕ := 205 * famT s
private def famK (s : ℕ) : ℕ := 14555 * famT s

private lemma fam_arith (s : ℕ) :
    0 < famK s ∧ famK s = 71 * famM s ∧ (famM s : ℤ) = 205 * ((s : ℤ) + 1) := by
  unfold famK famM famT
  refine ⟨by omega, by omega, by push_cast; ring⟩

private abbrev LType (k : ℕ) := (Fin 10 × Fin k) ⊕ (Fin 15 × Fin k)
private abbrev RType (k : ℕ) := (Fin 10 × Fin k) ⊕ (Fin 15 × Fin k)
private abbrev VType (k : ℕ) := LType k ⊕ RType k

private def sideL {k : ℕ} : LType k → Bool
  | .inl _ => false
  | .inr _ => true

private def sideR {k : ℕ} : RType k → Bool
  | .inl _ => false
  | .inr _ => true

private def famHL (k : ℕ) : SimpleGraph (LType k) where
  Adj
    | .inl (i, x), .inr (j, y) => x = y ∧ ceHL i.val j.val = true
    | .inr (j, y), .inl (i, x) => x = y ∧ ceHL i.val j.val = true
    | _, _ => False
  symm := ⟨by rintro (⟨i,x⟩|⟨j,y⟩) (⟨i',x'⟩|⟨j',y'⟩) h <;> exact h⟩
  loopless := ⟨by rintro (⟨i,x⟩|⟨j,y⟩) h <;> exact h⟩

private def famHR (k : ℕ) : SimpleGraph (RType k) where
  Adj
    | .inl (i, x), .inr (j, y) => x = y ∧ ceHR i.val j.val = true
    | .inr (j, y), .inl (i, x) => x = y ∧ ceHR i.val j.val = true
    | _, _ => False
  symm := ⟨by rintro (⟨i,x⟩|⟨j,y⟩) (⟨i',x'⟩|⟨j',y'⟩) h <;> exact h⟩
  loopless := ⟨by rintro (⟨i,x⟩|⟨j,y⟩) h <;> exact h⟩

private instance instDecFamHL (k : ℕ) : DecidableRel (famHL k).Adj
  | .inl (i, x), .inr (j, y) => inferInstanceAs (Decidable (x = y ∧ ceHL i.val j.val = true))
  | .inr (j, y), .inl (i, x) => inferInstanceAs (Decidable (x = y ∧ ceHL i.val j.val = true))
  | .inl _, .inl _ => isFalse id
  | .inr _, .inr _ => isFalse id

private instance instDecFamHR (k : ℕ) : DecidableRel (famHR k).Adj
  | .inl (i, x), .inr (j, y) => inferInstanceAs (Decidable (x = y ∧ ceHR i.val j.val = true))
  | .inr (j, y), .inl (i, x) => inferInstanceAs (Decidable (x = y ∧ ceHR i.val j.val = true))
  | .inl _, .inl _ => isFalse id
  | .inr _, .inr _ => isFalse id

private def seq1 (s i j : ℕ) (x : Fin (famK s)) : ℤ :=
  let v := if cisRow1 i j = true then cV1 i j else cU1 i j
  let e := if cisRow1 i j = true then cE1 i j else cF1 i j
  cN1 i j * 71 * (famT s : ℤ) + cDel1 i j + aVal (famM s) 71 x.val * v + bVal 71 35 x.val * e

private def seq2 (s i j : ℕ) (x : Fin (famK s)) : ℤ :=
  let v := if cisRow2 i j = true then cV2 i j else cU2 i j
  let e := if cisRow2 i j = true then cE2 i j else cF2 i j
  cN2 i j * 71 * (famT s : ℤ) + cDel2 i j + aVal (famM s) 71 x.val * v + bVal 71 35 x.val * e

private abbrev cell1 (s i j : ℕ) (x y : Fin (famK s)) : Bool :=
  if cisRow1 i j = true then rsMatZ (seq1 s i j) x y else rsMatZ (seq1 s i j) y x

private abbrev cell2 (s i j : ℕ) (x y : Fin (famK s)) : Bool :=
  if cisRow2 i j = true then rsMatZ (seq2 s i j) x y else rsMatZ (seq2 s i j) y x

private abbrev famMMat (s : ℕ) : LType (famK s) → RType (famK s) → Bool
  | .inl (i, x), .inl (j, y) => cell1 s i.val j.val x y
  | .inr (i, x), .inr (j, y) => cell2 s i.val j.val x y
  | _, _ => false

private abbrev famRawGraph (s : ℕ) : SimpleGraph (VType (famK s)) :=
  zeroOverlapGraph (famHL (famK s)) (famHR (famK s)) (famMMat s)

private lemma fam_card_L (k : ℕ) : Fintype.card (LType k) = 25 * k := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

private lemma fam_card_R (k : ℕ) : Fintype.card (RType k) = 25 * k := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

private lemma fam_card_V (k : ℕ) : Fintype.card (VType k) = 50 * k := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

private lemma fam_bipL (k : ℕ) (u u' : LType k) (h : (famHL k).Adj u u') : sideL u ≠ sideL u' := by
  rcases u with ⟨i,x⟩|⟨j,y⟩ <;> rcases u' with ⟨i',x'⟩|⟨j',y'⟩ <;> simp_all [famHL, sideL]

private lemma fam_bipR (k : ℕ) (v v' : RType k) (h : (famHR k).Adj v v') : sideR v ≠ sideR v' := by
  rcases v with ⟨i,x⟩|⟨j,y⟩ <;> rcases v' with ⟨i',x'⟩|⟨j',y'⟩ <;> simp_all [famHR, sideR]

private lemma fam_zo (s : ℕ) (u : LType (famK s)) (v : RType (famK s)) (h : famMMat s u v = true) :
    sideL u = sideR v := by
  rcases u with ⟨i,x⟩|⟨j,y⟩ <;> rcases v with ⟨i',x'⟩|⟨j',y'⟩ <;> simp_all [famMMat, sideL, sideR]

private lemma deg_eq_sum_ite {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : G.degree v = ∑ w : V, if G.Adj v w then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
  congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]

private lemma famHL_deg_inl (k : ℕ) (i : Fin 10) (x : Fin k) :
    (famHL k).degree (.inl (i, x)) = cdX1 i.val := by
  rw [deg_eq_sum_ite, Fintype.sum_sum_type]
  have h0 : (∑ p : Fin 10 × Fin k, if (famHL k).Adj (.inl (i, x)) (.inl p) then 1 else 0) = 0 :=
    Finset.sum_eq_zero (fun _ _ => ite_eq_right_iff.mpr False.elim)
  rw [h0, zero_add, Fintype.sum_prod_type]
  have h1 : ∀ j : Fin 15, (∑ y : Fin k, if (famHL k).Adj (.inl (i, x)) (.inr (j, y)) then 1 else 0) =
      if ceHL i.val j.val = true then 1 else 0 := fun j => by
    change (∑ y : Fin k, if x = y ∧ ceHL i.val j.val = true then 1 else 0) = _
    cases ceHL i.val j.val <;> simp
  simp_rw [h1]; exact hHL_d1 i

private lemma famHL_deg_inr (k : ℕ) (j : Fin 15) (x : Fin k) :
    (famHL k).degree (.inr (j, x)) = cdX2 j.val := by
  rw [deg_eq_sum_ite, Fintype.sum_sum_type]
  have h0 : (∑ p : Fin 15 × Fin k, if (famHL k).Adj (.inr (j, x)) (.inr p) then 1 else 0) = 0 :=
    Finset.sum_eq_zero (fun _ _ => ite_eq_right_iff.mpr False.elim)
  rw [h0, add_zero, Fintype.sum_prod_type]
  have h1 : ∀ i : Fin 10, (∑ y : Fin k, if (famHL k).Adj (.inr (j, x)) (.inl (i, y)) then 1 else 0) =
      if ceHL i.val j.val = true then 1 else 0 := fun i => by
    change (∑ y : Fin k, if y = x ∧ ceHL i.val j.val = true then 1 else 0) = _
    cases ceHL i.val j.val <;> simp
  simp_rw [h1]; exact hHL_d2 j

private lemma famHR_deg_inl (k : ℕ) (i : Fin 10) (x : Fin k) :
    (famHR k).degree (.inl (i, x)) = cdY1 i.val := by
  rw [deg_eq_sum_ite, Fintype.sum_sum_type]
  have h0 : (∑ p : Fin 10 × Fin k, if (famHR k).Adj (.inl (i, x)) (.inl p) then 1 else 0) = 0 :=
    Finset.sum_eq_zero (fun _ _ => ite_eq_right_iff.mpr False.elim)
  rw [h0, zero_add, Fintype.sum_prod_type]
  have h1 : ∀ j : Fin 15, (∑ y : Fin k, if (famHR k).Adj (.inl (i, x)) (.inr (j, y)) then 1 else 0) =
      if ceHR i.val j.val = true then 1 else 0 := fun j => by
    change (∑ y : Fin k, if x = y ∧ ceHR i.val j.val = true then 1 else 0) = _
    cases ceHR i.val j.val <;> simp
  simp_rw [h1]; exact hHR_d1 i

private lemma famHR_deg_inr (k : ℕ) (j : Fin 15) (x : Fin k) :
    (famHR k).degree (.inr (j, x)) = cdY2 j.val := by
  rw [deg_eq_sum_ite, Fintype.sum_sum_type]
  have h0 : (∑ p : Fin 15 × Fin k, if (famHR k).Adj (.inr (j, x)) (.inr p) then 1 else 0) = 0 :=
    Finset.sum_eq_zero (fun _ _ => ite_eq_right_iff.mpr False.elim)
  rw [h0, add_zero, Fintype.sum_prod_type]
  have h1 : ∀ i : Fin 10, (∑ y : Fin k, if (famHR k).Adj (.inr (j, x)) (.inl (i, y)) then 1 else 0) =
      if ceHR i.val j.val = true then 1 else 0 := fun i => by
    change (∑ y : Fin k, if y = x ∧ ceHR i.val j.val = true then 1 else 0) = _
    cases ceHR i.val j.val <;> simp
  simp_rw [h1]; exact hHR_d2 j

private lemma famHL_edges (k : ℕ) : (famHL k).edgeFinset.card = 17 * k := by
  have h := (famHL k).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp_rw [famHL_deg_inl, famHL_deg_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm k, ← Finset.sum_mul, hSum_dX1, hSum_dX2] at h
  omega

private lemma famHR_edges (k : ℕ) : (famHR k).edgeFinset.card = 17 * k := by
  have h := (famHR k).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp_rw [famHR_deg_inl, famHR_deg_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm k, ← Finset.sum_mul, hSum_dY1, hSum_dY2] at h
  omega

private lemma cell1_sums (s : ℕ) (i j : Fin 10) :
    (∀ x : Fin (famK s), (∑ y : Fin (famK s), if cell1 s i.val j.val x y = true then (1 : ℤ) else 0) =
      if cisRow1 i.val j.val = true then seq1 s i.val j.val x else cN1 i.val j.val * 71 * famT s + cDel1 i.val j.val) ∧
    (∀ y : Fin (famK s), (∑ x : Fin (famK s), if cell1 s i.val j.val x y = true then (1 : ℤ) else 0) =
      if cisRow1 i.val j.val = true then cN1 i.val j.val * 71 * famT s + cDel1 i.val j.val else seq1 s i.val j.val y) := by
  have ⟨hk0, hk, hMZ⟩ := fam_arith s
  have ⟨s1, s2, b1, b2⟩ := hB1_cell i j
  have htZ : (famT s : ℤ) = (s : ℤ) + 1 := by unfold famT; push_cast; ring
  have hkZ : (famK s : ℤ) = 205 * 71 * ((s : ℤ) + 1) := by unfold famK famT; push_cast; ring
  have hseqB : ∀ x : Fin (famK s), 0 ≤ seq1 s i.val j.val x ∧ seq1 s i.val j.val x ≤ famK s := by
    intro x
    have ⟨ha1, ha2, hb1, hb2⟩ := ab_bounds (h := 35) rfl hk x.isLt
    rw [hMZ] at ha1 ha2
    have hc := cell_val_bounds (Int.natCast_nonneg s) s1 s2 b1 b2 ha1 ha2 hb1 hb2
    unfold seq1; rw [htZ, hkZ]; exact hc
  have hseqSum : (∑ x : Fin (famK s), seq1 s i.val j.val x) =
      (cN1 i.val j.val * 71 * famT s + cDel1 i.val j.val) * (famK s : ℤ) := by
    unfold seq1
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, sum_aVal_zero (h := 35) rfl hk,
      sum_bVal_zero (h := 35) rfl hk, zero_mul, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  cases hr : cisRow1 i.val j.val
  · constructor
    · intro x; simp only [cell1, hr, Bool.false_eq_true, ↓reduceIte]; exact rsMatZ_col_sum hk0 _ hseqB hseqSum x
    · intro y; simp only [cell1, hr, Bool.false_eq_true, ↓reduceIte]; exact rsMatZ_row_sum hk0 _ hseqB y
  · constructor
    · intro x; simp only [cell1, hr, ↓reduceIte]; exact rsMatZ_row_sum hk0 _ hseqB x
    · intro y; simp only [cell1, hr, ↓reduceIte]; exact rsMatZ_col_sum hk0 _ hseqB hseqSum y

private lemma cell2_sums (s : ℕ) (i j : Fin 15) :
    (∀ x : Fin (famK s), (∑ y : Fin (famK s), if cell2 s i.val j.val x y = true then (1 : ℤ) else 0) =
      if cisRow2 i.val j.val = true then seq2 s i.val j.val x else cN2 i.val j.val * 71 * famT s + cDel2 i.val j.val) ∧
    (∀ y : Fin (famK s), (∑ x : Fin (famK s), if cell2 s i.val j.val x y = true then (1 : ℤ) else 0) =
      if cisRow2 i.val j.val = true then cN2 i.val j.val * 71 * famT s + cDel2 i.val j.val else seq2 s i.val j.val y) := by
  have ⟨hk0, hk, hMZ⟩ := fam_arith s
  have ⟨s1, s2, b1, b2⟩ := hB2_cell i j
  have htZ : (famT s : ℤ) = (s : ℤ) + 1 := by unfold famT; push_cast; ring
  have hkZ : (famK s : ℤ) = 205 * 71 * ((s : ℤ) + 1) := by unfold famK famT; push_cast; ring
  have hseqB : ∀ x : Fin (famK s), 0 ≤ seq2 s i.val j.val x ∧ seq2 s i.val j.val x ≤ famK s := by
    intro x
    have ⟨ha1, ha2, hb1, hb2⟩ := ab_bounds (h := 35) rfl hk x.isLt
    rw [hMZ] at ha1 ha2
    have hc := cell_val_bounds (Int.natCast_nonneg s) s1 s2 b1 b2 ha1 ha2 hb1 hb2
    unfold seq2; rw [htZ, hkZ]; exact hc
  have hseqSum : (∑ x : Fin (famK s), seq2 s i.val j.val x) =
      (cN2 i.val j.val * 71 * famT s + cDel2 i.val j.val) * (famK s : ℤ) := by
    unfold seq2
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, sum_aVal_zero (h := 35) rfl hk,
      sum_bVal_zero (h := 35) rfl hk, zero_mul, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  cases hr : cisRow2 i.val j.val
  · constructor
    · intro x; simp only [cell2, hr, Bool.false_eq_true, ↓reduceIte]; exact rsMatZ_col_sum hk0 _ hseqB hseqSum x
    · intro y; simp only [cell2, hr, Bool.false_eq_true, ↓reduceIte]; exact rsMatZ_row_sum hk0 _ hseqB y
  · constructor
    · intro x; simp only [cell2, hr, ↓reduceIte]; exact rsMatZ_row_sum hk0 _ hseqB x
    · intro y; simp only [cell2, hr, ↓reduceIte]; exact rsMatZ_col_sum hk0 _ hseqB hseqSum y

private lemma famM_row_X1 (s : ℕ) (i : Fin 10) (x : Fin (famK s)) :
    (∑ v : RType (famK s), if famMMat s (.inl (i, x)) v = true then (1 : ℤ) else 0) =
      (6 : ℤ) * famK s + cdX1 i.val ∧
    (∑ v : RType (famK s), if famMMat s (.inl (i, x)) v = true then ((famHR (famK s)).degree v : ℤ) else 0) =
      (∑ j : Fin 10, cN1 i.val j.val * (cdY1 j.val : ℤ)) * 71 * famT s +
      (∑ j : Fin 10, cDel1 i.val j.val * (cdY1 j.val : ℤ)) + psiVal (famM s) 71 35 x.val := by
  have hrew : ∀ w : Fin 10 → ℤ,
      (∑ j : Fin 10, ∑ y : Fin (famK s), if cell1 s i.val j.val x y = true then w j else 0) =
      (∑ j : Fin 10, cN1 i.val j.val * w j) * 71 * famT s +
      (∑ j : Fin 10, cDel1 i.val j.val * w j) +
      aVal (famM s) 71 x.val * (∑ j : Fin 10, if cisRow1 i.val j.val = true then w j * cV1 i.val j.val else 0) +
      bVal 71 35 x.val * (∑ j : Fin 10, if cisRow1 i.val j.val = true then w j * cE1 i.val j.val else 0) := by
    intro w
    have h1 : ∀ j : Fin 10, (∑ y : Fin (famK s), if cell1 s i.val j.val x y = true then w j else 0) =
        w j * (∑ y : Fin (famK s), if cell1 s i.val j.val x y = true then (1 : ℤ) else 0) := fun j => by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
    simp_rw [h1, (cell1_sums s i _).1 x, seq1]
    have h2 : ∀ j : Fin 10,
        w j * (if cisRow1 i.val j.val = true then
          cN1 i.val j.val * 71 * famT s + cDel1 i.val j.val +
          aVal (famM s) 71 x.val * (if cisRow1 i.val j.val = true then cV1 i.val j.val else cU1 i.val j.val) +
          bVal 71 35 x.val * (if cisRow1 i.val j.val = true then cE1 i.val j.val else cF1 i.val j.val)
        else cN1 i.val j.val * 71 * famT s + cDel1 i.val j.val) =
        cN1 i.val j.val * w j * 71 * famT s + cDel1 i.val j.val * w j +
        aVal (famM s) 71 x.val * (if cisRow1 i.val j.val = true then w j * cV1 i.val j.val else 0) +
        bVal 71 35 x.val * (if cisRow1 i.val j.val = true then w j * cE1 i.val j.val else 0) := fun j => by
      cases cisRow1 i.val j.val <;> simp <;> ring
    simp_rw [h2, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  constructor
  · rw [Fintype.sum_sum_type]
    simp only [famMMat, Bool.false_eq_true, ite_false, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_prod_type]
    have hr1 := hrew (fun _ => 1); simp only [mul_one, one_mul, hB1_rN i, hB1_rD i, hB1_rV i, hB1_rE i] at hr1
    rw [hr1]; unfold famK; push_cast; ring
  · rw [Fintype.sum_sum_type]
    simp only [famMMat, Bool.false_eq_true, ite_false, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_prod_type]; simp_rw [famHR_deg_inl]
    rw [hrew (fun j => (cdY1 j.val : ℤ)), hB1_rdV i, hB1_rdE i]
    unfold psiVal; ring

private lemma famM_col_Y1 (s : ℕ) (j : Fin 10) (y : Fin (famK s)) :
    (∑ u : LType (famK s), if famMMat s u (.inl (j, y)) = true then (1 : ℤ) else 0) =
      (6 : ℤ) * famK s + cdY1 j.val ∧
    (∑ u : LType (famK s), if famMMat s u (.inl (j, y)) = true then ((famHL (famK s)).degree u : ℤ) else 0) =
      (∑ i : Fin 10, cN1 i.val j.val * (cdX1 i.val : ℤ)) * 71 * famT s +
      (∑ i : Fin 10, cDel1 i.val j.val * (cdX1 i.val : ℤ)) + psiVal (famM s) 71 35 y.val := by
  have hrew : ∀ w : Fin 10 → ℤ,
      (∑ i : Fin 10, ∑ x : Fin (famK s), if cell1 s i.val j.val x y = true then w i else 0) =
      (∑ i : Fin 10, cN1 i.val j.val * w i) * 71 * famT s +
      (∑ i : Fin 10, cDel1 i.val j.val * w i) +
      aVal (famM s) 71 y.val * (∑ i : Fin 10, if cisRow1 i.val j.val = true then 0 else w i * cU1 i.val j.val) +
      bVal 71 35 y.val * (∑ i : Fin 10, if cisRow1 i.val j.val = true then 0 else w i * cF1 i.val j.val) := by
    intro w
    have h1 : ∀ i : Fin 10, (∑ x : Fin (famK s), if cell1 s i.val j.val x y = true then w i else 0) =
        w i * (∑ x : Fin (famK s), if cell1 s i.val j.val x y = true then (1 : ℤ) else 0) := fun i => by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; split_ifs <;> ring
    simp_rw [h1, (cell1_sums s _ j).2 y, seq1]
    have h2 : ∀ i : Fin 10,
        w i * (if cisRow1 i.val j.val = true then cN1 i.val j.val * 71 * famT s + cDel1 i.val j.val
        else cN1 i.val j.val * 71 * famT s + cDel1 i.val j.val +
          aVal (famM s) 71 y.val * (if cisRow1 i.val j.val = true then cV1 i.val j.val else cU1 i.val j.val) +
          bVal 71 35 y.val * (if cisRow1 i.val j.val = true then cE1 i.val j.val else cF1 i.val j.val)) =
        cN1 i.val j.val * w i * 71 * famT s + cDel1 i.val j.val * w i +
        aVal (famM s) 71 y.val * (if cisRow1 i.val j.val = true then 0 else w i * cU1 i.val j.val) +
        bVal 71 35 y.val * (if cisRow1 i.val j.val = true then 0 else w i * cF1 i.val j.val) := fun i => by
      cases cisRow1 i.val j.val <;> simp <;> ring
    simp_rw [h2, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  constructor
  · rw [Fintype.sum_sum_type]
    simp only [famMMat, Bool.false_eq_true, ite_false, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_prod_type]
    have hc1 := hrew (fun _ => 1); simp only [mul_one, one_mul, hB1_cN j, hB1_cD j, hB1_cU j, hB1_cF j] at hc1
    rw [hc1]; unfold famK; push_cast; ring
  · rw [Fintype.sum_sum_type]
    simp only [famMMat, Bool.false_eq_true, ite_false, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_prod_type]; simp_rw [famHL_deg_inl]
    rw [hrew (fun i => (cdX1 i.val : ℤ)), hB1_cdU j, hB1_cdF j]
    unfold psiVal; ring

private lemma famM_row_X2 (s : ℕ) (i : Fin 15) (x : Fin (famK s)) :
    (∑ v : RType (famK s), if famMMat s (.inr (i, x)) v = true then (1 : ℤ) else 0) =
      (6 : ℤ) * famK s + cdX2 i.val ∧
    (∑ v : RType (famK s), if famMMat s (.inr (i, x)) v = true then ((famHR (famK s)).degree v : ℤ) else 0) =
      (∑ j : Fin 15, cN2 i.val j.val * (cdY2 j.val : ℤ)) * 71 * famT s +
      (∑ j : Fin 15, cDel2 i.val j.val * (cdY2 j.val : ℤ)) + psiVal (famM s) 71 35 x.val := by
  have hrew : ∀ w : Fin 15 → ℤ,
      (∑ j : Fin 15, ∑ y : Fin (famK s), if cell2 s i.val j.val x y = true then w j else 0) =
      (∑ j : Fin 15, cN2 i.val j.val * w j) * 71 * famT s +
      (∑ j : Fin 15, cDel2 i.val j.val * w j) +
      aVal (famM s) 71 x.val * (∑ j : Fin 15, if cisRow2 i.val j.val = true then w j * cV2 i.val j.val else 0) +
      bVal 71 35 x.val * (∑ j : Fin 15, if cisRow2 i.val j.val = true then w j * cE2 i.val j.val else 0) := by
    intro w
    have h1 : ∀ j : Fin 15, (∑ y : Fin (famK s), if cell2 s i.val j.val x y = true then w j else 0) =
        w j * (∑ y : Fin (famK s), if cell2 s i.val j.val x y = true then (1 : ℤ) else 0) := fun j => by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
    simp_rw [h1, (cell2_sums s i _).1 x, seq2]
    have h2 : ∀ j : Fin 15,
        w j * (if cisRow2 i.val j.val = true then
          cN2 i.val j.val * 71 * famT s + cDel2 i.val j.val +
          aVal (famM s) 71 x.val * (if cisRow2 i.val j.val = true then cV2 i.val j.val else cU2 i.val j.val) +
          bVal 71 35 x.val * (if cisRow2 i.val j.val = true then cE2 i.val j.val else cF2 i.val j.val)
        else cN2 i.val j.val * 71 * famT s + cDel2 i.val j.val) =
        cN2 i.val j.val * w j * 71 * famT s + cDel2 i.val j.val * w j +
        aVal (famM s) 71 x.val * (if cisRow2 i.val j.val = true then w j * cV2 i.val j.val else 0) +
        bVal 71 35 x.val * (if cisRow2 i.val j.val = true then w j * cE2 i.val j.val else 0) := fun j => by
      cases cisRow2 i.val j.val <;> simp <;> ring
    simp_rw [h2, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  constructor
  · rw [Fintype.sum_sum_type]
    simp only [famMMat, Bool.false_eq_true, ite_false, Finset.sum_const_zero, zero_add]
    rw [Fintype.sum_prod_type]
    have hr1 := hrew (fun _ => 1); simp only [mul_one, one_mul, hB2_rN i, hB2_rD i, hB2_rV i, hB2_rE i] at hr1
    rw [hr1]; unfold famK; push_cast; ring
  · rw [Fintype.sum_sum_type]
    simp only [famMMat, Bool.false_eq_true, ite_false, Finset.sum_const_zero, zero_add]
    rw [Fintype.sum_prod_type]; simp_rw [famHR_deg_inr]
    rw [hrew (fun j => (cdY2 j.val : ℤ)), hB2_rdV i, hB2_rdE i]
    unfold psiVal; ring

private lemma famM_col_Y2 (s : ℕ) (j : Fin 15) (y : Fin (famK s)) :
    (∑ u : LType (famK s), if famMMat s u (.inr (j, y)) = true then (1 : ℤ) else 0) =
      (6 : ℤ) * famK s + cdY2 j.val ∧
    (∑ u : LType (famK s), if famMMat s u (.inr (j, y)) = true then ((famHL (famK s)).degree u : ℤ) else 0) =
      (∑ i : Fin 15, cN2 i.val j.val * (cdX2 i.val : ℤ)) * 71 * famT s +
      (∑ i : Fin 15, cDel2 i.val j.val * (cdX2 i.val : ℤ)) + psiVal (famM s) 71 35 y.val := by
  have hrew : ∀ w : Fin 15 → ℤ,
      (∑ i : Fin 15, ∑ x : Fin (famK s), if cell2 s i.val j.val x y = true then w i else 0) =
      (∑ i : Fin 15, cN2 i.val j.val * w i) * 71 * famT s +
      (∑ i : Fin 15, cDel2 i.val j.val * w i) +
      aVal (famM s) 71 y.val * (∑ i : Fin 15, if cisRow2 i.val j.val = true then 0 else w i * cU2 i.val j.val) +
      bVal 71 35 y.val * (∑ i : Fin 15, if cisRow2 i.val j.val = true then 0 else w i * cF2 i.val j.val) := by
    intro w
    have h1 : ∀ i : Fin 15, (∑ x : Fin (famK s), if cell2 s i.val j.val x y = true then w i else 0) =
        w i * (∑ x : Fin (famK s), if cell2 s i.val j.val x y = true then (1 : ℤ) else 0) := fun i => by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; split_ifs <;> ring
    simp_rw [h1, (cell2_sums s _ j).2 y, seq2]
    have h2 : ∀ i : Fin 15,
        w i * (if cisRow2 i.val j.val = true then cN2 i.val j.val * 71 * famT s + cDel2 i.val j.val
        else cN2 i.val j.val * 71 * famT s + cDel2 i.val j.val +
          aVal (famM s) 71 y.val * (if cisRow2 i.val j.val = true then cV2 i.val j.val else cU2 i.val j.val) +
          bVal 71 35 y.val * (if cisRow2 i.val j.val = true then cE2 i.val j.val else cF2 i.val j.val)) =
        cN2 i.val j.val * w i * 71 * famT s + cDel2 i.val j.val * w i +
        aVal (famM s) 71 y.val * (if cisRow2 i.val j.val = true then 0 else w i * cU2 i.val j.val) +
        bVal 71 35 y.val * (if cisRow2 i.val j.val = true then 0 else w i * cF2 i.val j.val) := fun i => by
      cases cisRow2 i.val j.val <;> simp <;> ring
    simp_rw [h2, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  constructor
  · rw [Fintype.sum_sum_type]
    simp only [famMMat, Bool.false_eq_true, ite_false, Finset.sum_const_zero, zero_add]
    rw [Fintype.sum_prod_type]
    have hc1 := hrew (fun _ => 1); simp only [mul_one, one_mul, hB2_cN j, hB2_cD j, hB2_cU j, hB2_cF j] at hc1
    rw [hc1]; unfold famK; push_cast; ring
  · rw [Fintype.sum_sum_type]
    simp only [famMMat, Bool.false_eq_true, ite_false, Finset.sum_const_zero, zero_add]
    rw [Fintype.sum_prod_type]; simp_rw [famHL_deg_inr]
    rw [hrew (fun i => (cdX2 i.val : ℤ)), hB2_cdU j, hB2_cdF j]
    unfold psiVal; ring

private lemma famRaw_regular (s : ℕ) : (famRawGraph s).IsRegularOfDegree (19 * famK s) := by
  intro w
  suffices h : ((famRawGraph s).degree w : ℤ) = (19 * famK s : ℕ) by omega
  rcases w with (⟨i,x⟩|⟨i,x⟩)|(⟨j,y⟩|⟨j,y⟩)
  · rw [zeroOverlapGraph_degree_inl, famHL_deg_inl, fam_card_R, (famM_row_X1 s i x).1]; push_cast; ring
  · rw [zeroOverlapGraph_degree_inl, famHL_deg_inr, fam_card_R, (famM_row_X2 s i x).1]; push_cast; ring
  · rw [zeroOverlapGraph_degree_inr, famHR_deg_inl, fam_card_L, (famM_col_Y1 s j y).1]; push_cast; ring
  · rw [zeroOverlapGraph_degree_inr, famHR_deg_inr, fam_card_L, (famM_col_Y2 s j y).1]; push_cast; ring

private lemma famRaw_connected (s : ℕ) : (famRawGraph s).Connected := by
  have ⟨hk0, _, _⟩ := fam_arith s
  set x0 : Fin (famK s) := ⟨0, hk0⟩
  set u1 : LType (famK s) := .inl (⟨0, by omega⟩, x0)
  set u2 : LType (famK s) := .inr (⟨0, by omega⟩, x0)
  set v2 : RType (famK s) := .inr (⟨0, by omega⟩, x0)
  have hex : ∃ p : Fin 10 × Fin (famK s), famMMat s u1 (.inl p) = false := by
    by_contra hall; push Not at hall
    have hallT : ∀ p : Fin 10 × Fin (famK s), famMMat s u1 (.inl p) = true := fun p => by
      cases h : famMMat s u1 (.inl p); exact absurd h (hall p); rfl
    have hsum := (famM_row_X1 s ⟨0, by omega⟩ x0).1
    change (∑ v : RType (famK s), if famMMat s u1 v = true then (1 : ℤ) else 0) = _ at hsum
    rw [Fintype.sum_sum_type] at hsum
    have h1 : (∑ p : Fin 10 × Fin (famK s), if famMMat s u1 (.inl p) = true then (1 : ℤ) else 0) =
        (10 : ℤ) * famK s := by
      simp only [hallT, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, mul_one]; push_cast; ring
    have h2 : (∑ p : Fin 15 × Fin (famK s), if famMMat s u1 (.inr p) = true then (1 : ℤ) else 0) = 0 := by
      simp [u1, famMMat]
    rw [h1, h2] at hsum
    have hd0 : cdX1 0 = 0 := rfl
    have hkb : 14555 ≤ famK s := by unfold famK famT; omega
    dsimp only at hsum; rw [hd0] at hsum; omega
  rcases hex with ⟨p, hp⟩
  exact zeroOverlapGraph_connected _ _ (famMMat s) sideL sideR (fam_zo s)
    u1 u2 (.inl p) v2 rfl rfl rfl rfl hp

private lemma famRaw_td_exact (s : ℕ) :
    (∀ (i : Fin 10) (x : Fin (famK s)),
      (triangleDegree (famRawGraph s) (.inl (.inl (i, x))) : ℤ) =
        tx1 i.val * 71 * famT s + cx1 i.val - psiVal (famM s) 71 35 x.val) ∧
    (∀ (j : Fin 10) (y : Fin (famK s)),
      (triangleDegree (famRawGraph s) (.inr (.inl (j, y))) : ℤ) =
        ty1 j.val * 71 * famT s + cy1 j.val - psiVal (famM s) 71 35 y.val) ∧
    (∀ (i : Fin 15) (x : Fin (famK s)),
      (triangleDegree (famRawGraph s) (.inl (.inr (i, x))) : ℤ) =
        tx2 i.val * 71 * famT s + cx2 i.val - psiVal (famM s) 71 35 x.val) ∧
    (∀ (j : Fin 15) (y : Fin (famK s)),
      (triangleDegree (famRawGraph s) (.inr (.inr (j, y))) : ℤ) =
        ty2 j.val * 71 * famT s + cy2 j.val - psiVal (famM s) 71 35 y.val) := by
  have hkZ : (famK s : ℤ) = 205 * 71 * famT s := by unfold famK; push_cast; ring
  have hcastSum : ∀ {n : ℕ} (P : Fin n → Bool) (f : Fin n → ℕ) (t : ℕ),
      (∑ a : Fin n, if P a = true then f a else 0) = t →
      (∑ a : Fin n, if P a = true then (f a : ℤ) else 0) = (t : ℤ) := by
    intro n P f t ht
    have := congrArg (Nat.cast (R := ℤ)) ht; push_cast at this; exact this
  refine ⟨fun i x => ?_, fun j y => ?_, fun i x => ?_, fun j y => ?_⟩
  · rw [zeroOverlapGraph_triangleDegree_inl _ _ _ sideL sideR (fam_bipL _) (fam_bipR _) (fam_zo s)]
    rw [famHR_edges, famHL_deg_inl, fam_card_R, (famM_row_X1 s i x).1, (famM_row_X1 s i x).2]
    have hsig : (∑ u' : LType (famK s), if (famHL (famK s)).Adj (.inl (i, x)) u' then
        ∑ v : RType (famK s), if famMMat s u' v = true then (1 : ℤ) else 0 else 0) =
        (cdX1 i.val : ℤ) * ((6 : ℤ) * famK s) + csigX1 i.val := by
      rw [Fintype.sum_sum_type]
      have h0 : (∑ p : Fin 10 × Fin (famK s), if (famHL (famK s)).Adj (.inl (i, x)) (.inl p) then
          ∑ v : RType (famK s), if famMMat s (.inl p) v = true then (1 : ℤ) else 0 else 0) = 0 :=
        Finset.sum_eq_zero (fun _ _ => ite_eq_right_iff.mpr False.elim)
      rw [h0, zero_add, Fintype.sum_prod_type]
      have h1 : ∀ l : Fin 15,
          (∑ y : Fin (famK s), if (famHL (famK s)).Adj (.inl (i, x)) (.inr (l, y)) then
            ∑ v, if famMMat s (.inr (l, y)) v = true then (1 : ℤ) else 0 else 0) =
          (if ceHL i.val l.val = true then (1 : ℤ) else 0) * ((6 : ℤ) * famK s) +
          (if ceHL i.val l.val = true then (cdX2 l.val : ℤ) else 0) := fun l => by
        simp_rw [(famM_row_X2 s l _).1]
        change (∑ y : Fin (famK s), if x = y ∧ ceHL i.val l.val = true then _ else (0 : ℤ)) = _
        cases ceHL i.val l.val <;> simp
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hd := hcastSum (fun l => ceHL i.val l.val) (fun _ => 1) _ (hHL_d1 i)
      simp only [Nat.cast_one] at hd
      rw [hd, hcastSum (fun l => ceHL i.val l.val) (fun l => cdX2 l.val) _ (hHL_s1 i)]
    rw [hsig]; unfold tx1 cx1
    rw [← sum_fin_eq_sumFinZ (fun b => cN1 i.val b * (cdY1 b : ℤ)),
        ← sum_fin_eq_sumFinZ (fun b => cDel1 i.val b * (cdY1 b : ℤ))]
    push_cast; rw [hkZ]; ring
  · rw [zeroOverlapGraph_triangleDegree_inr _ _ _ sideL sideR (fam_bipL _) (fam_bipR _) (fam_zo s)]
    rw [famHL_edges, famHR_deg_inl, fam_card_L, (famM_col_Y1 s j y).1, (famM_col_Y1 s j y).2]
    have hsig : (∑ v' : RType (famK s), if (famHR (famK s)).Adj (.inl (j, y)) v' then
        ∑ u : LType (famK s), if famMMat s u v' = true then (1 : ℤ) else 0 else 0) =
        (cdY1 j.val : ℤ) * ((6 : ℤ) * famK s) + csigY1 j.val := by
      rw [Fintype.sum_sum_type]
      have h0 : (∑ p : Fin 10 × Fin (famK s), if (famHR (famK s)).Adj (.inl (j, y)) (.inl p) then
          ∑ u : LType (famK s), if famMMat s u (.inl p) = true then (1 : ℤ) else 0 else 0) = 0 :=
        Finset.sum_eq_zero (fun _ _ => ite_eq_right_iff.mpr False.elim)
      rw [h0, zero_add, Fintype.sum_prod_type]
      have h1 : ∀ l : Fin 15,
          (∑ z : Fin (famK s), if (famHR (famK s)).Adj (.inl (j, y)) (.inr (l, z)) then
            ∑ u, if famMMat s u (.inr (l, z)) = true then (1 : ℤ) else 0 else 0) =
          (if ceHR j.val l.val = true then (1 : ℤ) else 0) * ((6 : ℤ) * famK s) +
          (if ceHR j.val l.val = true then (cdY2 l.val : ℤ) else 0) := fun l => by
        simp_rw [(famM_col_Y2 s l _).1]
        change (∑ z : Fin (famK s), if y = z ∧ ceHR j.val l.val = true then _ else (0 : ℤ)) = _
        cases ceHR j.val l.val <;> simp
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hd := hcastSum (fun l => ceHR j.val l.val) (fun _ => 1) _ (hHR_d1 j)
      simp only [Nat.cast_one] at hd
      rw [hd, hcastSum (fun l => ceHR j.val l.val) (fun l => cdY2 l.val) _ (hHR_s1 j)]
    rw [hsig]; unfold ty1 cy1
    rw [← sum_fin_eq_sumFinZ (fun a => cN1 a j.val * (cdX1 a : ℤ)),
        ← sum_fin_eq_sumFinZ (fun a => cDel1 a j.val * (cdX1 a : ℤ))]
    push_cast; rw [hkZ]; ring
  · rw [zeroOverlapGraph_triangleDegree_inl _ _ _ sideL sideR (fam_bipL _) (fam_bipR _) (fam_zo s)]
    rw [famHR_edges, famHL_deg_inr, fam_card_R, (famM_row_X2 s i x).1, (famM_row_X2 s i x).2]
    have hsig : (∑ u' : LType (famK s), if (famHL (famK s)).Adj (.inr (i, x)) u' then
        ∑ v : RType (famK s), if famMMat s u' v = true then (1 : ℤ) else 0 else 0) =
        (cdX2 i.val : ℤ) * ((6 : ℤ) * famK s) + csigX2 i.val := by
      rw [Fintype.sum_sum_type]
      have h0 : (∑ p : Fin 15 × Fin (famK s), if (famHL (famK s)).Adj (.inr (i, x)) (.inr p) then
          ∑ v : RType (famK s), if famMMat s (.inr p) v = true then (1 : ℤ) else 0 else 0) = 0 :=
        Finset.sum_eq_zero (fun _ _ => ite_eq_right_iff.mpr False.elim)
      rw [h0, add_zero, Fintype.sum_prod_type]
      have h1 : ∀ l : Fin 10,
          (∑ y : Fin (famK s), if (famHL (famK s)).Adj (.inr (i, x)) (.inl (l, y)) then
            ∑ v, if famMMat s (.inl (l, y)) v = true then (1 : ℤ) else 0 else 0) =
          (if ceHL l.val i.val = true then (1 : ℤ) else 0) * ((6 : ℤ) * famK s) +
          (if ceHL l.val i.val = true then (cdX1 l.val : ℤ) else 0) := fun l => by
        simp_rw [(famM_row_X1 s l _).1]
        change (∑ y : Fin (famK s), if y = x ∧ ceHL l.val i.val = true then _ else (0 : ℤ)) = _
        cases ceHL l.val i.val <;> simp
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hd := hcastSum (fun l => ceHL l.val i.val) (fun _ => 1) _ (hHL_d2 i)
      simp only [Nat.cast_one] at hd
      rw [hd, hcastSum (fun l => ceHL l.val i.val) (fun l => cdX1 l.val) _ (hHL_s2 i)]
    rw [hsig]; unfold tx2 cx2
    rw [← sum_fin_eq_sumFinZ (fun b => cN2 i.val b * (cdY2 b : ℤ)),
        ← sum_fin_eq_sumFinZ (fun b => cDel2 i.val b * (cdY2 b : ℤ))]
    push_cast; rw [hkZ]; ring
  · rw [zeroOverlapGraph_triangleDegree_inr _ _ _ sideL sideR (fam_bipL _) (fam_bipR _) (fam_zo s)]
    rw [famHL_edges, famHR_deg_inr, fam_card_L, (famM_col_Y2 s j y).1, (famM_col_Y2 s j y).2]
    have hsig : (∑ v' : RType (famK s), if (famHR (famK s)).Adj (.inr (j, y)) v' then
        ∑ u : LType (famK s), if famMMat s u v' = true then (1 : ℤ) else 0 else 0) =
        (cdY2 j.val : ℤ) * ((6 : ℤ) * famK s) + csigY2 j.val := by
      rw [Fintype.sum_sum_type]
      have h0 : (∑ p : Fin 15 × Fin (famK s), if (famHR (famK s)).Adj (.inr (j, y)) (.inr p) then
          ∑ u : LType (famK s), if famMMat s u (.inr p) = true then (1 : ℤ) else 0 else 0) = 0 :=
        Finset.sum_eq_zero (fun _ _ => ite_eq_right_iff.mpr False.elim)
      rw [h0, add_zero, Fintype.sum_prod_type]
      have h1 : ∀ l : Fin 10,
          (∑ z : Fin (famK s), if (famHR (famK s)).Adj (.inr (j, y)) (.inl (l, z)) then
            ∑ u, if famMMat s u (.inl (l, z)) = true then (1 : ℤ) else 0 else 0) =
          (if ceHR l.val j.val = true then (1 : ℤ) else 0) * ((6 : ℤ) * famK s) +
          (if ceHR l.val j.val = true then (cdY1 l.val : ℤ) else 0) := fun l => by
        simp_rw [(famM_col_Y1 s l _).1]
        change (∑ z : Fin (famK s), if z = y ∧ ceHR l.val j.val = true then _ else (0 : ℤ)) = _
        cases ceHR l.val j.val <;> simp
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hd := hcastSum (fun l => ceHR l.val j.val) (fun _ => 1) _ (hHR_d2 j)
      simp only [Nat.cast_one] at hd
      rw [hd, hcastSum (fun l => ceHR l.val j.val) (fun l => cdY1 l.val) _ (hHR_s2 j)]
    rw [hsig]; unfold ty2 cy2
    rw [← sum_fin_eq_sumFinZ (fun a => cN2 a j.val * (cdX2 a : ℤ)),
        ← sum_fin_eq_sumFinZ (fun a => cDel2 a j.val * (cdX2 a : ℤ))]
    push_cast; rw [hkZ]; ring

private def blkOf {k : ℕ} : VType k → ℕ
  | .inl (.inl (i, _)) => cRankX1 i.val
  | .inl (.inr (i, _)) => cRankX2 i.val
  | .inr (.inl (j, _)) => cRankY1 j.val
  | .inr (.inr (j, _)) => cRankY2 j.val

private def blkLo2 (s r : ℕ) : ℤ :=
  2 * (cBlkT r * 71 * (famT s : ℤ) + cBlkC r) - ((famK s : ℤ) + 70)

private def blkHi2 (s r : ℕ) : ℤ :=
  2 * (cBlkT r * 71 * (famT s : ℤ) + cBlkC r) + ((famK s : ℤ) + 70)

private lemma famRaw_k3Irregular (s : ℕ) : IsK3Irregular (famRawGraph s) := by
  have ⟨_, hk, _⟩ := fam_arith s
  have htd := famRaw_td_exact s
  have hstep : ∀ r, r + 1 < 50 → blkHi2 s r < blkLo2 s (r + 1) := by
    intro r hr
    have ⟨hsl, h0⟩ := hBlkStep r hr
    have htZ : (famT s : ℤ) = (s : ℤ) + 1 := by unfold famT; push_cast; ring
    have hkZ : (famK s : ℤ) = 14555 * ((s : ℤ) + 1) := by unfold famK famT; push_cast; ring
    have hg : 0 ≤ (s : ℤ) * ((cBlkT (r + 1) - cBlkT r - 205) * 71) :=
      mul_nonneg (Int.natCast_nonneg s) (by linarith)
    unfold blkHi2 blkLo2; rw [htZ, hkZ]
    linarith
  have hsep : ∀ r1 r2, r1 < r2 → r2 < 50 → blkHi2 s r1 < blkLo2 s r2 := by
    intro r1 r2 hlt h2
    have hloHi : ∀ r, blkLo2 s r ≤ blkHi2 s r := fun r => by
      unfold blkLo2 blkHi2; omega
    have hind : ∀ d, r1 + d + 1 < 50 → blkHi2 s r1 < blkLo2 s (r1 + d + 1) := by
      intro d; induction d with
      | zero => exact hstep r1
      | succ d' ih => intro h; exact lt_trans (lt_of_lt_of_le (ih (by omega)) (hloHi _)) (hstep _ h)
    have := hind (r2 - r1 - 1) (by omega)
    rwa [show r1 + (r2 - r1 - 1) + 1 = r2 by omega] at this
  have hbound : ∀ w : VType (famK s),
      blkOf w < 50 ∧
      blkLo2 s (blkOf w) ≤ 2 * (triangleDegree (famRawGraph s) w : ℤ) ∧
      2 * (triangleDegree (famRawGraph s) w : ℤ) ≤ blkHi2 s (blkOf w) := by
    intro w
    rcases w with (⟨i,x⟩|⟨i,x⟩)|(⟨j,y⟩|⟨j,y⟩)
    · have ⟨h1, _, _, h4, h5⟩ := hRkX1 i
      have ⟨hp1, hp2⟩ := psiVal_bounds (W := 71) (h := 35) rfl hk x.isLt
      simp only [blkOf, blkLo2, blkHi2, htd.1 i x, h4, h5]
      exact ⟨h1, by omega, by omega⟩
    · have ⟨h1, _, _, h4, h5⟩ := hRkX2 i
      have ⟨hp1, hp2⟩ := psiVal_bounds (W := 71) (h := 35) rfl hk x.isLt
      simp only [blkOf, blkLo2, blkHi2, htd.2.2.1 i x, h4, h5]
      exact ⟨h1, by omega, by omega⟩
    · have ⟨h1, _, _, h4, h5⟩ := hRkY1 j
      have ⟨hp1, hp2⟩ := psiVal_bounds (W := 71) (h := 35) rfl hk y.isLt
      simp only [blkOf, blkLo2, blkHi2, htd.2.1 j y, h4, h5]
      exact ⟨h1, by omega, by omega⟩
    · have ⟨h1, _, _, h4, h5⟩ := hRkY2 j
      have ⟨hp1, hp2⟩ := psiVal_bounds (W := 71) (h := 35) rfl hk y.isLt
      simp only [blkOf, blkLo2, blkHi2, htd.2.2.2 j y, h4, h5]
      exact ⟨h1, by omega, by omega⟩
  have hid : ∀ w : VType (famK s),
      match w with
      | .inl (.inl (i, _)) => cBlkTag (blkOf w) = 0 ∧ cBlkIdx (blkOf w) = i.val
      | .inr (.inl (j, _)) => cBlkTag (blkOf w) = 1 ∧ cBlkIdx (blkOf w) = j.val
      | .inl (.inr (i, _)) => cBlkTag (blkOf w) = 2 ∧ cBlkIdx (blkOf w) = i.val
      | .inr (.inr (j, _)) => cBlkTag (blkOf w) = 3 ∧ cBlkIdx (blkOf w) = j.val := by
    rintro ((⟨i,_⟩|⟨i,_⟩)|(⟨j,_⟩|⟨j,_⟩))
    · have h := hRkX1 i; exact ⟨h.2.1, h.2.2.1⟩
    · have h := hRkX2 i; exact ⟨h.2.1, h.2.2.1⟩
    · have h := hRkY1 j; exact ⟨h.2.1, h.2.2.1⟩
    · have h := hRkY2 j; exact ⟨h.2.1, h.2.2.1⟩
  intro u v heq
  have heqZ : (triangleDegree (famRawGraph s) u : ℤ) = triangleDegree (famRawGraph s) v := congrArg Nat.cast heq
  have ⟨huN, huL, huH⟩ := hbound u
  have ⟨hvN, hvL, hvH⟩ := hbound v
  have hbeq : blkOf u = blkOf v := by
    rcases lt_trichotomy (blkOf u) (blkOf v) with hlt | h | hgt
    · have := hsep _ _ hlt hvN; omega
    · exact h
    · have := hsep _ _ hgt huN; omega
  have hiu := hid u; have hiv := hid v; rw [hbeq] at hiu
  rcases u with (⟨i1,x1⟩|⟨i1,x1⟩)|(⟨j1,y1⟩|⟨j1,y1⟩) <;>
  rcases v with (⟨i2,x2⟩|⟨i2,x2⟩)|(⟨j2,y2⟩|⟨j2,y2⟩) <;>
  try (exfalso; omega)
  · have : i1 = i2 := Fin.ext (by omega); subst this
    rw [htd.1 i1 x1, htd.1 i1 x2] at heqZ
    have hpsi : psiVal (famM s) 71 35 x1.val = psiVal (famM s) 71 35 x2.val := by linarith
    exact congrArg (fun x => Sum.inl (Sum.inl (i1, x))) (Fin.ext (psiVal_inj (h := 35) rfl hk x1.isLt x2.isLt hpsi))
  · have : i1 = i2 := Fin.ext (by omega); subst this
    rw [htd.2.2.1 i1 x1, htd.2.2.1 i1 x2] at heqZ
    have hpsi : psiVal (famM s) 71 35 x1.val = psiVal (famM s) 71 35 x2.val := by linarith
    exact congrArg (fun x => Sum.inl (Sum.inr (i1, x))) (Fin.ext (psiVal_inj (h := 35) rfl hk x1.isLt x2.isLt hpsi))
  · have : j1 = j2 := Fin.ext (by omega); subst this
    rw [htd.2.1 j1 y1, htd.2.1 j1 y2] at heqZ
    have hpsi : psiVal (famM s) 71 35 y1.val = psiVal (famM s) 71 35 y2.val := by linarith
    exact congrArg (fun y => Sum.inr (Sum.inl (j1, y))) (Fin.ext (psiVal_inj (h := 35) rfl hk y1.isLt y2.isLt hpsi))
  · have : j1 = j2 := Fin.ext (by omega); subst this
    rw [htd.2.2.2 j1 y1, htd.2.2.2 j1 y2] at heqZ
    have hpsi : psiVal (famM s) 71 35 y1.val = psiVal (famM s) 71 35 y2.val := by linarith
    exact congrArg (fun y => Sum.inr (Sum.inr (j1, y))) (Fin.ext (psiVal_inj (h := 35) rfl hk y1.isLt y2.isLt hpsi))

private lemma famRaw_card_edges (s : ℕ) :
    (famRawGraph s).edgeFinset.card = 475 * (famK s) ^ 2 := by
  have h := twice_card_edges_of_reg (famRaw_regular s)
  rw [fam_card_V] at h; nlinarith

private lemma famRaw_card_triangles (s : ℕ) :
    ((famRawGraph s).cliqueFinset 3).card = 442 * (famK s) ^ 2 - 168 * famK s := by
  have ⟨hk0, hk, _⟩ := fam_arith s
  have htd := famRaw_td_exact s
  have hz0 := sum_psiVal_zero (h := 35) rfl hk
  have hblk : ∀ {n : ℕ} (fT fC : ℕ → ℤ),
      (∑ i : Fin n, ∑ x : Fin (famK s), (fT i.val * 71 * famT s + fC i.val - psiVal (famM s) 71 35 x.val)) =
      (∑ i : Fin n, fT i.val) * 71 * famT s * famK s + (∑ i : Fin n, fC i.val) * famK s := by
    intro n fT fC
    have h1 : ∀ i : Fin n, (∑ x : Fin (famK s), (fT i.val * 71 * famT s + fC i.val - psiVal (famM s) 71 35 x.val)) =
        fT i.val * 71 * famT s * famK s + fC i.val * famK s := fun i => by
      rw [Finset.sum_sub_distrib, hz0, sub_zero, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hSX1 : (∑ p : Fin 10 × Fin (famK s), (triangleDegree (famRawGraph s) (.inl (.inl p)) : ℤ)) =
      (∑ i : Fin 10, tx1 i.val) * 71 * famT s * famK s + (∑ i : Fin 10, cx1 i.val) * famK s := by
    rw [Fintype.sum_prod_type]; simp_rw [htd.1]; exact hblk tx1 cx1
  have hSX2 : (∑ p : Fin 15 × Fin (famK s), (triangleDegree (famRawGraph s) (.inl (.inr p)) : ℤ)) =
      (∑ i : Fin 15, tx2 i.val) * 71 * famT s * famK s + (∑ i : Fin 15, cx2 i.val) * famK s := by
    rw [Fintype.sum_prod_type]; simp_rw [htd.2.2.1]; exact hblk tx2 cx2
  have hSY1 : (∑ p : Fin 10 × Fin (famK s), (triangleDegree (famRawGraph s) (.inr (.inl p)) : ℤ)) =
      (∑ j : Fin 10, ty1 j.val) * 71 * famT s * famK s + (∑ j : Fin 10, cy1 j.val) * famK s := by
    rw [Fintype.sum_prod_type]; simp_rw [htd.2.1]; exact hblk ty1 cy1
  have hSY2 : (∑ p : Fin 15 × Fin (famK s), (triangleDegree (famRawGraph s) (.inr (.inr p)) : ℤ)) =
      (∑ j : Fin 15, ty2 j.val) * 71 * famT s * famK s + (∑ j : Fin 15, cy2 j.val) * famK s := by
    rw [Fintype.sum_prod_type]; simp_rw [htd.2.2.2]; exact hblk ty2 cy2
  have hsum3 := congrArg (Nat.cast (R := ℤ)) (sum_triangleDegree_eq_three_mul_card_triangles (famRawGraph s))
  push_cast at hsum3
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      hSX1, hSX2, hSY1, hSY2] at hsum3
  have hfk : (famK s : ℤ) = 205 * 71 * famT s := by unfold famK; push_cast; ring
  have hcomb :
      3 * (((famRawGraph s).cliqueFinset 3).card : ℤ) =
      ((∑ i : Fin 10, tx1 i.val) + (∑ j : Fin 10, ty1 j.val) +
       (∑ i : Fin 15, tx2 i.val) + (∑ j : Fin 15, ty2 j.val)) *
        71 * (famT s : ℤ) * famK s +
      ((∑ i : Fin 10, cx1 i.val) + (∑ j : Fin 10, cy1 j.val) +
       (∑ i : Fin 15, cx2 i.val) + (∑ j : Fin 15, cy2 j.val)) * famK s := by
    rw [← hsum3]; ring
  rw [hSumT, hSumC] at hcomb
  have hZ : (((famRawGraph s).cliqueFinset 3).card : ℤ) =
      442 * (famK s : ℤ) ^ 2 - 168 * (famK s : ℤ) := by
    rw [hfk] at hcomb ⊢; ring_nf at hcomb ⊢; linarith
  have hle : 168 * famK s ≤ 442 * (famK s) ^ 2 := by nlinarith
  zify [hle]; exact hZ

/-! ### Part 7: Main Transported Theorems on `Fin (50 * k)` -/

private lemma transport_to_fin {V : Type*} [Fintype V] [DecidableEq V]
    (G0 : SimpleGraph V) [DecidableRel G0.Adj] {n r E T : ℕ}
    (hcard : Fintype.card V = n)
    (hconn : G0.Connected) (hreg : G0.IsRegularOfDegree r) (hk3 : IsK3Irregular G0)
    (hE : G0.edgeFinset.card = E) (hT : (G0.cliqueFinset 3).card = T) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree r ∧ IsK3Irregular G ∧
      G.edgeFinset.card = E ∧ (G.cliqueFinset 3).card = T := by
  let eqv : Fin n ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  let dec : DecidableRel (G0.comap eqv).Adj := fun u v => inferInstanceAs (Decidable (G0.Adj (eqv u) (eqv v)))
  let e : G0 ≃g G0.comap eqv := { toEquiv := eqv.symm, map_rel_iff' := by intro a b; simp }
  refine ⟨G0.comap eqv, dec, e.connected_iff.mp hconn, ?_, isK3Irregular_of_iso e hk3,
    (card_edges_of_iso e).symm.trans hE, (card_triangles_of_iso e).symm.trans hT⟩
  intro v
  have hd := e.degree_eq (e.symm v)
  simpa [e.apply_symm_apply v] using hd.trans (hreg (e.symm v))

/-- **Main Balanced Infinite Family Theorem (Asymptotic Negative Answer to Question 2):**
For every `s : ℕ`, with `k = 14555 * (s + 1)`, there exists an explicit connected
`(19 * k)`-regular `K₃`-irregular simple graph `G` on `Fin (50 * k)` with:
- `|E(G)| = 475 * k²`,
- `T(G) = 442 * k² - 168 * k`,
- `475 * T(G) < 442 * |E(G)|`,
- `T(G) + 33 * k² + 168 * k = |E(G)|`. -/
theorem infinite_family_strict_ratio (s : ℕ) :
    let k := 14555 * (s + 1)
    ∃ (G : SimpleGraph (Fin (50 * k))) (_ : DecidableRel G.Adj),
      G.Connected ∧
      G.IsRegularOfDegree (19 * k) ∧
      IsK3Irregular G ∧
      G.edgeFinset.card = 475 * k ^ 2 ∧
      (G.cliqueFinset 3).card = 442 * k ^ 2 - 168 * k ∧
      475 * (G.cliqueFinset 3).card < 442 * G.edgeFinset.card ∧
      (G.cliqueFinset 3).card + 33 * k ^ 2 + 168 * k = G.edgeFinset.card := by
  obtain ⟨G, hdec, hconn, hreg, hk3, hE, hT⟩ :=
    transport_to_fin (famRawGraph s) (fam_card_V (famK s))
      (famRaw_connected s) (famRaw_regular s) (famRaw_k3Irregular s)
      (famRaw_card_edges s) (famRaw_card_triangles s)
  have hk : 1 ≤ famK s := (fam_arith s).1
  have hle : 168 * famK s ≤ 442 * (famK s) ^ 2 := by nlinarith
  have hrat : 475 * (442 * (famK s) ^ 2 - 168 * famK s) <
      442 * (475 * (famK s) ^ 2) := by zify [hle]; nlinarith
  have hdef : (442 * (famK s) ^ 2 - 168 * famK s) + 33 * (famK s) ^ 2 +
      168 * famK s = 475 * (famK s) ^ 2 := by zify [hle]; ring
  have hrat' : 475 * (G.cliqueFinset 3).card < 442 * G.edgeFinset.card := by rw [hE, hT]; exact hrat
  have hdef' : (G.cliqueFinset 3).card + 33 * (famK s) ^ 2 + 168 * famK s = G.edgeFinset.card := by
    rw [hE, hT]; exact hdef
  exact ⟨G, hdec, hconn, hreg, hk3, hE, hT, hrat', hdef'⟩

/-- **Corollary 1 (Both Odd and Even Regularities):** There exist arbitrarily large connected
regular `K₃`-irregular graphs with `475 * T(G) < 442 * |E(G)|` of **odd** regularity
(`s = 2 * N`) and of **even** regularity (`s = 2 * N + 1`). -/
theorem infinitely_many_odd_and_even_regularities (N : ℕ) :
    (∃ (n r : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      N ≤ n ∧ N ≤ r ∧ Odd r ∧ G.Connected ∧ G.IsRegularOfDegree r ∧ IsK3Irregular G ∧
      475 * (G.cliqueFinset 3).card < 442 * G.edgeFinset.card) ∧
    (∃ (n r : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      N ≤ n ∧ N ≤ r ∧ Even r ∧ G.Connected ∧ G.IsRegularOfDegree r ∧ IsK3Irregular G ∧
      475 * (G.cliqueFinset 3).card < 442 * G.edgeFinset.card) := by
  constructor
  · obtain ⟨G, hdec, hconn, hreg, hk3, _, _, hrat, _⟩ := infinite_family_strict_ratio (2 * N)
    exact ⟨_, _, G, hdec, by omega, by omega, ⟨276545 * N + 138272, by ring⟩,
      hconn, hreg, hk3, hrat⟩
  · obtain ⟨G, hdec, hconn, hreg, hk3, _, _, hrat, _⟩ := infinite_family_strict_ratio (2 * N + 1)
    exact ⟨_, _, G, hdec, by omega, by omega, ⟨276545 * (N + 1), by ring⟩,
      hconn, hreg, hk3, hrat⟩

/-- **Corollary 2:** There are infinitely many connected regular `K₃`-irregular graphs with
`T(G) < (442/475) |E(G)|` (of arbitrarily large order and regularity). -/
theorem infinitely_many_counterexamples (N : ℕ) :
    ∃ (n r : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      N ≤ n ∧ N ≤ r ∧ G.Connected ∧ G.IsRegularOfDegree r ∧ IsK3Irregular G ∧
      475 * (G.cliqueFinset 3).card < 442 * G.edgeFinset.card := by
  obtain ⟨G, hdec, hconn, hreg, hk3, _, _, hrat, _⟩ := infinite_family_strict_ratio N
  exact ⟨_, _, G, hdec, by omega, by omega, hconn, hreg, hk3, hrat⟩

/-- **Corollary 3:** The deficit `|E(G)| - T(G)` is unbounded above (`Ω(n²)`). -/
theorem unbounded_edge_triangle_deficit (K : ℕ) :
    ∃ (n r : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree r ∧ IsK3Irregular G ∧
      (G.cliqueFinset 3).card + K ≤ G.edgeFinset.card := by
  obtain ⟨G, hdec, hconn, hreg, hk3, _, _, _, hdef⟩ := infinite_family_strict_ratio K
  exact ⟨_, _, G, hdec, hconn, hreg, hk3, by nlinarith⟩

#print axioms infinite_family_strict_ratio
#print axioms infinitely_many_odd_and_even_regularities
#print axioms infinitely_many_counterexamples
#print axioms unbounded_edge_triangle_deficit

end RegularK3Irregular
