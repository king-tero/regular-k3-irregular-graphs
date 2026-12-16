import Mathlib

/-!
# Explicit Infinite Family of Regular `K₃`-Irregular Graphs with `T(G) < (35/36) |E(G)|`

Self-contained, pure-kernel formal proof (zero `sorry`, zero `native_decide`, standard Lean
axioms `[propext, Classical.choice, Quot.sound]` only) of an explicit infinite family of
connected regular `K₃`-irregular graphs strongly refuting Open Problem 2 of Hak, Kozerenko,
and Serdiuk (*Regular K₃-irregular graphs*, arXiv:2507.18776, Section 7, Question 2).

For every `s : ℕ`, let `t := 1 + 2 * s` and `k := 1729 * t` (with `D = 91`, `W = 19`,
`D * W = 1729`). We construct an explicit simple graph `G` on `n = 48 * k + 1` vertices with:
- `G.Connected` (diameter at most `3`),
- `G.IsRegularOfDegree (18 * k)`,
- `IsK3Irregular G` (all `n` vertex triangle-degrees are pairwise distinct),
- `|E(G)| = 432 * k² + 9 * k`,
- `T(G) = 420 * k² - 207 * k`,
- `36 * T(G) < 35 * |E(G)|` (`T(G) / |E(G)| → 35/36 ≈ 0.9722` from below),
- `|E(G)| - T(G) = 12 * k² + 216 * k = Ω(n²)`.

The smallest graph in the family (`s = 0, k = 1729`) has `n = 82993` vertices,
regularity `r = 31122`, `|E| = 1291454073` edges, and
`T = 1255207317` triangles.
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

/-! ### Part 2: Offset Running-Sum Matrix Lemma -/

private def prefixSum {k : ℕ} (P0 : ℕ) (r : Fin k → ℕ) : ℕ → ℕ
  | 0 => P0
  | x + 1 => prefixSum P0 r x + if h : x < k then r ⟨x, h⟩ else 0

private lemma prefixSum_eq_add_sum {k : ℕ} (P0 : ℕ) (r : Fin k → ℕ) :
    prefixSum P0 r k = P0 + ∑ x : Fin k, r x := by
  have h : ∀ m, m ≤ k →
      prefixSum P0 r m = P0 + ∑ x ∈ Finset.range m, (if hx : x < k then r ⟨x, hx⟩ else 0) := by
    intro m
    induction m with
    | zero => intro _; simp [prefixSum]
    | succ m ih =>
      intro hm
      rw [prefixSum, Finset.sum_range_succ, ih (by omega), Nat.add_assoc]
  rw [h k (le_refl k)]
  congr 1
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

/-- Offset running-sum `k × k` Boolean matrix with exact row sums `r x` and column sums
`c + [(y - P0) mod k < rem]`. -/
def rsMat {k : ℕ} (P0 : ℕ) (r : Fin k → ℕ) (x y : Fin k) : Bool :=
  decide ((y.val + k - prefixSum P0 r x.val % k) % k < r x)

private lemma rsMat_row_sum {k : ℕ} (hk : 0 < k) (P0 : ℕ) (r : Fin k → ℕ)
    (x : Fin k) (hr : r x ≤ k) :
    (∑ y : Fin k, if rsMat P0 r x y = true then (1 : ℤ) else 0) = (r x : ℤ) := by
  have hnat : (∑ y : Fin k, if rsMat P0 r x y = true then (1 : ℕ) else 0) = r x := by
    rw [← Finset.card_filter]
    set p := prefixSum P0 r x.val % k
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

private lemma rsMat_col_sum {k : ℕ} (hk : 0 < k) (P0 : ℕ) (r : Fin k → ℕ)
    (hr : ∀ x, r x ≤ k) {c rem : ℕ} (hrem : rem < k) (hsum : (∑ x : Fin k, r x) = c * k + rem)
    (y : Fin k) :
    (∑ x : Fin k, if rsMat P0 r x y = true then (1 : ℤ) else 0) =
      (c : ℤ) + if (y.val + k - P0 % k) % k < rem then 1 else 0 := by
  have htel : ∀ m, m ≤ k →
      (∑ x ∈ Finset.range m, wrapHit k (prefixSum P0 r x) (if hx : x < k then r ⟨x, hx⟩ else 0) y.val) +
        (P0 + (k - 1 - y.val)) / k = (prefixSum P0 r m + (k - 1 - y.val)) / k := by
    intro m
    induction m with
    | zero => intro _; simp [prefixSum]
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, prefixSum]
      have hlen : (if hx : m < k then r ⟨m, hx⟩ else 0) ≤ k := by simp [show m < k by omega, hr]
      have hstep := wrapHit_add_div (a := prefixSum P0 r m) hk y.isLt hlen
      have hih := ih (by omega)
      omega
  have hk_tel := htel k (le_refl k)
  rw [prefixSum_eq_add_sum, hsum] at hk_tel
  have hdiv : (P0 + (c * k + rem) + (k - 1 - y.val)) / k =
      c + (P0 + rem + (k - 1 - y.val)) / k := by
    have : P0 + (c * k + rem) + (k - 1 - y.val) = k * c + (P0 + rem + (k - 1 - y.val)) := by ring
    rw [this, Nat.mul_add_div hk]
  have hrem_step := wrapHit_add_div (a := P0) (len := rem) hk y.isLt (le_of_lt hrem)
  have hsum_nat : (∑ x : Fin k, if rsMat P0 r x y = true then (1 : ℕ) else 0) = c + wrapHit k P0 rem y.val := by
    have heq : (∑ x : Fin k, if rsMat P0 r x y = true then (1 : ℕ) else 0) =
        ∑ x ∈ Finset.range k, wrapHit k (prefixSum P0 r x) (if hx : x < k then r ⟨x, hx⟩ else 0) y.val := by
      rw [← Fin.sum_univ_eq_sum_range (fun x => wrapHit k (prefixSum P0 r x) (if hx : x < k then r ⟨x, hx⟩ else 0) y.val) k]
      apply Finset.sum_congr rfl; intro x _; simp [rsMat, wrapHit, x.isLt]
    rw [heq]; omega
  unfold wrapHit at hsum_nat
  have hcast := congrArg (Nat.cast (R := ℤ)) hsum_nat
  push_cast at hcast
  simpa only [apply_ite (Nat.cast (R := ℤ)), Nat.cast_one, Nat.cast_zero] using hcast

/-- Integer-valued wrapper around `rsMat`. -/
abbrev rsMatZ {k : ℕ} (P0 : ℕ) (rf : Fin k → ℤ) (x y : Fin k) : Bool :=
  rsMat P0 (fun a => (rf a).toNat) x y

private lemma rsMatZ_row_sum {k : ℕ} (hk : 0 < k) (P0 : ℕ) (rf : Fin k → ℤ)
    (hb : ∀ x, 0 ≤ rf x ∧ rf x ≤ k) (x : Fin k) :
    (∑ y : Fin k, if rsMatZ P0 rf x y = true then (1 : ℤ) else 0) = rf x := by
  rw [rsMat_row_sum hk P0 _ x (by have := hb x; omega)]
  have := hb x; omega

private lemma rsMatZ_col_sum_aux {k : ℕ} (hk : 0 < k) (P0 : ℕ) (rf : Fin k → ℤ)
    (hb : ∀ x, 0 ≤ rf x ∧ rf x ≤ k) {c : ℤ} {rem : ℕ} (hrem : rem < k)
    (hsum : (∑ x : Fin k, rf x) = c * k + rem) (y : Fin k) :
    (∑ x : Fin k, if rsMatZ P0 rf x y = true then (1 : ℤ) else 0) =
      c + if (y.val + k - P0 % k) % k < rem then 1 else 0 := by
  have hnn : 0 ≤ ∑ x : Fin k, rf x := Finset.sum_nonneg (fun x _ => (hb x).1)
  have hcn : 0 ≤ c := by
    by_contra hlt
    have hc1 : c ≤ -1 := by omega
    have hck : c * (k : ℤ) ≤ -(k : ℤ) := by
      have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
      nlinarith
    omega
  have hsN : (∑ x : Fin k, (rf x).toNat) = c.toNat * k + rem := by
    have : ((∑ x : Fin k, (rf x).toNat : ℕ) : ℤ) = ((c.toNat * k + rem : ℕ) : ℤ) := by
      push_cast
      have h1 : ∀ x : Fin k, ((rf x).toNat : ℤ) = rf x := fun x => by have := hb x; omega
      simp_rw [h1, hsum, show (c.toNat : ℤ) = c by omega]
    omega
  rw [rsMat_col_sum hk P0 _ (fun x => by have := hb x; omega) hrem hsN y,
      show (c.toNat : ℤ) = c by omega]

private lemma rsMatZ_col_sum_const {k : ℕ} (hk : 0 < k) (rf : Fin k → ℤ)
    (hb : ∀ x, 0 ≤ rf x ∧ rf x ≤ k) {c : ℤ} (hsum : (∑ x : Fin k, rf x) = c * k) (y : Fin k) :
    (∑ x : Fin k, if rsMatZ 0 rf x y = true then (1 : ℤ) else 0) = c := by
  have := rsMatZ_col_sum_aux hk 0 rf hb (rem := 0) hk (by simpa using hsum) y
  simpa using this

private lemma rsMatZ_col_sum_prefix {k : ℕ} (hk : 0 < k) (rf : Fin k → ℤ)
    (hb : ∀ x, 0 ≤ rf x ∧ rf x ≤ k) {c : ℤ} {q : ℕ} (hq : q < k)
    (hsum : (∑ x : Fin k, rf x) = c * k + q) (y : Fin k) :
    (∑ x : Fin k, if rsMatZ 0 rf x y = true then (1 : ℤ) else 0) = c + if y.val < q then 1 else 0 := by
  rw [rsMatZ_col_sum_aux hk 0 rf hb hq hsum y]
  have hm : (y.val + k - 0 % k) % k = y.val := by
    simp only [Nat.zero_mod, Nat.sub_zero]
    have := nat_mod_of_ge (k := k) (z := y.val + k) (by omega) (by omega); omega
  rw [hm]

private lemma rsMatZ_col_sum_suffix {k : ℕ} (hk : 0 < k) (rf : Fin k → ℤ)
    (hb : ∀ x, 0 ≤ rf x ∧ rf x ≤ k) {c : ℤ} {q : ℕ} (hq0 : 0 < q) (hq : q < k)
    (hsum : (∑ x : Fin k, rf x) = c * k + (k - q : ℕ)) (y : Fin k) :
    (∑ x : Fin k, if rsMatZ q rf x y = true then (1 : ℤ) else 0) = c + if q ≤ y.val then 1 else 0 := by
  rw [rsMatZ_col_sum_aux hk q rf hb (by omega : k - q < k) hsum y]
  have hiff : (y.val + k - q % k) % k < k - q ↔ q ≤ y.val := by
    rw [Nat.mod_eq_of_lt hq]
    by_cases hqy : q ≤ y.val
    · have := nat_mod_of_ge (k := k) (z := y.val + k - q) (by omega) (by omega); omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [hiff]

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

/-! ### Part 4: Odd `(a, b)` Coordinate Decomposition & Cell Bound Lemma -/

private def aVal (W Ma x : ℕ) : ℤ := ((x / W : ℕ) : ℤ) - (Ma : ℤ)
private def bVal (W h x : ℕ) : ℤ := ((x % W : ℕ) : ℤ) - (h : ℤ)

private lemma ab_linear {W h Ma half x : ℕ} (hhalf : half = Ma * W + h) :
    (W : ℤ) * aVal W Ma x + bVal W h x = (x : ℤ) - (half : ℤ) := by
  unfold aVal bVal
  have hdm : (W : ℤ) * ((x / W : ℕ) : ℤ) + ((x % W : ℕ) : ℤ) = (x : ℤ) := by
    exact_mod_cast Nat.div_add_mod x W
  have hh : (half : ℤ) = (Ma : ℤ) * (W : ℤ) + (h : ℤ) := by exact_mod_cast hhalf
  linarith

private lemma ab_bounds {W h Ma k x : ℕ} (hW : W = 2 * h + 1) (hk : k = W * (2 * Ma + 1))
    (hx : x < k) :
    -(Ma : ℤ) ≤ aVal W Ma x ∧ aVal W Ma x ≤ Ma ∧
    -(h : ℤ) ≤ bVal W h x ∧ bVal W h x ≤ h := by
  unfold aVal bVal
  have hW0 : 0 < W := by omega
  have hdm := Nat.div_add_mod x W
  have hq : x / W ≤ 2 * Ma := by
    have := Nat.lt_of_mul_lt_mul_left (by omega : W * (x / W) < W * (2 * Ma + 1)); omega
  have hr : x % W ≤ 2 * h := by have := Nat.mod_lt x hW0; omega
  have hqZ : ((x / W : ℕ) : ℤ) ≤ 2 * (Ma : ℤ) := by exact_mod_cast hq
  have hrZ : ((x % W : ℕ) : ℤ) ≤ 2 * (h : ℤ) := by exact_mod_cast hr
  have hq0 : (0 : ℤ) ≤ ((x / W : ℕ) : ℤ) := Int.natCast_nonneg _
  have hr0 : (0 : ℤ) ≤ ((x % W : ℕ) : ℤ) := Int.natCast_nonneg _
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma ab_rev {W h Ma k x : ℕ} (hW : W = 2 * h + 1) (hk : k = W * (2 * Ma + 1))
    (hx : x < k) :
    aVal W Ma (k - 1 - x) = -aVal W Ma x ∧ bVal W h (k - 1 - x) = -bVal W h x := by
  have hW0 : 0 < W := by omega
  set q := x / W; set r := x % W
  have hdm : W * q + r = x := Nat.div_add_mod x W
  have hr : r ≤ 2 * h := by have := Nat.mod_lt x hW0; omega
  have hq : q ≤ 2 * Ma := by
    have := Nat.lt_of_mul_lt_mul_left (by omega : W * q < W * (2 * Ma + 1)); omega
  have hrev : k - 1 - x = W * (2 * Ma - q) + (2 * h - r) := by
    have hk1 : k = W * (2 * Ma) + 2 * h + 1 := by rw [hk, Nat.mul_add, Nat.mul_one, hW]; omega
    have hmul : W * (2 * Ma - q) + W * q = W * (2 * Ma) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hq]
    omega
  have hd : (k - 1 - x) / W = 2 * Ma - q := by
    rw [hrev, Nat.mul_add_div hW0, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hm : (k - 1 - x) % W = 2 * h - r := by
    rw [hrev, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  unfold aVal bVal; rw [hd, hm]
  have hqZ : ((2 * Ma - q : ℕ) : ℤ) = 2 * (Ma : ℤ) - (q : ℤ) := by omega
  have hrZ : ((2 * h - r : ℕ) : ℤ) = 2 * (h : ℤ) - (r : ℤ) := by omega
  change ((2 * Ma - q : ℕ) : ℤ) - Ma = -((q : ℤ) - Ma) ∧
         ((2 * h - r : ℕ) : ℤ) - h = -((r : ℤ) - h)
  omega

private lemma sum_odd_involution {k : ℕ} (f : Fin k → ℤ)
    (hodd : ∀ x : Fin k, f (Fin.rev x) = -f x) : (∑ x : Fin k, f x) = 0 := by
  have h1 : (∑ x : Fin k, f (Fin.rev x)) = ∑ x : Fin k, f x := Equiv.sum_comp Fin.revPerm f
  have h2 : (∑ x : Fin k, f (Fin.rev x)) = -(∑ x : Fin k, f x) := by
    simp_rw [hodd, Finset.sum_neg_distrib]
  linarith

private lemma sum_aVal_zero {W h Ma k : ℕ} (hW : W = 2 * h + 1) (hk : k = W * (2 * Ma + 1)) :
    (∑ x : Fin k, aVal W Ma x.val) = 0 :=
  sum_odd_involution _ (fun x => by
    rw [Fin.val_rev, show k - (x.val + 1) = k - 1 - x.val by omega]
    exact (ab_rev hW hk x.isLt).1)

private lemma sum_bVal_zero {W h Ma k : ℕ} (hW : W = 2 * h + 1) (hk : k = W * (2 * Ma + 1)) :
    (∑ x : Fin k, bVal W h x.val) = 0 :=
  sum_odd_involution _ (fun x => by
    rw [Fin.val_rev, show k - (x.val + 1) = k - 1 - x.val by omega]
    exact (ab_rev hW hk x.isLt).2)

private lemma sum_x_sub_half_zero {W h Ma half k : ℕ} (hW : W = 2 * h + 1)
    (hk : k = W * (2 * Ma + 1)) (hhalf : half = Ma * W + h) :
    (∑ x : Fin k, ((x.val : ℤ) - (half : ℤ))) = 0 := by
  simp_rw [← ab_linear hhalf, Finset.sum_add_distrib, ← Finset.mul_sum,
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

private lemma cell_val_bounds {D W h tMin s Ma : ℤ} {N dl v e extra a b ex : ℤ}
    (hs : 0 ≤ s) (h2Ma : 2 * Ma = D * (tMin + 2 * s) - 1)
    (hslLo : 1 ≤ 2 * N * W - D * |v|)
    (hslHi : 1 ≤ 2 * (D - N) * W - D * |v|)
    (hlo0 : 0 ≤ 2 * (N * W * tMin + dl) - (D * tMin - 1) * |v| - 2 * h * |e|)
    (hhi0 : 2 * (N * W * tMin + dl + extra) + (D * tMin - 1) * |v| + 2 * h * |e| ≤ 2 * D * W * tMin)
    (ha1 : -Ma ≤ a) (ha2 : a ≤ Ma) (hb1 : -h ≤ b) (hb2 : b ≤ h)
    (hex1 : 0 ≤ ex) (hex2 : ex ≤ extra) :
    0 ≤ N * W * (tMin + 2 * s) + dl + a * v + b * e + ex ∧
    N * W * (tMin + 2 * s) + dl + a * v + b * e + ex ≤ D * W * (tMin + 2 * s) := by
  have ⟨av1, av2⟩ := mul_abs_bounds ha1 ha2 (v := v)
  have ⟨be1, be2⟩ := mul_abs_bounds hb1 hb2 (v := e)
  have hg1 : 0 ≤ 2 * s * (2 * N * W - D * |v|) := mul_nonneg (by linarith) (by linarith)
  have hg2 : 0 ≤ 2 * s * (2 * (D - N) * W - D * |v|) := mul_nonneg (by linarith) (by linarith)
  have h2av : 2 * (Ma * |v|) = (D * (tMin + 2 * s) - 1) * |v| := by rw [← mul_assoc, h2Ma]
  have hid1 : 2 * (N * W * (tMin + 2 * s) + dl) - (D * (tMin + 2 * s) - 1) * |v| - 2 * h * |e| =
      (2 * (N * W * tMin + dl) - (D * tMin - 1) * |v| - 2 * h * |e|) + 2 * s * (2 * N * W - D * |v|) := by ring
  have hid2 : 2 * D * W * (tMin + 2 * s) - (2 * (N * W * (tMin + 2 * s) + dl + extra) +
      (D * (tMin + 2 * s) - 1) * |v| + 2 * h * |e|) =
      (2 * D * W * tMin - (2 * (N * W * tMin + dl + extra) + (D * tMin - 1) * |v| + 2 * h * |e|)) +
      2 * s * (2 * (D - N) * W - D * |v|) := by ring
  constructor <;> linarith

private lemma sum_indicator_ge (k a : ℕ) (ha : a ≤ k) :
    (∑ x : Fin k, if a ≤ x.val then (1 : ℤ) else 0) = ((k - a : ℕ) : ℤ) := by
  have hnat : (∑ x : Fin k, if a ≤ x.val then (1 : ℕ) else 0) = k - a := by
    rw [← Finset.card_filter]; symm; rw [← Finset.card_range (k - a)]
    refine Finset.card_bij (fun z hz => (⟨a + z, by rw [Finset.mem_range] at hz; omega⟩ : Fin k)) ?_ ?_ ?_
    · intro z hz; rw [Finset.mem_range] at hz; simp
    · intro z1 _ z2 _ heq; have := congrArg Fin.val heq; dsimp at this; omega
    · intro x hx; rw [Finset.mem_filter] at hx
      exact ⟨x.val - a, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
  have := congrArg (Nat.cast (R := ℤ)) hnat; push_cast at this
  simpa only [apply_ite (Nat.cast (R := ℤ)), Nat.cast_one, Nat.cast_zero] using this

private lemma sum_indicator_lt (k a : ℕ) (ha : a ≤ k) :
    (∑ x : Fin k, if x.val < a then (1 : ℤ) else 0) = (a : ℤ) := by
  have h := sum_indicator_ge k a ha
  have htot : (∑ x : Fin k, ((if x.val < a then (1 : ℤ) else 0) + (if a ≤ x.val then 1 else 0))) = k := by
    have : ∀ x : Fin k, (if x.val < a then (1 : ℤ) else 0) + (if a ≤ x.val then 1 else 0) = 1 :=
      fun x => by split_ifs <;> omega
    simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Finset.sum_add_distrib] at htot; omega

/-! ### Part 5: Explicit Verified Certificate (`m = 24, r₀ = 18, D = 91, W = 19, t_min = 1`) -/

private def cdX1 (i : ℕ) : ℕ :=
  (if i < 4 then (if i < 2 then (if i < 1 then 0 else 0) else (if i < 3 then 0 else 1)) else (if i < 6 then (if i < 5 then 1 else 2) else (if i < 7 then 2 else (if i < 8 then 3 else 4))))
private def cdY1 (i : ℕ) : ℕ :=
  (if i < 4 then (if i < 2 then (if i < 1 then 0 else 0) else (if i < 3 then 2 else 2)) else (if i < 6 then (if i < 5 then 3 else 3) else (if i < 7 then 4 else (if i < 8 then 4 else 4))))
private def cdX2 (i : ℕ) : ℕ :=
  (if i < 7 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 0 else 0)) else (if i < 5 then (if i < 4 then 0 else 0) else (if i < 6 then 0 else 1))) else (if i < 11 then (if i < 9 then (if i < 8 then 1 else 1) else (if i < 10 then 1 else 1)) else (if i < 13 then (if i < 12 then 1 else 1) else (if i < 14 then 2 else 4))))
private def cdY2 (i : ℕ) : ℕ :=
  (if i < 7 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 0 else 0)) else (if i < 5 then (if i < 4 then 0 else 1) else (if i < 6 then 1 else 1))) else (if i < 11 then (if i < 9 then (if i < 8 then 1 else 1) else (if i < 10 then 2 else 2)) else (if i < 13 then (if i < 12 then 2 else 3) else (if i < 14 then 4 else 4))))
private def csigX1 (i : ℕ) : ℕ :=
  (if i < 4 then (if i < 2 then (if i < 1 then 0 else 0) else (if i < 3 then 0 else 2)) else (if i < 6 then (if i < 5 then 4 else 5) else (if i < 7 then 2 else (if i < 8 then 6 else 8))))
private def csigY1 (i : ℕ) : ℕ :=
  (if i < 4 then (if i < 2 then (if i < 1 then 0 else 0) else (if i < 3 then 5 else 8)) else (if i < 6 then (if i < 5 then 3 else 5) else (if i < 7 then 13 else (if i < 8 then 12 else 12))))
private def csigX2 (i : ℕ) : ℕ :=
  (if i < 7 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 0 else 0)) else (if i < 5 then (if i < 4 then 0 else 0) else (if i < 6 then 0 else 4))) else (if i < 11 then (if i < 9 then (if i < 8 then 4 else 3) else (if i < 10 then 3 else 2)) else (if i < 13 then (if i < 12 then 2 else 2) else (if i < 14 then 5 else 10))))
private def csigY2 (i : ℕ) : ℕ :=
  (if i < 7 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 0 else 0)) else (if i < 5 then (if i < 4 then 0 else 4) else (if i < 6 then 3 else 3))) else (if i < 11 then (if i < 9 then (if i < 8 then 3 else 3) else (if i < 10 then 7 else 7)) else (if i < 13 then (if i < 12 then 6 else 10) else (if i < 14 then 14 else 14))))
private def cinSBase (i : ℕ) : Bool :=
  (if i < 7 then (if i < 3 then (if i < 1 then false else (if i < 2 then true else true)) else (if i < 5 then (if i < 4 then true else true) else (if i < 6 then true else false))) else (if i < 11 then (if i < 9 then (if i < 8 then false else false) else (if i < 10 then false else false)) else (if i < 13 then (if i < 12 then false else false) else (if i < 14 then false else false))))

private def ceHL (i j : ℕ) : Bool :=
  if i < 4 then
    if i < 2 then
      if i < 1 then
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then false else false))))
      else
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then false else false))))
    else
      if i < 3 then
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then false else false))))
      else
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then true else false))))
  else
    if i < 6 then
      if i < 5 then
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then false else true))))
      else
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else true)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then false else true))))
    else
      if i < 7 then
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then true else true) else (if j < 14 then false else false))))
      else
        if i < 8 then
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else true) else (if j < 10 then true else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then false else true))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else true))) else (if j < 11 then (if j < 9 then (if j < 8 then true else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then true else true))))
private def ceHR (i j : ℕ) : Bool :=
  if i < 4 then
    if i < 2 then
      if i < 1 then
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then false else false))))
      else
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then false else false))))
    else
      if i < 3 then
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then true else true) else (if j < 14 then false else false))))
      else
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then true else true))))
  else
    if i < 6 then
      if i < 5 then
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then true else true))) else (if j < 11 then (if j < 9 then (if j < 8 then true else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then false else false))))
      else
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else true) else (if j < 10 then true else true)) else (if j < 13 then (if j < 12 then false else false) else (if j < 14 then false else false))))
    else
      if i < 7 then
        (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then true else false)) else (if j < 13 then (if j < 12 then false else true) else (if j < 14 then true else true))))
      else
        if i < 8 then
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else false) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else true)) else (if j < 13 then (if j < 12 then true else false) else (if j < 14 then true else true))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then false else false)) else (if j < 5 then (if j < 4 then false else true) else (if j < 6 then false else false))) else (if j < 11 then (if j < 9 then (if j < 8 then false else false) else (if j < 10 then false else false)) else (if j < 13 then (if j < 12 then false else true) else (if j < 14 then true else true))))
private def cisRow1 (i j : ℕ) : Bool :=
  if i < 4 then
    if i < 2 then
      if i < 1 then
        (if j < 4 then (if j < 2 then (if j < 1 then true else false) else (if j < 3 then true else false)) else (if j < 6 then (if j < 5 then true else false) else (if j < 7 then true else (if j < 8 then false else true))))
      else
        (if j < 4 then (if j < 2 then (if j < 1 then false else true) else (if j < 3 then false else true)) else (if j < 6 then (if j < 5 then false else true) else (if j < 7 then false else (if j < 8 then true else false))))
    else
      if i < 3 then
        (if j < 4 then (if j < 2 then (if j < 1 then true else false) else (if j < 3 then true else false)) else (if j < 6 then (if j < 5 then true else false) else (if j < 7 then true else (if j < 8 then false else true))))
      else
        (if j < 4 then (if j < 2 then (if j < 1 then false else true) else (if j < 3 then false else true)) else (if j < 6 then (if j < 5 then false else true) else (if j < 7 then false else (if j < 8 then true else false))))
  else
    if i < 6 then
      if i < 5 then
        (if j < 4 then (if j < 2 then (if j < 1 then true else false) else (if j < 3 then true else false)) else (if j < 6 then (if j < 5 then true else false) else (if j < 7 then true else (if j < 8 then false else true))))
      else
        (if j < 4 then (if j < 2 then (if j < 1 then false else true) else (if j < 3 then false else true)) else (if j < 6 then (if j < 5 then false else true) else (if j < 7 then false else (if j < 8 then true else false))))
    else
      if i < 7 then
        (if j < 4 then (if j < 2 then (if j < 1 then true else false) else (if j < 3 then true else false)) else (if j < 6 then (if j < 5 then true else false) else (if j < 7 then true else (if j < 8 then false else true))))
      else
        if i < 8 then
          (if j < 4 then (if j < 2 then (if j < 1 then false else true) else (if j < 3 then false else true)) else (if j < 6 then (if j < 5 then false else true) else (if j < 7 then false else (if j < 8 then true else false))))
        else
          (if j < 4 then (if j < 2 then (if j < 1 then true else false) else (if j < 3 then true else false)) else (if j < 6 then (if j < 5 then true else false) else (if j < 7 then true else (if j < 8 then false else true))))
private def cisRow2 (i j : ℕ) : Bool :=
  if i < 7 then
    if i < 3 then
      if i < 1 then
        (if j < 7 then (if j < 3 then (if j < 1 then true else (if j < 2 then false else true)) else (if j < 5 then (if j < 4 then false else true) else (if j < 6 then false else true))) else (if j < 11 then (if j < 9 then (if j < 8 then false else true) else (if j < 10 then false else true)) else (if j < 13 then (if j < 12 then false else true) else (if j < 14 then false else true))))
      else
        if i < 2 then
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then true else false)) else (if j < 5 then (if j < 4 then true else false) else (if j < 6 then true else false))) else (if j < 11 then (if j < 9 then (if j < 8 then true else false) else (if j < 10 then true else false)) else (if j < 13 then (if j < 12 then true else false) else (if j < 14 then true else false))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then true else (if j < 2 then false else true)) else (if j < 5 then (if j < 4 then false else true) else (if j < 6 then false else true))) else (if j < 11 then (if j < 9 then (if j < 8 then false else true) else (if j < 10 then false else true)) else (if j < 13 then (if j < 12 then false else true) else (if j < 14 then false else true))))
    else
      if i < 5 then
        if i < 4 then
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then true else false)) else (if j < 5 then (if j < 4 then true else false) else (if j < 6 then true else false))) else (if j < 11 then (if j < 9 then (if j < 8 then true else false) else (if j < 10 then true else false)) else (if j < 13 then (if j < 12 then true else false) else (if j < 14 then true else false))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then true else (if j < 2 then false else true)) else (if j < 5 then (if j < 4 then false else true) else (if j < 6 then false else true))) else (if j < 11 then (if j < 9 then (if j < 8 then false else true) else (if j < 10 then false else true)) else (if j < 13 then (if j < 12 then false else true) else (if j < 14 then false else true))))
      else
        if i < 6 then
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then true else false)) else (if j < 5 then (if j < 4 then true else false) else (if j < 6 then true else false))) else (if j < 11 then (if j < 9 then (if j < 8 then true else false) else (if j < 10 then true else false)) else (if j < 13 then (if j < 12 then true else false) else (if j < 14 then true else false))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then true else (if j < 2 then false else true)) else (if j < 5 then (if j < 4 then false else true) else (if j < 6 then false else true))) else (if j < 11 then (if j < 9 then (if j < 8 then false else true) else (if j < 10 then false else true)) else (if j < 13 then (if j < 12 then false else true) else (if j < 14 then false else true))))
  else
    if i < 11 then
      if i < 9 then
        if i < 8 then
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then true else false)) else (if j < 5 then (if j < 4 then true else false) else (if j < 6 then true else false))) else (if j < 11 then (if j < 9 then (if j < 8 then true else false) else (if j < 10 then true else false)) else (if j < 13 then (if j < 12 then true else false) else (if j < 14 then true else false))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then true else (if j < 2 then false else true)) else (if j < 5 then (if j < 4 then false else true) else (if j < 6 then false else true))) else (if j < 11 then (if j < 9 then (if j < 8 then false else true) else (if j < 10 then false else true)) else (if j < 13 then (if j < 12 then false else true) else (if j < 14 then false else true))))
      else
        if i < 10 then
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then true else false)) else (if j < 5 then (if j < 4 then true else false) else (if j < 6 then true else false))) else (if j < 11 then (if j < 9 then (if j < 8 then true else false) else (if j < 10 then true else false)) else (if j < 13 then (if j < 12 then true else false) else (if j < 14 then true else false))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then true else (if j < 2 then false else true)) else (if j < 5 then (if j < 4 then false else true) else (if j < 6 then false else true))) else (if j < 11 then (if j < 9 then (if j < 8 then false else true) else (if j < 10 then false else true)) else (if j < 13 then (if j < 12 then false else true) else (if j < 14 then false else true))))
    else
      if i < 13 then
        if i < 12 then
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then true else false)) else (if j < 5 then (if j < 4 then true else false) else (if j < 6 then true else false))) else (if j < 11 then (if j < 9 then (if j < 8 then true else false) else (if j < 10 then true else false)) else (if j < 13 then (if j < 12 then true else false) else (if j < 14 then true else false))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then true else (if j < 2 then false else true)) else (if j < 5 then (if j < 4 then false else true) else (if j < 6 then false else true))) else (if j < 11 then (if j < 9 then (if j < 8 then false else true) else (if j < 10 then false else true)) else (if j < 13 then (if j < 12 then false else true) else (if j < 14 then false else true))))
      else
        if i < 14 then
          (if j < 7 then (if j < 3 then (if j < 1 then false else (if j < 2 then true else false)) else (if j < 5 then (if j < 4 then true else false) else (if j < 6 then true else false))) else (if j < 11 then (if j < 9 then (if j < 8 then true else false) else (if j < 10 then true else false)) else (if j < 13 then (if j < 12 then true else false) else (if j < 14 then true else false))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then true else (if j < 2 then false else true)) else (if j < 5 then (if j < 4 then false else true) else (if j < 6 then false else true))) else (if j < 11 then (if j < 9 then (if j < 8 then false else true) else (if j < 10 then false else true)) else (if j < 13 then (if j < 12 then false else true) else (if j < 14 then false else true))))

private def cN1 (i j : ℕ) : ℤ :=
  if i < 4 then
    if i < 2 then
      if i < 1 then
        (if j < 4 then (if j < 2 then (if j < 1 then 3 else 1) else (if j < 3 then 62 else 63)) else (if j < 6 then (if j < 5 then 87 else 88) else (if j < 7 then 67 else (if j < 8 then 87 else 88))))
      else
        (if j < 4 then (if j < 2 then (if j < 1 then 37 else 13) else (if j < 3 then 88 else 83)) else (if j < 6 then (if j < 5 then 87 else 88) else (if j < 7 then 18 else (if j < 8 then 44 else 88))))
    else
      if i < 3 then
        (if j < 4 then (if j < 2 then (if j < 1 then 11 else 83) else (if j < 3 then 87 else 88)) else (if j < 6 then (if j < 5 then 88 else 87) else (if j < 7 then 11 else (if j < 8 then 6 else 85))))
      else
        (if j < 4 then (if j < 2 then (if j < 1 then 58 else 34) else (if j < 3 then 20 else 88)) else (if j < 6 then (if j < 5 then 71 else 74) else (if j < 7 then 88 else (if j < 8 then 80 else 33))))
  else
    if i < 6 then
      if i < 5 then
        (if j < 4 then (if j < 2 then (if j < 1 then 88 else 78) else (if j < 3 then 82 else 71)) else (if j < 6 then (if j < 5 then 68 else 59) else (if j < 7 then 19 else (if j < 8 then 38 else 43))))
      else
        (if j < 4 then (if j < 2 then (if j < 1 then 85 else 88) else (if j < 3 then 54 else 18)) else (if j < 6 then (if j < 5 then 2 else 87) else (if j < 7 then 90 else (if j < 8 then 68 else 54))))
    else
      if i < 7 then
        (if j < 4 then (if j < 2 then (if j < 1 then 88 else 90) else (if j < 3 then 70 else 71)) else (if j < 6 then (if j < 5 then 20 else 3) else (if j < 7 then 89 else (if j < 8 then 58 else 57))))
      else
        if i < 8 then
          (if j < 4 then (if j < 2 then (if j < 1 then 88 else 88) else (if j < 3 then 58 else 61)) else (if j < 6 then (if j < 5 then 54 else 24) else (if j < 7 then 76 else (if j < 8 then 77 else 20))))
        else
          (if j < 4 then (if j < 2 then (if j < 1 then 88 else 71) else (if j < 3 then 25 else 3)) else (if j < 6 then (if j < 5 then 69 else 36) else (if j < 7 then 88 else (if j < 8 then 88 else 78))))
private def cV1 (i j : ℕ) : ℤ :=
  if i < 4 then
    if i < 2 then
      if i < 1 then
        (if j < 4 then (if j < 2 then (if j < 1 then (-1 : ℤ) else 0) else (if j < 3 then (-7 : ℤ) else 0)) else (if j < 6 then (if j < 5 then (-1 : ℤ) else 0) else (if j < 7 then 8 else (if j < 8 then 0 else 1))))
      else
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else (-3 : ℤ)) else (if j < 3 then 0 else (-3 : ℤ))) else (if j < 6 then (if j < 5 then 0 else (-1 : ℤ)) else (if j < 7 then 0 else (if j < 8 then 7 else 0))))
    else
      if i < 3 then
        (if j < 4 then (if j < 2 then (if j < 1 then (-4 : ℤ) else 0) else (if j < 3 then (-1 : ℤ) else 0)) else (if j < 6 then (if j < 5 then (-1 : ℤ) else 0) else (if j < 7 then 4 else (if j < 8 then 0 else 2))))
      else
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else (-5 : ℤ)) else (if j < 3 then 0 else 0)) else (if j < 6 then (if j < 5 then 0 else 1) else (if j < 7 then 0 else (if j < 8 then 4 else 0))))
  else
    if i < 6 then
      if i < 5 then
        (if j < 4 then (if j < 2 then (if j < 1 then (-1 : ℤ) else 0) else (if j < 3 then (-3 : ℤ) else 0)) else (if j < 6 then (if j < 5 then (-9 : ℤ) else 0) else (if j < 7 then 7 else (if j < 8 then 0 else 6))))
      else
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else (-1 : ℤ)) else (if j < 3 then 0 else (-7 : ℤ))) else (if j < 6 then (if j < 5 then 0 else (-1 : ℤ)) else (if j < 7 then 0 else (if j < 8 then 9 else 0))))
    else
      if i < 7 then
        (if j < 4 then (if j < 2 then (if j < 1 then (-1 : ℤ) else 0) else (if j < 3 then (-8 : ℤ) else 0)) else (if j < 6 then (if j < 5 then 1 else 0) else (if j < 7 then 0 else (if j < 8 then 0 else 8))))
      else
        if i < 8 then
          (if j < 4 then (if j < 2 then (if j < 1 then 0 else (-1 : ℤ)) else (if j < 3 then 0 else (-12 : ℤ))) else (if j < 6 then (if j < 5 then 0 else 9) else (if j < 7 then 0 else (if j < 8 then 4 else 0))))
        else
          (if j < 4 then (if j < 2 then (if j < 1 then (-1 : ℤ) else 0) else (if j < 3 then (-10 : ℤ) else 0)) else (if j < 6 then (if j < 5 then 5 else 0) else (if j < 7 then 1 else (if j < 8 then 0 else 5))))
private def cU1 (i j : ℕ) : ℤ :=
  if i < 4 then
    if i < 2 then
      if i < 1 then
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else (-8 : ℤ))) else (if j < 6 then (if j < 5 then 0 else (-1 : ℤ)) else (if j < 7 then 0 else (if j < 8 then (-1 : ℤ) else 0))))
      else
        (if j < 4 then (if j < 2 then (if j < 1 then (-15 : ℤ) else 0) else (if j < 3 then (-1 : ℤ) else 0)) else (if j < 6 then (if j < 5 then (-1 : ℤ) else 0) else (if j < 7 then (-7 : ℤ) else (if j < 8 then 0 else (-1 : ℤ)))))
    else
      if i < 3 then
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else (-1 : ℤ)) else (if j < 3 then 0 else (-1 : ℤ))) else (if j < 6 then (if j < 5 then 0 else (-1 : ℤ)) else (if j < 7 then 0 else (if j < 8 then (-2 : ℤ) else 0))))
      else
        (if j < 4 then (if j < 2 then (if j < 1 then 12 else 0) else (if j < 3 then (-8 : ℤ) else 0)) else (if j < 6 then (if j < 5 then (-8 : ℤ) else 0) else (if j < 7 then 1 else (if j < 8 then 0 else (-11 : ℤ)))))
  else
    if i < 6 then
      if i < 5 then
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else (-5 : ℤ)) else (if j < 3 then 0 else 1)) else (if j < 6 then (if j < 5 then 0 else (-3 : ℤ)) else (if j < 7 then 0 else (if j < 8 then (-11 : ℤ) else 0))))
      else
        (if j < 4 then (if j < 2 then (if j < 1 then 2 else 0) else (if j < 3 then 0 else 0)) else (if j < 6 then (if j < 5 then 0 else 0) else (if j < 7 then 0 else (if j < 8 then 0 else 6))))
    else
      if i < 7 then
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else 7)) else (if j < 6 then (if j < 5 then 0 else (-1 : ℤ)) else (if j < 7 then 0 else (if j < 8 then 13 else 0))))
      else
        if i < 8 then
          (if j < 4 then (if j < 2 then (if j < 1 then 1 else 0) else (if j < 3 then 9 else 0)) else (if j < 6 then (if j < 5 then 9 else 0) else (if j < 7 then 6 else (if j < 8 then 0 else 6))))
        else
          (if j < 4 then (if j < 2 then (if j < 1 then 0 else 6) else (if j < 3 then 0 else 1)) else (if j < 6 then (if j < 5 then 0 else 6) else (if j < 7 then 0 else (if j < 8 then 1 else 0))))
private def cE1 (i j : ℕ) : ℤ :=
  if i < 4 then
    if i < 2 then
      if i < 1 then
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else 0)) else (if j < 6 then (if j < 5 then (-1 : ℤ) else 0) else (if j < 7 then 0 else (if j < 8 then 0 else 1))))
      else
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else 0)) else (if j < 6 then (if j < 5 then 0 else (-1 : ℤ)) else (if j < 7 then 0 else (if j < 8 then 1 else 0))))
    else
      if i < 3 then
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else 0)) else (if j < 6 then (if j < 5 then (-1 : ℤ) else 0) else (if j < 7 then 0 else (if j < 8 then 0 else 1))))
      else
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else 0)) else (if j < 6 then (if j < 5 then 0 else (-1 : ℤ)) else (if j < 7 then 0 else (if j < 8 then 1 else 0))))
  else
    if i < 6 then
      if i < 5 then
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else 0)) else (if j < 6 then (if j < 5 then (-1 : ℤ) else 0) else (if j < 7 then 0 else (if j < 8 then 0 else 1))))
      else
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else 0)) else (if j < 6 then (if j < 5 then 0 else (-1 : ℤ)) else (if j < 7 then 0 else (if j < 8 then 1 else 0))))
    else
      if i < 7 then
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else 0)) else (if j < 6 then (if j < 5 then (-1 : ℤ) else 0) else (if j < 7 then 0 else (if j < 8 then 0 else 1))))
      else
        if i < 8 then
          (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else 0)) else (if j < 6 then (if j < 5 then 0 else (-1 : ℤ)) else (if j < 7 then 0 else (if j < 8 then 1 else 0))))
        else
          (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else 0)) else (if j < 6 then (if j < 5 then (-1 : ℤ) else 0) else (if j < 7 then 0 else (if j < 8 then 0 else 1))))
private def cF1 (i j : ℕ) : ℤ :=
  if i < 4 then
    if i < 2 then
      if i < 1 then
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else 0)) else (if j < 6 then (if j < 5 then 0 else 0) else (if j < 7 then 0 else (if j < 8 then 0 else 0))))
      else
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else 0)) else (if j < 6 then (if j < 5 then 0 else 0) else (if j < 7 then 0 else (if j < 8 then 0 else 0))))
    else
      if i < 3 then
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else 0)) else (if j < 6 then (if j < 5 then 0 else 0) else (if j < 7 then 0 else (if j < 8 then 0 else 0))))
      else
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else 0)) else (if j < 6 then (if j < 5 then 0 else 0) else (if j < 7 then 0 else (if j < 8 then 0 else 0))))
  else
    if i < 6 then
      if i < 5 then
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else (-1 : ℤ)) else (if j < 3 then 0 else (-1 : ℤ))) else (if j < 6 then (if j < 5 then 0 else (-1 : ℤ)) else (if j < 7 then 0 else (if j < 8 then (-1 : ℤ) else 0))))
      else
        (if j < 4 then (if j < 2 then (if j < 1 then (-1 : ℤ) else 0) else (if j < 3 then (-1 : ℤ) else 0)) else (if j < 6 then (if j < 5 then (-1 : ℤ) else 0) else (if j < 7 then (-1 : ℤ) else (if j < 8 then 0 else (-1 : ℤ)))))
    else
      if i < 7 then
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else 1) else (if j < 3 then 0 else 1)) else (if j < 6 then (if j < 5 then 0 else 1) else (if j < 7 then 0 else (if j < 8 then 1 else 0))))
      else
        if i < 8 then
          (if j < 4 then (if j < 2 then (if j < 1 then 1 else 0) else (if j < 3 then 1 else 0)) else (if j < 6 then (if j < 5 then 1 else 0) else (if j < 7 then 1 else (if j < 8 then 0 else 1))))
        else
          (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else 0)) else (if j < 6 then (if j < 5 then 0 else 0) else (if j < 7 then 0 else (if j < 8 then 0 else 0))))
private def cDel1 (i j : ℕ) : ℤ :=
  if i < 4 then
    if i < 2 then
      if i < 1 then
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else 0)) else (if j < 6 then (if j < 5 then 0 else 0) else (if j < 7 then 1 else (if j < 8 then 0 else 0))))
      else
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else 0)) else (if j < 6 then (if j < 5 then 0 else 0) else (if j < 7 then 0 else (if j < 8 then 1 else 0))))
    else
      if i < 3 then
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else 0)) else (if j < 6 then (if j < 5 then 0 else 0) else (if j < 7 then 0 else (if j < 8 then 0 else 1))))
      else
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else 0)) else (if j < 6 then (if j < 5 then 1 else 1) else (if j < 7 then 0 else (if j < 8 then 0 else 0))))
  else
    if i < 6 then
      if i < 5 then
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else 0)) else (if j < 6 then (if j < 5 then 0 else 0) else (if j < 7 then 1 else (if j < 8 then 1 else 0))))
      else
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 1 else 1)) else (if j < 6 then (if j < 5 then 0 else 0) else (if j < 7 then 0 else (if j < 8 then 0 else 1))))
    else
      if i < 7 then
        (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else 0)) else (if j < 6 then (if j < 5 then 1 else 1) else (if j < 7 then 1 else (if j < 8 then 0 else 0))))
      else
        if i < 8 then
          (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 1 else 1)) else (if j < 6 then (if j < 5 then 0 else 0) else (if j < 7 then 0 else (if j < 8 then 1 else 1))))
        else
          (if j < 4 then (if j < 2 then (if j < 1 then 0 else 0) else (if j < 3 then 0 else 0)) else (if j < 6 then (if j < 5 then 1 else 1) else (if j < 7 then 1 else (if j < 8 then 1 else 1))))

private def cN2 (i j : ℕ) : ℤ :=
  if i < 7 then
    if i < 3 then
      if i < 1 then
        (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else 11)) else (if j < 5 then (if j < 4 then 15 else 1) else (if j < 6 then 18 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 4 else 63) else (if j < 10 then 85 else 90)) else (if j < 13 then (if j < 12 then 90 else 90) else (if j < 14 then 6 else 70))))
      else
        if i < 2 then
          (if j < 7 then (if j < 3 then (if j < 1 then 8 else (if j < 2 then 20 else 1)) else (if j < 5 then (if j < 4 then 37 else 30) else (if j < 6 then 2 else 44))) else (if j < 11 then (if j < 9 then (if j < 8 then 3 else 90) else (if j < 10 then 10 else 90)) else (if j < 13 then (if j < 12 then 80 else 46) else (if j < 14 then 3 else 82))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 1 else 3)) else (if j < 5 then (if j < 4 then 54 else 21) else (if j < 6 then 88 else 11))) else (if j < 11 then (if j < 9 then (if j < 8 then 8 else 38) else (if j < 10 then 87 else 90)) else (if j < 13 then (if j < 12 then 90 else 1) else (if j < 14 then 3 else 50))))
    else
      if i < 5 then
        if i < 4 then
          (if j < 7 then (if j < 3 then (if j < 1 then 11 else (if j < 2 then 10 else 37)) else (if j < 5 then (if j < 4 then 32 else 3) else (if j < 6 then 1 else 90))) else (if j < 11 then (if j < 9 then (if j < 8 then 68 else 71) else (if j < 10 then 2 else 49)) else (if j < 13 then (if j < 12 then 90 else 20) else (if j < 14 then 13 else 49))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 8 else (if j < 2 then 3 else 21)) else (if j < 5 then (if j < 4 then 73 else 1) else (if j < 6 then 11 else 5))) else (if j < 11 then (if j < 9 then (if j < 8 then 87 else 88) else (if j < 10 then 88 else 88)) else (if j < 13 then (if j < 12 then 52 else 1) else (if j < 14 then 3 else 17))))
      else
        if i < 6 then
          (if j < 7 then (if j < 3 then (if j < 1 then 15 else (if j < 2 then 20 else 3)) else (if j < 5 then (if j < 4 then 75 else 13) else (if j < 6 then 4 else 66))) else (if j < 11 then (if j < 9 then (if j < 8 then 82 else 87) else (if j < 10 then 76 else 3)) else (if j < 13 then (if j < 12 then 88 else 3) else (if j < 14 then 3 else 8))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 18 else (if j < 2 then 1 else 3)) else (if j < 5 then (if j < 4 then 1 else 80) else (if j < 6 then 43 else 2))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 1) else (if j < 10 then 90 else 39)) else (if j < 13 then (if j < 12 then 1 else 88) else (if j < 14 then 90 else 88))))
  else
    if i < 11 then
      if i < 9 then
        if i < 8 then
          (if j < 7 then (if j < 3 then (if j < 1 then 18 else (if j < 2 then 16 else 64)) else (if j < 5 then (if j < 4 then 84 else 2) else (if j < 6 then 1 else 90))) else (if j < 11 then (if j < 9 then (if j < 8 then 3 else 40) else (if j < 10 then 25 else 2)) else (if j < 13 then (if j < 12 then 1 else 89) else (if j < 14 then 78 else 33))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 83 else (if j < 2 then 88 else 71)) else (if j < 5 then (if j < 4 then 2 else 2) else (if j < 6 then 81 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 3) else (if j < 10 then 29 else 1)) else (if j < 13 then (if j < 12 then 1 else 71) else (if j < 14 then 90 else 22))))
      else
        if i < 10 then
          (if j < 7 then (if j < 3 then (if j < 1 then 4 else (if j < 2 then 1 else 88)) else (if j < 5 then (if j < 4 then 23 else 90) else (if j < 6 then 45 else 67))) else (if j < 11 then (if j < 9 then (if j < 8 then 88 else 1) else (if j < 10 then 15 else 4)) else (if j < 13 then (if j < 12 then 3 else 84) else (if j < 14 then 16 else 17))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 76 else (if j < 2 then 88 else 16)) else (if j < 5 then (if j < 4 then 90 else 90) else (if j < 6 then 1 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 1) else (if j < 10 then 1 else 60)) else (if j < 13 then (if j < 12 then 35 else 3) else (if j < 14 then 80 else 3))))
    else
      if i < 13 then
        if i < 12 then
          (if j < 7 then (if j < 3 then (if j < 1 then 53 else (if j < 2 then 71 else 88)) else (if j < 5 then (if j < 4 then 3 else 49) else (if j < 6 then 1 else 88))) else (if j < 11 then (if j < 9 then (if j < 8 then 88 else 22) else (if j < 10 then 15 else 3)) else (if j < 13 then (if j < 12 then 3 else 3) else (if j < 14 then 22 else 37))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 90 else (if j < 2 then 83 else 76)) else (if j < 5 then (if j < 4 then 43 else 1) else (if j < 6 then 88 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 88 else 2) else (if j < 10 then 3 else 1)) else (if j < 13 then (if j < 12 then 6 else 13) else (if j < 14 then 48 else 3))))
      else
        if i < 14 then
          (if j < 7 then (if j < 3 then (if j < 1 then 75 else (if j < 2 then 90 else 53)) else (if j < 5 then (if j < 4 then 11 else 73) else (if j < 6 then 90 else 57))) else (if j < 11 then (if j < 9 then (if j < 8 then 3 else 25) else (if j < 10 then 1 else 25)) else (if j < 13 then (if j < 12 then 2 else 25) else (if j < 14 then 13 else 3))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 85 else (if j < 2 then 53 else 11)) else (if j < 5 then (if j < 4 then 3 else 90) else (if j < 6 then 72 else 22))) else (if j < 11 then (if j < 9 then (if j < 8 then 21 else 14) else (if j < 10 then 19 else 1)) else (if j < 13 then (if j < 12 then 4 else 9) else (if j < 14 then 78 else 64))))
private def cV2 (i j : ℕ) : ℤ :=
  if i < 7 then
    if i < 3 then
      if i < 1 then
        (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else (-4 : ℤ))) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else (-1 : ℤ)) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 5))))
      else
        if i < 2 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then (-8 : ℤ) else 0)) else (if j < 5 then (if j < 4 then (-1 : ℤ) else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 0) else (if j < 10 then 3 else 0)) else (if j < 13 then (if j < 12 then 4 else 0) else (if j < 14 then 1 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else (-1 : ℤ))) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else (-4 : ℤ)))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else (-1 : ℤ)) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 6))))
    else
      if i < 5 then
        if i < 4 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then (-3 : ℤ) else 0)) else (if j < 5 then (if j < 4 then (-1 : ℤ) else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-1 : ℤ) else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 5 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then (-3 : ℤ) else (if j < 2 then 0 else (-1 : ℤ))) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else (-1 : ℤ)) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 5))))
      else
        if i < 6 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then (-8 : ℤ) else 0)) else (if j < 5 then (if j < 4 then (-1 : ℤ) else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 0) else (if j < 10 then 6 else 0)) else (if j < 13 then (if j < 12 then 1 else 0) else (if j < 14 then 1 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then (-7 : ℤ) else (if j < 2 then 0 else (-1 : ℤ))) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 6)) else (if j < 13 then (if j < 12 then 0 else 1) else (if j < 14 then 0 else 1))))
  else
    if i < 11 then
      if i < 9 then
        if i < 8 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then (-3 : ℤ) else 0)) else (if j < 5 then (if j < 4 then (-1 : ℤ) else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-1 : ℤ) else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 5 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then (-3 : ℤ) else (if j < 2 then 0 else (-1 : ℤ))) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else (-1 : ℤ)) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 5))))
      else
        if i < 10 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then (-9 : ℤ) else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 0) else (if j < 10 then 6 else 0)) else (if j < 13 then (if j < 12 then 1 else 0) else (if j < 14 then 1 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then (-6 : ℤ) else (if j < 2 then 0 else (-2 : ℤ))) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 6)) else (if j < 13 then (if j < 12 then 0 else 1) else (if j < 14 then 0 else 1))))
    else
      if i < 13 then
        if i < 12 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then (-8 : ℤ) else 0)) else (if j < 5 then (if j < 4 then (-1 : ℤ) else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 0) else (if j < 10 then 6 else 0)) else (if j < 13 then (if j < 12 then 1 else 0) else (if j < 14 then 1 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else (-6 : ℤ))) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 5) else (if j < 14 then 0 else 1))))
      else
        if i < 14 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then (-4 : ℤ) else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-1 : ℤ) else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 5 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else (-1 : ℤ))) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else (-3 : ℤ)))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else (-2 : ℤ)) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 6))))
private def cU2 (i j : ℕ) : ℤ :=
  if i < 7 then
    if i < 3 then
      if i < 1 then
        (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then (-2 : ℤ) else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then (-2 : ℤ) else 0))))
      else
        if i < 2 then
          (if j < 7 then (if j < 3 then (if j < 1 then (-3 : ℤ) else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else (-12 : ℤ)) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else (-3 : ℤ)))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then (-13 : ℤ) else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-3 : ℤ) else 0) else (if j < 10 then (-1 : ℤ) else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then (-1 : ℤ) else 0))))
    else
      if i < 5 then
        if i < 4 then
          (if j < 7 then (if j < 3 then (if j < 1 then (-4 : ℤ) else (if j < 2 then 0 else (-15 : ℤ))) else (if j < 5 then (if j < 4 then 0 else (-1 : ℤ)) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else (-8 : ℤ)) else (if j < 10 then 0 else (-8 : ℤ))) else (if j < 13 then (if j < 12 then 0 else (-8 : ℤ)) else (if j < 14 then 0 else (-12 : ℤ)))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then (-1 : ℤ) else 0)) else (if j < 5 then (if j < 4 then (-3 : ℤ) else 0) else (if j < 6 then (-4 : ℤ) else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-1 : ℤ) else 0) else (if j < 10 then (-1 : ℤ) else 0)) else (if j < 13 then (if j < 12 then (-16 : ℤ) else 0) else (if j < 14 then (-1 : ℤ) else 0))))
      else
        if i < 6 then
          (if j < 7 then (if j < 3 then (if j < 1 then (-6 : ℤ) else (if j < 2 then 0 else (-1 : ℤ))) else (if j < 5 then (if j < 4 then 0 else (-5 : ℤ)) else (if j < 6 then 0 else (-9 : ℤ)))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else (-1 : ℤ)) else (if j < 10 then 0 else (-1 : ℤ))) else (if j < 13 then (if j < 12 then 0 else (-1 : ℤ)) else (if j < 14 then 0 else (-3 : ℤ)))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
  else
    if i < 11 then
      if i < 9 then
        if i < 8 then
          (if j < 7 then (if j < 3 then (if j < 1 then 5 else (if j < 2 then 0 else 11)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 1))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then (-1 : ℤ) else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
      else
        if i < 10 then
          (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 0 else 1)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 1))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then (-1 : ℤ) else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 14 else 0) else (if j < 14 then 0 else 0))))
    else
      if i < 13 then
        if i < 12 then
          (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 0 else 1)) else (if j < 5 then (if j < 4 then 0 else 17) else (if j < 6 then 0 else (-1 : ℤ)))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else (-1 : ℤ)) else (if j < 10 then 0 else (-1 : ℤ))) else (if j < 13 then (if j < 12 then 0 else (-1 : ℤ)) else (if j < 14 then 0 else 15))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then (-3 : ℤ) else 0)) else (if j < 5 then (if j < 4 then 15 else 0) else (if j < 6 then (-1 : ℤ) else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-1 : ℤ) else 0) else (if j < 10 then (-1 : ℤ) else 0)) else (if j < 13 then (if j < 12 then 1 else 0) else (if j < 14 then (-1 : ℤ) else 0))))
      else
        if i < 14 then
          (if j < 7 then (if j < 3 then (if j < 1 then 6 else (if j < 2 then 0 else 3)) else (if j < 5 then (if j < 4 then 0 else 1) else (if j < 6 then 0 else 10))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 10) else (if j < 10 then 0 else 10)) else (if j < 13 then (if j < 12 then 0 else 10) else (if j < 14 then 0 else 1))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 6 else 0)) else (if j < 5 then (if j < 4 then 1 else 0) else (if j < 6 then 5 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 5 else 0) else (if j < 10 then 5 else 0)) else (if j < 13 then (if j < 12 then 1 else 0) else (if j < 14 then 5 else 0))))
private def cE2 (i j : ℕ) : ℤ :=
  if i < 7 then
    if i < 3 then
      if i < 1 then
        (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else (-1 : ℤ))) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 1) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
      else
        if i < 2 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-1 : ℤ) else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 1 else 0) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else (-1 : ℤ))) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 1) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
    else
      if i < 5 then
        if i < 4 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-1 : ℤ) else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 1 else 0) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else (-1 : ℤ))) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 1) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
      else
        if i < 6 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-1 : ℤ) else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 1 else 0) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else (-1 : ℤ))) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 1) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
  else
    if i < 11 then
      if i < 9 then
        if i < 8 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-1 : ℤ) else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 1 else 0) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else (-1 : ℤ))) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 1) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
      else
        if i < 10 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-1 : ℤ) else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 1 else 0) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else (-1 : ℤ))) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 1) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
    else
      if i < 13 then
        if i < 12 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-1 : ℤ) else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 1 else 0) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else (-1 : ℤ))) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 1) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
      else
        if i < 14 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-1 : ℤ) else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 1 else 0) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else (-1 : ℤ))) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 1) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
private def cF2 (i j : ℕ) : ℤ :=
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
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then (-1 : ℤ) else 0)) else (if j < 5 then (if j < 4 then (-1 : ℤ) else 0) else (if j < 6 then (-1 : ℤ) else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then (-1 : ℤ) else 0) else (if j < 10 then (-1 : ℤ) else 0)) else (if j < 13 then (if j < 12 then (-1 : ℤ) else 0) else (if j < 14 then (-1 : ℤ) else 0))))
      else
        if i < 6 then
          (if j < 7 then (if j < 3 then (if j < 1 then (-1 : ℤ) else (if j < 2 then 0 else (-1 : ℤ))) else (if j < 5 then (if j < 4 then 0 else (-1 : ℤ)) else (if j < 6 then 0 else (-1 : ℤ)))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else (-1 : ℤ)) else (if j < 10 then 0 else (-1 : ℤ))) else (if j < 13 then (if j < 12 then 0 else (-1 : ℤ)) else (if j < 14 then 0 else (-1 : ℤ)))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
  else
    if i < 11 then
      if i < 9 then
        if i < 8 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
      else
        if i < 10 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
    else
      if i < 13 then
        if i < 12 then
          (if j < 7 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 0 else 1)) else (if j < 5 then (if j < 4 then 0 else 1) else (if j < 6 then 0 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 1) else (if j < 10 then 0 else 1)) else (if j < 13 then (if j < 12 then 0 else 1) else (if j < 14 then 0 else 1))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 1 else 0)) else (if j < 5 then (if j < 4 then 1 else 0) else (if j < 6 then 1 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 0) else (if j < 10 then 1 else 0)) else (if j < 13 then (if j < 12 then 1 else 0) else (if j < 14 then 1 else 0))))
      else
        if i < 14 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
private def cDel2 (i j : ℕ) : ℤ :=
  if i < 7 then
    if i < 3 then
      if i < 1 then
        (if j < 7 then (if j < 3 then (if j < 1 then (-1 : ℤ) else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 1 else 0))))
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
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
      else
        if i < 6 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 1))))
  else
    if i < 11 then
      if i < 9 then
        if i < 8 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 1) else (if j < 14 then 1 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 1 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 1))))
      else
        if i < 10 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 1)) else (if j < 13 then (if j < 12 then 1 else 0) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 1) else (if j < 14 then 1 else 0))))
    else
      if i < 13 then
        if i < 12 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 1) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 1))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 1 else 1))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
      else
        if i < 14 then
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 1 else 1) else (if j < 10 then 1 else 0)) else (if j < 13 then (if j < 12 then 0 else 0) else (if j < 14 then 0 else 0))))
        else
          (if j < 7 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 5 then (if j < 4 then 0 else 0) else (if j < 6 then 0 else 0))) else (if j < 11 then (if j < 9 then (if j < 8 then 0 else 0) else (if j < 10 then 0 else 1)) else (if j < 13 then (if j < 12 then 1 else 1) else (if j < 14 then 1 else 1))))

private def cBlkTag (i : ℕ) : ℕ :=
  (if i < 24 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 1 else (if i < 2 then 1 else 0)) else (if i < 4 then 3 else (if i < 5 then 3 else 0))) else (if i < 9 then (if i < 7 then 3 else (if i < 8 then 0 else 2)) else (if i < 10 then 3 else (if i < 11 then 2 else 2)))) else (if i < 18 then (if i < 15 then (if i < 13 then 4 else (if i < 14 then 2 else 2)) else (if i < 16 then 2 else (if i < 17 then 3 else 3))) else (if i < 21 then (if i < 19 then 0 else (if i < 20 then 2 else 3)) else (if i < 22 then 3 else (if i < 23 then 0 else 3))))) else (if i < 36 then (if i < 30 then (if i < 27 then (if i < 25 then 2 else (if i < 26 then 2 else 2)) else (if i < 28 then 2 else (if i < 29 then 2 else 2))) else (if i < 33 then (if i < 31 then 1 else (if i < 32 then 1 else 0)) else (if i < 34 then 0 else (if i < 35 then 3 else 3)))) else (if i < 42 then (if i < 39 then (if i < 37 then 3 else (if i < 38 then 2 else 1)) else (if i < 40 then 1 else (if i < 41 then 3 else 0))) else (if i < 45 then (if i < 43 then 1 else (if i < 44 then 1 else 3)) else (if i < 47 then (if i < 46 then 1 else 0) else (if i < 48 then 3 else 2))))))
private def cBlkIdx (i : ℕ) : ℕ :=
  (if i < 24 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 1 else 0)) else (if i < 4 then 0 else (if i < 5 then 1 else 1))) else (if i < 9 then (if i < 7 then 2 else (if i < 8 then 2 else 0)) else (if i < 10 then 3 else (if i < 11 then 1 else 2)))) else (if i < 18 then (if i < 15 then (if i < 13 then 0 else (if i < 14 then 3 else 4)) else (if i < 16 then 5 else (if i < 17 then 4 else 5))) else (if i < 21 then (if i < 19 then 3 else (if i < 20 then 6 else 6)) else (if i < 22 then 7 else (if i < 23 then 4 else 8))))) else (if i < 36 then (if i < 30 then (if i < 27 then (if i < 25 then 7 else (if i < 26 then 8 else 9)) else (if i < 28 then 10 else (if i < 29 then 11 else 12))) else (if i < 33 then (if i < 31 then 2 else (if i < 32 then 3 else 5)) else (if i < 34 then 6 else (if i < 35 then 9 else 10)))) else (if i < 42 then (if i < 39 then (if i < 37 then 11 else (if i < 38 then 13 else 4)) else (if i < 40 then 5 else (if i < 41 then 12 else 7))) else (if i < 45 then (if i < 43 then 6 else (if i < 44 then 7 else 13)) else (if i < 47 then (if i < 46 then 8 else 8) else (if i < 48 then 14 else 14))))))
private def cBlkT (i : ℕ) : ℤ :=
  (if i < 24 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 75 else (if i < 2 then 167 else 259)) else (if i < 4 then 351 else (if i < 5 then 443 else 535))) else (if i < 9 then (if i < 7 then 627 else (if i < 8 then 719 else 811)) else (if i < 10 then 903 else (if i < 11 then 995 else 1087)))) else (if i < 18 then (if i < 15 then (if i < 13 then 1133 else (if i < 14 then 1179 else 1271)) else (if i < 16 then 1363 else (if i < 17 then 1455 else 1547))) else (if i < 21 then (if i < 19 then 1639 else (if i < 20 then 1731 else 1823)) else (if i < 22 then 1915 else (if i < 23 then 2007 else 2099))))) else (if i < 36 then (if i < 30 then (if i < 27 then (if i < 25 then 2191 else (if i < 26 then 2283 else 2375)) else (if i < 28 then 2467 else (if i < 29 then 2559 else 2651))) else (if i < 33 then (if i < 31 then 2743 else (if i < 32 then 2835 else 2927)) else (if i < 34 then 3019 else (if i < 35 then 3111 else 3203)))) else (if i < 42 then (if i < 39 then (if i < 37 then 3297 else (if i < 38 then 3743 else 3838)) else (if i < 40 then 3930 else (if i < 41 then 4022 else 4114))) else (if i < 45 then (if i < 43 then 4506 else (if i < 44 then 4598 else 4789)) else (if i < 47 then (if i < 46 then 4881 else 4983) else (if i < 48 then 5086 else 5508))))))
private def cBlkLoC (i : ℕ) : ℤ :=
  (if i < 24 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 0 else (-4 : ℤ))) else (if i < 4 then (-1 : ℤ) else (if i < 5 then 0 else (-4 : ℤ)))) else (if i < 9 then (if i < 7 then 0 else (if i < 8 then (-4 : ℤ) else (-4 : ℤ))) else (if i < 10 then 0 else (if i < 11 then 0 else 0)))) else (if i < 18 then (if i < 15 then (if i < 13 then 0 else (if i < 14 then 0 else 0)) else (if i < 16 then 0 else (if i < 17 then (-6 : ℤ) else (-5 : ℤ)))) else (if i < 21 then (if i < 19 then (-10 : ℤ) else (if i < 20 then (-10 : ℤ) else (-5 : ℤ))) else (if i < 22 then (-6 : ℤ) else (if i < 23 then (-14 : ℤ) else (-6 : ℤ)))))) else (if i < 36 then (if i < 30 then (if i < 27 then (if i < 25 then (-13 : ℤ) else (if i < 26 then (-11 : ℤ) else (-9 : ℤ))) else (if i < 28 then (-11 : ℤ) else (if i < 29 then (-9 : ℤ) else (-6 : ℤ)))) else (if i < 33 then (if i < 31 then (-14 : ℤ) else (if i < 32 then (-17 : ℤ) else (-19 : ℤ))) else (if i < 34 then (-18 : ℤ) else (if i < 35 then (-14 : ℤ) else (-16 : ℤ))))) else (if i < 42 then (if i < 39 then (if i < 37 then (-15 : ℤ) else (if i < 38 then (-15 : ℤ) else (-19 : ℤ))) else (if i < 40 then (-21 : ℤ) else (if i < 41 then (-25 : ℤ) else (-30 : ℤ)))) else (if i < 45 then (if i < 43 then (-36 : ℤ) else (if i < 44 then (-36 : ℤ) else (-36 : ℤ))) else (if i < 47 then (if i < 46 then (-37 : ℤ) else (-46 : ℤ)) else (if i < 48 then (-37 : ℤ) else (-45 : ℤ)))))))
private def cBlkHiC (i : ℕ) : ℤ :=
  (if i < 24 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0 else (if i < 2 then 0 else (-4 : ℤ))) else (if i < 4 then 0 else (if i < 5 then 0 else (-4 : ℤ)))) else (if i < 9 then (if i < 7 then 0 else (if i < 8 then (-4 : ℤ) else (-4 : ℤ))) else (if i < 10 then 0 else (if i < 11 then 0 else 0)))) else (if i < 18 then (if i < 15 then (if i < 13 then 0 else (if i < 14 then 0 else 0)) else (if i < 16 then 0 else (if i < 17 then (-6 : ℤ) else (-5 : ℤ)))) else (if i < 21 then (if i < 19 then (-10 : ℤ) else (if i < 20 then (-10 : ℤ) else (-5 : ℤ))) else (if i < 22 then (-6 : ℤ) else (if i < 23 then (-14 : ℤ) else (-6 : ℤ)))))) else (if i < 36 then (if i < 30 then (if i < 27 then (if i < 25 then (-13 : ℤ) else (if i < 26 then (-11 : ℤ) else (-9 : ℤ))) else (if i < 28 then (-11 : ℤ) else (if i < 29 then (-9 : ℤ) else (-6 : ℤ)))) else (if i < 33 then (if i < 31 then (-14 : ℤ) else (if i < 32 then (-17 : ℤ) else (-19 : ℤ))) else (if i < 34 then (-18 : ℤ) else (if i < 35 then (-14 : ℤ) else (-16 : ℤ))))) else (if i < 42 then (if i < 39 then (if i < 37 then (-15 : ℤ) else (if i < 38 then (-15 : ℤ) else (-19 : ℤ))) else (if i < 40 then (-21 : ℤ) else (if i < 41 then (-25 : ℤ) else (-30 : ℤ)))) else (if i < 45 then (if i < 43 then (-36 : ℤ) else (if i < 44 then (-36 : ℤ) else (-36 : ℤ))) else (if i < 47 then (if i < 46 then (-37 : ℤ) else (-46 : ℤ)) else (if i < 48 then (-37 : ℤ) else (-45 : ℤ)))))))
private def cRankX1 (i : ℕ) : ℕ :=
  (if i < 4 then (if i < 2 then (if i < 1 then 2 else 5) else (if i < 3 then 7 else 18)) else (if i < 6 then (if i < 5 then 22 else 32) else (if i < 7 then 33 else (if i < 8 then 41 else 46))))
private def cRankY1 (i : ℕ) : ℕ :=
  (if i < 4 then (if i < 2 then (if i < 1 then 0 else 1) else (if i < 3 then 30 else 31)) else (if i < 6 then (if i < 5 then 38 else 39) else (if i < 7 then 42 else (if i < 8 then 43 else 45))))
private def cRankX2 (i : ℕ) : ℕ :=
  (if i < 7 then (if i < 3 then (if i < 1 then 8 else (if i < 2 then 10 else 11)) else (if i < 5 then (if i < 4 then 13 else 14) else (if i < 6 then 15 else 19))) else (if i < 11 then (if i < 9 then (if i < 8 then 24 else 25) else (if i < 10 then 26 else 27)) else (if i < 13 then (if i < 12 then 28 else 29) else (if i < 14 then 37 else 48))))
private def cRankY2 (i : ℕ) : ℕ :=
  (if i < 7 then (if i < 3 then (if i < 1 then 3 else (if i < 2 then 4 else 6)) else (if i < 5 then (if i < 4 then 9 else 16) else (if i < 6 then 17 else 20))) else (if i < 11 then (if i < 9 then (if i < 8 then 21 else 23) else (if i < 10 then 34 else 35)) else (if i < 13 then (if i < 12 then 36 else 40) else (if i < 14 then 44 else 47))))

private def cExtra2 (i j : ℕ) : ℤ :=
  if j == 0 && (i == 0 || i == 6) then 1 else 0

private def cROff2 (i : ℕ) : ℕ :=
  if cinSBase i || i == 0 || i == 6 then 0 else 1

private def cCOff2 (j : ℕ) : ℤ :=
  if j == 0 then -1 else 0

private def tx1 (i : ℕ) : ℤ := (91 : ℤ) * (22 + cdX1 i * 12) - sumFinZ (fun j => cN1 i j * (cdY1 j : ℤ)) 9
private def cx1 (i : ℕ) : ℤ := -((cdX1 i + cdX1 i * cdX1 i + csigX1 i : ℕ) : ℤ) - sumFinZ (fun j => cDel1 i j * (cdY1 j : ℤ)) 9
private def ty1 (j : ℕ) : ℤ := (91 : ℤ) * (13 + cdY1 j * 12) - sumFinZ (fun i => cN1 i j * (cdX1 i : ℤ)) 9
private def cy1 (j : ℕ) : ℤ := -((cdY1 j * cdY1 j + csigY1 j : ℕ) : ℤ) - sumFinZ (fun i => cDel1 i j * (cdX1 i : ℤ)) 9
private def tx2 (i : ℕ) : ℤ := (91 : ℤ) * (22 + cdX2 i * 12) - sumFinZ (fun j => cN2 i j * (cdY2 j : ℤ)) 15
private def cx2 (i : ℕ) : ℤ := -((cdX2 i + cdX2 i * cdX2 i + csigX2 i : ℕ) : ℤ) - sumFinZ (fun j => cDel2 i j * (cdY2 j : ℤ)) 15
private def ty2 (j : ℕ) : ℤ := (91 : ℤ) * (13 + cdY2 j * 12) - sumFinZ (fun i => cN2 i j * (cdX2 i : ℤ)) 15
private def cy2 (j : ℕ) : ℤ := -((cdY2 j * cdY2 j + csigY2 j : ℕ) : ℤ) - sumFinZ (fun i => cDel2 i j * (cdX2 i : ℤ)) 15

-- Individual pure-kernel `rfl` certificate verifications (zero `native_decide`!)
private lemma hHL_d1 (i : Fin 9) : (∑ j : Fin 15, if ceHL i.val j.val = true then 1 else 0) = cdX1 i.val := by
  rw [sum_fin_eq_sumFinN (fun b => if ceHL i.val b = true then 1 else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 9 (rfl : allFinB (fun a => sumFinN (fun b => if ceHL a b then 1 else 0) 15 == cdX1 a) 9 = true) i.val i.isLt)
private lemma hHL_s1 (i : Fin 9) : (∑ j : Fin 15, if ceHL i.val j.val = true then cdX2 j.val else 0) = csigX1 i.val := by
  rw [sum_fin_eq_sumFinN (fun b => if ceHL i.val b = true then cdX2 b else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 9 (rfl : allFinB (fun a => sumFinN (fun b => if ceHL a b then cdX2 b else 0) 15 == csigX1 a) 9 = true) i.val i.isLt)
private lemma hHL_d2 (j : Fin 15) : (∑ i : Fin 9, if ceHL i.val j.val = true then 1 else 0) = cdX2 j.val := by
  rw [sum_fin_eq_sumFinN (fun a => if ceHL a j.val = true then 1 else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun b => sumFinN (fun a => if ceHL a b then 1 else 0) 9 == cdX2 b) 15 = true) j.val j.isLt)
private lemma hHL_s2 (j : Fin 15) : (∑ i : Fin 9, if ceHL i.val j.val = true then cdX1 i.val else 0) = csigX2 j.val := by
  rw [sum_fin_eq_sumFinN (fun a => if ceHL a j.val = true then cdX1 a else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun b => sumFinN (fun a => if ceHL a b then cdX1 a else 0) 9 == csigX2 b) 15 = true) j.val j.isLt)
private lemma hHR_d1 (i : Fin 9) : (∑ j : Fin 15, if ceHR i.val j.val = true then 1 else 0) = cdY1 i.val := by
  rw [sum_fin_eq_sumFinN (fun b => if ceHR i.val b = true then 1 else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 9 (rfl : allFinB (fun a => sumFinN (fun b => if ceHR a b then 1 else 0) 15 == cdY1 a) 9 = true) i.val i.isLt)
private lemma hHR_s1 (i : Fin 9) : (∑ j : Fin 15, if ceHR i.val j.val = true then cdY2 j.val else 0) = csigY1 i.val := by
  rw [sum_fin_eq_sumFinN (fun b => if ceHR i.val b = true then cdY2 b else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 9 (rfl : allFinB (fun a => sumFinN (fun b => if ceHR a b then cdY2 b else 0) 15 == csigY1 a) 9 = true) i.val i.isLt)
private lemma hHR_d2 (j : Fin 15) : (∑ i : Fin 9, if ceHR i.val j.val = true then 1 else 0) = cdY2 j.val := by
  rw [sum_fin_eq_sumFinN (fun a => if ceHR a j.val = true then 1 else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun b => sumFinN (fun a => if ceHR a b then 1 else 0) 9 == cdY2 b) 15 = true) j.val j.isLt)
private lemma hHR_s2 (j : Fin 15) : (∑ i : Fin 9, if ceHR i.val j.val = true then cdY1 i.val else 0) = csigY2 j.val := by
  rw [sum_fin_eq_sumFinN (fun a => if ceHR a j.val = true then cdY1 a else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun b => sumFinN (fun a => if ceHR a b then cdY1 a else 0) 9 == csigY2 b) 15 = true) j.val j.isLt)

private lemma hSum_dX1 : (∑ i : Fin 9, cdX1 i.val) = 13 := by
  rw [sum_fin_eq_sumFinN (fun a => cdX1 a)]; rfl
private lemma hSum_dX2 : (∑ j : Fin 15, cdX2 j.val) = 13 := by
  rw [sum_fin_eq_sumFinN (fun b => cdX2 b)]; rfl
private lemma hSum_dY1 : (∑ i : Fin 9, cdY1 i.val) = 22 := by
  rw [sum_fin_eq_sumFinN (fun a => cdY1 a)]; rfl
private lemma hSum_dY2 : (∑ j : Fin 15, cdY2 j.val) = 22 := by
  rw [sum_fin_eq_sumFinN (fun b => cdY2 b)]; rfl
private lemma hSBase_cnt : (∑ i : Fin 15, if cinSBase i.val = true then (1 : ℤ) else 0) = 5 := by
  rw [sum_fin_eq_sumFinZ (fun a => if cinSBase a = true then (1 : ℤ) else 0)]; rfl
private lemma hSBase_wt  : (∑ i : Fin 15, if cinSBase i.val = true then (cdX2 i.val : ℤ) else 0) = 0 := by
  rw [sum_fin_eq_sumFinZ (fun a => if cinSBase a = true then (cdX2 a : ℤ) else 0)]; rfl

-- Block 1 row/col sums
private lemma hB1_rN (i : Fin 9) : (∑ j : Fin 9, cN1 i.val j.val) = 546 := by
  rw [sum_fin_eq_sumFinZ (fun b => cN1 i.val b)]; exact beq_iff_eq.mp (allFinB_spec _ 9 (rfl : allFinB (fun a => sumFinZ (fun b => cN1 a b) 9 == 546) 9 = true) i.val i.isLt)
private lemma hB1_rD (i : Fin 9) : (∑ j : Fin 9, cDel1 i.val j.val) = (cdX1 i.val : ℤ) + 1 := by
  rw [sum_fin_eq_sumFinZ (fun b => cDel1 i.val b)]; exact beq_iff_eq.mp (allFinB_spec _ 9 (rfl : allFinB (fun a => sumFinZ (fun b => cDel1 a b) 9 == (cdX1 a : ℤ) + 1) 9 = true) i.val i.isLt)
private lemma hB1_rV (i : Fin 9) : (∑ j : Fin 9, if cisRow1 i.val j.val = true then cV1 i.val j.val else 0) = 0 := by
  rw [sum_fin_eq_sumFinZ (fun b => if cisRow1 i.val b = true then cV1 i.val b else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 9 (rfl : allFinB (fun a => sumFinZ (fun b => if cisRow1 a b then cV1 a b else 0) 9 == 0) 9 = true) i.val i.isLt)
private lemma hB1_rdV (i : Fin 9) : (∑ j : Fin 9, if cisRow1 i.val j.val = true then (cdY1 j.val : ℤ) * cV1 i.val j.val else 0) = 19 := by
  rw [sum_fin_eq_sumFinZ (fun b => if cisRow1 i.val b = true then (cdY1 b : ℤ) * cV1 i.val b else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 9 (rfl : allFinB (fun a => sumFinZ (fun b => if cisRow1 a b then (cdY1 b : ℤ) * cV1 a b else 0) 9 == 19) 9 = true) i.val i.isLt)
private lemma hB1_rE (i : Fin 9) : (∑ j : Fin 9, if cisRow1 i.val j.val = true then cE1 i.val j.val else 0) = 0 := by
  rw [sum_fin_eq_sumFinZ (fun b => if cisRow1 i.val b = true then cE1 i.val b else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 9 (rfl : allFinB (fun a => sumFinZ (fun b => if cisRow1 a b then cE1 a b else 0) 9 == 0) 9 = true) i.val i.isLt)
private lemma hB1_rdE (i : Fin 9) : (∑ j : Fin 9, if cisRow1 i.val j.val = true then (cdY1 j.val : ℤ) * cE1 i.val j.val else 0) = 1 := by
  rw [sum_fin_eq_sumFinZ (fun b => if cisRow1 i.val b = true then (cdY1 b : ℤ) * cE1 i.val b else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 9 (rfl : allFinB (fun a => sumFinZ (fun b => if cisRow1 a b then (cdY1 b : ℤ) * cE1 a b else 0) 9 == 1) 9 = true) i.val i.isLt)

private lemma hB1_cN (j : Fin 9) : (∑ i : Fin 9, cN1 i.val j.val) = 546 := by
  rw [sum_fin_eq_sumFinZ (fun a => cN1 a j.val)]; exact beq_iff_eq.mp (allFinB_spec _ 9 (rfl : allFinB (fun b => sumFinZ (fun a => cN1 a b) 9 == 546) 9 = true) j.val j.isLt)
private lemma hB1_cD (j : Fin 9) : (∑ i : Fin 9, cDel1 i.val j.val) = (cdY1 j.val : ℤ) := by
  rw [sum_fin_eq_sumFinZ (fun a => cDel1 a j.val)]; exact beq_iff_eq.mp (allFinB_spec _ 9 (rfl : allFinB (fun b => sumFinZ (fun a => cDel1 a b) 9 == (cdY1 b : ℤ)) 9 = true) j.val j.isLt)
private lemma hB1_cU (j : Fin 9) : (∑ i : Fin 9, if cisRow1 i.val j.val = true then 0 else cU1 i.val j.val) = 0 := by
  rw [sum_fin_eq_sumFinZ (fun a => if cisRow1 a j.val = true then 0 else cU1 a j.val)]; exact beq_iff_eq.mp (allFinB_spec _ 9 (rfl : allFinB (fun b => sumFinZ (fun a => if cisRow1 a b then 0 else cU1 a b) 9 == 0) 9 = true) j.val j.isLt)
private lemma hB1_cdU (j : Fin 9) : (∑ i : Fin 9, if cisRow1 i.val j.val = true then 0 else (cdX1 i.val : ℤ) * cU1 i.val j.val) = 19 := by
  rw [sum_fin_eq_sumFinZ (fun a => if cisRow1 a j.val = true then 0 else (cdX1 a : ℤ) * cU1 a j.val)]; exact beq_iff_eq.mp (allFinB_spec _ 9 (rfl : allFinB (fun b => sumFinZ (fun a => if cisRow1 a b then 0 else (cdX1 a : ℤ) * cU1 a b) 9 == 19) 9 = true) j.val j.isLt)
private lemma hB1_cF (j : Fin 9) : (∑ i : Fin 9, if cisRow1 i.val j.val = true then 0 else cF1 i.val j.val) = 0 := by
  rw [sum_fin_eq_sumFinZ (fun a => if cisRow1 a j.val = true then 0 else cF1 a j.val)]; exact beq_iff_eq.mp (allFinB_spec _ 9 (rfl : allFinB (fun b => sumFinZ (fun a => if cisRow1 a b then 0 else cF1 a b) 9 == 0) 9 = true) j.val j.isLt)
private lemma hB1_cdF (j : Fin 9) : (∑ i : Fin 9, if cisRow1 i.val j.val = true then 0 else (cdX1 i.val : ℤ) * cF1 i.val j.val) = 1 := by
  rw [sum_fin_eq_sumFinZ (fun a => if cisRow1 a j.val = true then 0 else (cdX1 a : ℤ) * cF1 a j.val)]; exact beq_iff_eq.mp (allFinB_spec _ 9 (rfl : allFinB (fun b => sumFinZ (fun a => if cisRow1 a b then 0 else (cdX1 a : ℤ) * cF1 a b) 9 == 1) 9 = true) j.val j.isLt)

private lemma hB1_cell (i j : Fin 9) :
    let N := cN1 i.val j.val; let dl := cDel1 i.val j.val
    let v := if cisRow1 i.val j.val = true then cV1 i.val j.val else cU1 i.val j.val
    let e := if cisRow1 i.val j.val = true then cE1 i.val j.val else cF1 i.val j.val
    1 ≤ 2 * N * 19 - 91 * |v| ∧
    1 ≤ 2 * (91 - N) * 19 - 91 * |v| ∧
    0 ≤ 2 * (N * 19 * 1 + dl) - (91 * 1 - 1) * |v| - 2 * 9 * |e| ∧
    2 * (N * 19 * 1 + dl + 0) + (91 * 1 - 1) * |v| + 2 * 9 * |e| ≤ 2 * 91 * 19 * 1 := by
  have hchk : allFinB (fun a => allFinB (fun b =>
    let N := cN1 a b; let dl := cDel1 a b
    let v := if cisRow1 a b then cV1 a b else cU1 a b
    let e := if cisRow1 a b then cE1 a b else cF1 a b
    decide (1 ≤ 2 * N * 19 - 91 * |v|) &&
    decide (1 ≤ 2 * (91 - N) * 19 - 91 * |v|) &&
    decide (0 ≤ 2 * (N * 19 * 1 + dl) - (91 * 1 - 1) * |v| - 2 * 9 * |e|) &&
    decide (2 * (N * 19 * 1 + dl + 0) + (91 * 1 - 1) * |v| + 2 * 9 * |e| ≤ 2 * 91 * 19 * 1)) 9) 9 = true := rfl
  have hij := allFinB_spec _ 9 (allFinB_spec _ 9 hchk i.val i.isLt) j.val j.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hij
  exact ⟨hij.1.1.1, hij.1.1.2, hij.1.2, hij.2⟩

-- Block 2 row/col sums
private lemma hB2_rN (i : Fin 15) : (∑ j : Fin 15, cN2 i.val j.val) = 546 := by
  rw [sum_fin_eq_sumFinZ (fun b => cN2 i.val b)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun a => sumFinZ (fun b => cN2 a b) 15 == 546) 15 = true) i.val i.isLt)
private lemma hB2_rD (i : Fin 15) : (∑ j : Fin 15, cDel2 i.val j.val) = (cdX2 i.val : ℤ) + (cROff2 i.val : ℤ) := by
  rw [sum_fin_eq_sumFinZ (fun b => cDel2 i.val b)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun a => sumFinZ (fun b => cDel2 a b) 15 == (cdX2 a : ℤ) + (cROff2 a : ℤ)) 15 = true) i.val i.isLt)
private lemma hB2_rV (i : Fin 15) : (∑ j : Fin 15, if cisRow2 i.val j.val = true then cV2 i.val j.val else 0) = 0 := by
  rw [sum_fin_eq_sumFinZ (fun b => if cisRow2 i.val b = true then cV2 i.val b else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun a => sumFinZ (fun b => if cisRow2 a b then cV2 a b else 0) 15 == 0) 15 = true) i.val i.isLt)
private lemma hB2_rdV (i : Fin 15) : (∑ j : Fin 15, if cisRow2 i.val j.val = true then (cdY2 j.val : ℤ) * cV2 i.val j.val else 0) = 19 := by
  rw [sum_fin_eq_sumFinZ (fun b => if cisRow2 i.val b = true then (cdY2 b : ℤ) * cV2 i.val b else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun a => sumFinZ (fun b => if cisRow2 a b then (cdY2 b : ℤ) * cV2 a b else 0) 15 == 19) 15 = true) i.val i.isLt)
private lemma hB2_rE (i : Fin 15) : (∑ j : Fin 15, if cisRow2 i.val j.val = true then cE2 i.val j.val else 0) = 0 := by
  rw [sum_fin_eq_sumFinZ (fun b => if cisRow2 i.val b = true then cE2 i.val b else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun a => sumFinZ (fun b => if cisRow2 a b then cE2 a b else 0) 15 == 0) 15 = true) i.val i.isLt)
private lemma hB2_rdE (i : Fin 15) : (∑ j : Fin 15, if cisRow2 i.val j.val = true then (cdY2 j.val : ℤ) * cE2 i.val j.val else 0) = 1 := by
  rw [sum_fin_eq_sumFinZ (fun b => if cisRow2 i.val b = true then (cdY2 b : ℤ) * cE2 i.val b else 0)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun a => sumFinZ (fun b => if cisRow2 a b then (cdY2 b : ℤ) * cE2 a b else 0) 15 == 1) 15 = true) i.val i.isLt)

private lemma hB2_cN (j : Fin 15) : (∑ i : Fin 15, cN2 i.val j.val) = 546 := by
  rw [sum_fin_eq_sumFinZ (fun a => cN2 a j.val)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun b => sumFinZ (fun a => cN2 a b) 15 == 546) 15 = true) j.val j.isLt)
private lemma hB2_cD (j : Fin 15) : (∑ i : Fin 15, cDel2 i.val j.val) = (cdY2 j.val : ℤ) + cCOff2 j.val := by
  rw [sum_fin_eq_sumFinZ (fun a => cDel2 a j.val)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun b => sumFinZ (fun a => cDel2 a b) 15 == (cdY2 b : ℤ) + cCOff2 b) 15 = true) j.val j.isLt)
private lemma hB2_cU (j : Fin 15) : (∑ i : Fin 15, if cisRow2 i.val j.val = true then 0 else cU2 i.val j.val) = 0 := by
  rw [sum_fin_eq_sumFinZ (fun a => if cisRow2 a j.val = true then 0 else cU2 a j.val)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun b => sumFinZ (fun a => if cisRow2 a b then 0 else cU2 a b) 15 == 0) 15 = true) j.val j.isLt)
private lemma hB2_cdU (j : Fin 15) : (∑ i : Fin 15, if cisRow2 i.val j.val = true then 0 else (cdX2 i.val : ℤ) * cU2 i.val j.val) = 19 := by
  rw [sum_fin_eq_sumFinZ (fun a => if cisRow2 a j.val = true then 0 else (cdX2 a : ℤ) * cU2 a j.val)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun b => sumFinZ (fun a => if cisRow2 a b then 0 else (cdX2 a : ℤ) * cU2 a b) 15 == 19) 15 = true) j.val j.isLt)
private lemma hB2_cF (j : Fin 15) : (∑ i : Fin 15, if cisRow2 i.val j.val = true then 0 else cF2 i.val j.val) = 0 := by
  rw [sum_fin_eq_sumFinZ (fun a => if cisRow2 a j.val = true then 0 else cF2 a j.val)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun b => sumFinZ (fun a => if cisRow2 a b then 0 else cF2 a b) 15 == 0) 15 = true) j.val j.isLt)
private lemma hB2_cdF (j : Fin 15) : (∑ i : Fin 15, if cisRow2 i.val j.val = true then 0 else (cdX2 i.val : ℤ) * cF2 i.val j.val) = 1 := by
  rw [sum_fin_eq_sumFinZ (fun a => if cisRow2 a j.val = true then 0 else (cdX2 a : ℤ) * cF2 a j.val)]; exact beq_iff_eq.mp (allFinB_spec _ 15 (rfl : allFinB (fun b => sumFinZ (fun a => if cisRow2 a b then 0 else (cdX2 a : ℤ) * cF2 a b) 15 == 1) 15 = true) j.val j.isLt)

private lemma hB2_cell (i j : Fin 15) :
    let N := cN2 i.val j.val; let dl := cDel2 i.val j.val; let ex := cExtra2 i.val j.val
    let v := if cisRow2 i.val j.val = true then cV2 i.val j.val else cU2 i.val j.val
    let e := if cisRow2 i.val j.val = true then cE2 i.val j.val else cF2 i.val j.val
    1 ≤ 2 * N * 19 - 91 * |v| ∧
    1 ≤ 2 * (91 - N) * 19 - 91 * |v| ∧
    0 ≤ 2 * (N * 19 * 1 + dl) - (91 * 1 - 1) * |v| - 2 * 9 * |e| ∧
    2 * (N * 19 * 1 + dl + ex) + (91 * 1 - 1) * |v| + 2 * 9 * |e| ≤ 2 * 91 * 19 * 1 := by
  have hchk : allFinB (fun a => allFinB (fun b =>
    let N := cN2 a b; let dl := cDel2 a b; let ex := cExtra2 a b
    let v := if cisRow2 a b then cV2 a b else cU2 a b
    let e := if cisRow2 a b then cE2 a b else cF2 a b
    decide (1 ≤ 2 * N * 19 - 91 * |v|) &&
    decide (1 ≤ 2 * (91 - N) * 19 - 91 * |v|) &&
    decide (0 ≤ 2 * (N * 19 * 1 + dl) - (91 * 1 - 1) * |v| - 2 * 9 * |e|) &&
    decide (2 * (N * 19 * 1 + dl + ex) + (91 * 1 - 1) * |v| + 2 * 9 * |e| ≤ 2 * 91 * 19 * 1)) 15) 15 = true := rfl
  have hij := allFinB_spec _ 15 (allFinB_spec _ 15 hchk i.val i.isLt) j.val j.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hij
  exact ⟨hij.1.1.1, hij.1.1.2, hij.1.2, hij.2⟩

-- Block ranking, separation, and polynomial sum checks (all pure `rfl`!)
private lemma hRkX1 (i : Fin 9) :
    let r := cRankX1 i.val
    r < 49 ∧ cBlkTag r = 0 ∧ cBlkIdx r = i.val ∧ cBlkT r = tx1 i.val ∧ cBlkLoC r = cx1 i.val ∧ cBlkHiC r = cx1 i.val := by
  have hchk : allFinB (fun a => let r := cRankX1 a
    decide (r < 49) && (cBlkTag r == 0) && (cBlkIdx r == a) &&
    (cBlkT r == tx1 a) && (cBlkLoC r == cx1 a) && (cBlkHiC r == cx1 a)) 9 = true := rfl
  have h := allFinB_spec _ 9 hchk i.val i.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private lemma hRkY1 (j : Fin 9) :
    let r := cRankY1 j.val
    r < 49 ∧ cBlkTag r = 1 ∧ cBlkIdx r = j.val ∧ cBlkT r = ty1 j.val ∧ cBlkLoC r = cy1 j.val ∧ cBlkHiC r = cy1 j.val := by
  have hchk : allFinB (fun a => let r := cRankY1 a
    decide (r < 49) && (cBlkTag r == 1) && (cBlkIdx r == a) &&
    (cBlkT r == ty1 a) && (cBlkLoC r == cy1 a) && (cBlkHiC r == cy1 a)) 9 = true := rfl
  have h := allFinB_spec _ 9 hchk j.val j.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private lemma hRkX2 (i : Fin 15) :
    let r := cRankX2 i.val
    r < 49 ∧ cBlkTag r = 2 ∧ cBlkIdx r = i.val ∧ cBlkT r = tx2 i.val ∧ cBlkLoC r = cx2 i.val ∧ cBlkHiC r = cx2 i.val := by
  have hchk : allFinB (fun a => let r := cRankX2 a
    decide (r < 49) && (cBlkTag r == 2) && (cBlkIdx r == a) &&
    (cBlkT r == tx2 a) && (cBlkLoC r == cx2 a) && (cBlkHiC r == cx2 a)) 15 = true := rfl
  have h := allFinB_spec _ 15 hchk i.val i.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private lemma hRkY2 (j : Fin 15) :
    let r := cRankY2 j.val
    r < 49 ∧ cBlkTag r = 3 ∧ cBlkIdx r = j.val ∧ cBlkT r = ty2 j.val ∧
    cBlkLoC r = cy2 j.val + cCOff2 j.val ∧ cBlkHiC r = cy2 j.val := by
  have hchk : allFinB (fun a => let r := cRankY2 a
    decide (r < 49) && (cBlkTag r == 3) && (cBlkIdx r == a) &&
    (cBlkT r == ty2 a) && (cBlkLoC r == cy2 a + cCOff2 a) && (cBlkHiC r == cy2 a)) 15 = true := rfl
  have h := allFinB_spec _ 15 hchk j.val j.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private lemma hBlkStep (r : ℕ) (hr : r + 1 < 49) :
    let za := cBlkTag r == 4; let zb := cBlkTag (r + 1) == 4
    1 ≤ (2 * (cBlkT (r + 1) - cBlkT r) - (if za then 0 else 91) - (if zb then 0 else 91)) * 19 ∧
    2 * (cBlkT r * 19 * 1 + cBlkHiC r) + (if za then 0 else 1728) + 2 ≤
    2 * (cBlkT (r + 1) * 19 * 1 + cBlkLoC (r + 1)) - (if zb then 0 else 1728) := by
  have hchk : allFinB (fun a =>
    let za := cBlkTag a == 4; let zb := cBlkTag (a + 1) == 4
    decide (1 ≤ (2 * (cBlkT (a + 1) - cBlkT a) - (if za then 0 else (91 : ℤ)) - (if zb then 0 else 91)) * 19) &&
    decide (2 * (cBlkT a * 19 * 1 + cBlkHiC a) + (if za then 0 else (1728 : ℤ)) + 2 ≤
            2 * (cBlkT (a + 1) * 19 * 1 + cBlkLoC (a + 1)) - (if zb then 0 else 1728))) 48 = true := rfl
  have h := allFinB_spec _ 48 hchk r (by omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

private lemma hBlkLoHi (r : ℕ) (hr : r < 49) : cBlkLoC r ≤ cBlkHiC r := by
  have hchk : allFinB (fun a => decide (cBlkLoC a ≤ cBlkHiC a)) 49 = true := rfl
  exact of_decide_eq_true (allFinB_spec _ 49 hchk r hr)

private lemma hSumT :
    (∑ i : Fin 9, tx1 i.val) + (∑ j : Fin 9, ty1 j.val) +
    (∑ i : Fin 15, tx2 i.val) + (∑ j : Fin 15, ty2 j.val) = 114660 := by
  rw [sum_fin_eq_sumFinZ tx1, sum_fin_eq_sumFinZ ty1, sum_fin_eq_sumFinZ tx2, sum_fin_eq_sumFinZ ty2]; rfl

private lemma hSumC :
    (91 : ℤ) * ((∑ i : Fin 9, cx1 i.val) + (∑ j : Fin 9, cy1 j.val) +
    (∑ i : Fin 15, cx2 i.val) + (∑ j : Fin 15, cy2 j.val)) + (1133 - 41) = -56511 := by
  rw [sum_fin_eq_sumFinZ cx1, sum_fin_eq_sumFinZ cy1, sum_fin_eq_sumFinZ cx2, sum_fin_eq_sumFinZ cy2]; rfl

/-! ### Part 6: Concrete Family Construction & Formal Proof for ALL `s : ℕ` -/

private def famT (s : ℕ) : ℕ := 1 + 2 * s
private def famK (s : ℕ) : ℕ := 1729 * famT s
private def famMa (s : ℕ) : ℕ := (91 * famT s - 1) / 2
private def famHalf (s : ℕ) : ℕ := (famK s - 1) / 2
private def famQ (s : ℕ) : ℕ := 950 * famT s

private lemma fam_arith (s : ℕ) :
    0 < famK s ∧
    famK s = 19 * (2 * famMa s + 1) ∧
    famHalf s = famMa s * 19 + 9 ∧
    2 * (famMa s : ℤ) = 91 * ((1 : ℤ) + 2 * s) - 1 ∧
    2 * (famHalf s : ℤ) = (famK s : ℤ) - 1 ∧
    0 < famQ s ∧ famQ s < famK s := by
  unfold famHalf; unfold famK famMa famQ; unfold famT
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private abbrev LType (k : ℕ) := (Fin 9 × Fin k) ⊕ (Fin 15 × Fin k)
private abbrev RType (k : ℕ) := ((Fin 9 × Fin k) ⊕ (Fin 15 × Fin k)) ⊕ Unit
private abbrev VType (k : ℕ) := LType k ⊕ RType k

private def sideL {k : ℕ} : LType k → Bool
  | .inl _ => false
  | .inr _ => true

private def sideR {k : ℕ} : RType k → Bool
  | .inl (.inl _) => false
  | .inl (.inr _) => true
  | .inr ()       => true

private def famHL (k : ℕ) : SimpleGraph (LType k) where
  Adj
    | .inl (i, x), .inr (j, y) => x = y ∧ ceHL i.val j.val = true
    | .inr (j, y), .inl (i, x) => x = y ∧ ceHL i.val j.val = true
    | _, _ => False
  symm := ⟨by rintro (⟨i,x⟩|⟨j,y⟩) (⟨i',x'⟩|⟨j',y'⟩) h <;> exact h⟩
  loopless := ⟨by rintro (⟨i,x⟩|⟨j,y⟩) h <;> exact h⟩

private def famHR (k : ℕ) : SimpleGraph (RType k) where
  Adj
    | .inl (.inl (i, x)), .inl (.inr (j, y)) => x = y ∧ ceHR i.val j.val = true
    | .inl (.inr (j, y)), .inl (.inl (i, x)) => x = y ∧ ceHR i.val j.val = true
    | _, _ => False
  symm := ⟨by rintro ((⟨i,x⟩|⟨j,y⟩)|⟨⟩) ((⟨i',x'⟩|⟨j',y'⟩)|⟨⟩) h <;> exact h⟩
  loopless := ⟨by rintro ((⟨i,x⟩|⟨j,y⟩)|⟨⟩) h <;> exact h⟩

private instance instDecFamHL (k : ℕ) : DecidableRel (famHL k).Adj
  | .inl (i, x), .inr (j, y) => inferInstanceAs (Decidable (x = y ∧ ceHL i.val j.val = true))
  | .inr (j, y), .inl (i, x) => inferInstanceAs (Decidable (x = y ∧ ceHL i.val j.val = true))
  | .inl _, .inl _ => isFalse id
  | .inr _, .inr _ => isFalse id

private instance instDecFamHR (k : ℕ) : DecidableRel (famHR k).Adj
  | .inl (.inl (i, x)), .inl (.inr (j, y)) => inferInstanceAs (Decidable (x = y ∧ ceHR i.val j.val = true))
  | .inl (.inr (j, y)), .inl (.inl (i, x)) => inferInstanceAs (Decidable (x = y ∧ ceHR i.val j.val = true))
  | .inl (.inl _), .inl (.inl _) => isFalse id
  | .inl (.inr _), .inl (.inr _) => isFalse id
  | .inl (.inl _), .inr ()       => isFalse id
  | .inl (.inr _), .inr ()       => isFalse id
  | .inr (), _                   => isFalse id

private def seq1 (s i j : ℕ) (x : Fin (famK s)) : ℤ :=
  let v := if cisRow1 i j = true then cV1 i j else cU1 i j
  let e := if cisRow1 i j = true then cE1 i j else cF1 i j
  cN1 i j * 19 * (famT s : ℤ) + cDel1 i j + aVal 19 (famMa s) x.val * v + bVal 19 9 x.val * e

private def exRow2 (s i j x : ℕ) : ℤ :=
  if j = 0 ∧ i = 0 then (if famK s - famQ s ≤ x then 1 else 0)
  else if j = 0 ∧ i = 6 then (if famQ s ≤ x then 1 else 0)
  else 0

private def exCol2 (s i j y : ℕ) : ℤ :=
  if j = 0 ∧ i = 0 then (if y < famQ s then 1 else 0)
  else if j = 0 ∧ i = 6 then (if famQ s ≤ y then 1 else 0)
  else 0

private def seq2 (s i j : ℕ) (x : Fin (famK s)) : ℤ :=
  let v := if cisRow2 i j = true then cV2 i j else cU2 i j
  let e := if cisRow2 i j = true then cE2 i j else cF2 i j
  cN2 i j * 19 * (famT s : ℤ) + cDel2 i j + aVal 19 (famMa s) x.val * v +
    bVal 19 9 x.val * e + exRow2 s i j x.val

private abbrev cell1 (s i j : ℕ) (x y : Fin (famK s)) : Bool :=
  if cisRow1 i j = true then rsMatZ 0 (seq1 s i j) x y else rsMatZ 0 (seq1 s i j) y x

private abbrev cell2 (s i j : ℕ) (x y : Fin (famK s)) : Bool :=
  let P0 := if j == 0 && i == 6 then famQ s else 0
  if cisRow2 i j = true then rsMatZ P0 (seq2 s i j) x y else rsMatZ 0 (seq2 s i j) y x

private def cStar (s i : ℕ) (x : Fin (famK s)) : Bool :=
  if cinSBase i = true then true
  else if i = 0 then decide (x.val < famK s - famQ s)
  else if i = 6 then decide (x.val < famQ s)
  else false

private abbrev famM (s : ℕ) : LType (famK s) → RType (famK s) → Bool
  | .inl (i, x), .inl (.inl (j, y)) => cell1 s i.val j.val x y
  | .inr (i, x), .inl (.inr (j, y)) => cell2 s i.val j.val x y
  | .inr (i, x), .inr ()            => cStar s i.val x
  | _, _ => false

private abbrev famRawGraph (s : ℕ) : SimpleGraph (VType (famK s)) :=
  zeroOverlapGraph (famHL (famK s)) (famHR (famK s)) (famM s)

private lemma fam_card_L (k : ℕ) : Fintype.card (LType k) = 24 * k := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

private lemma fam_card_R (k : ℕ) : Fintype.card (RType k) = 24 * k + 1 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]; ring

private lemma fam_card_V (k : ℕ) : Fintype.card (VType k) = 48 * k + 1 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]; ring

private lemma fam_bipL (k : ℕ) (u u' : LType k) (h : (famHL k).Adj u u') : sideL u ≠ sideL u' := by
  rcases u with ⟨i,x⟩|⟨j,y⟩ <;> rcases u' with ⟨i',x'⟩|⟨j',y'⟩ <;> simp_all [famHL, sideL]

private lemma fam_bipR (k : ℕ) (v v' : RType k) (h : (famHR k).Adj v v') : sideR v ≠ sideR v' := by
  rcases v with (⟨i,x⟩|⟨j,y⟩)|⟨⟩ <;> rcases v' with (⟨i',x'⟩|⟨j',y'⟩)|⟨⟩ <;> simp_all [famHR, sideR]

private lemma fam_zo (s : ℕ) (u : LType (famK s)) (v : RType (famK s)) (h : famM s u v = true) :
    sideL u = sideR v := by
  rcases u with ⟨i,x⟩|⟨j,y⟩ <;> rcases v with (⟨i',x'⟩|⟨j',y'⟩)|⟨⟩ <;> simp_all [famM, sideL, sideR]

private lemma deg_eq_sum_ite {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : G.degree v = ∑ w : V, if G.Adj v w then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
  congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]

private lemma famHL_deg_inl (k : ℕ) (i : Fin 9) (x : Fin k) :
    (famHL k).degree (.inl (i, x)) = cdX1 i.val := by
  rw [deg_eq_sum_ite, Fintype.sum_sum_type]
  have h0 : (∑ p : Fin 9 × Fin k, if (famHL k).Adj (.inl (i, x)) (.inl p) then 1 else 0) = 0 :=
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
  have h1 : ∀ i : Fin 9, (∑ y : Fin k, if (famHL k).Adj (.inr (j, x)) (.inl (i, y)) then 1 else 0) =
      if ceHL i.val j.val = true then 1 else 0 := fun i => by
    change (∑ y : Fin k, if y = x ∧ ceHL i.val j.val = true then 1 else 0) = _
    cases ceHL i.val j.val <;> simp
  simp_rw [h1]; exact hHL_d2 j

private lemma famHR_deg_y1 (k : ℕ) (i : Fin 9) (x : Fin k) :
    (famHR k).degree (.inl (.inl (i, x))) = cdY1 i.val := by
  rw [deg_eq_sum_ite, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  have h0 : (∑ p : Fin 9 × Fin k, if (famHR k).Adj (.inl (.inl (i, x))) (.inl (.inl p)) then 1 else 0) = 0 :=
    Finset.sum_eq_zero (fun _ _ => ite_eq_right_iff.mpr False.elim)
  have hz : (if (famHR k).Adj (.inl (.inl (i, x))) (.inr ()) then 1 else 0) = 0 :=
    ite_eq_right_iff.mpr False.elim
  rw [h0, zero_add]; change _ + (if (famHR k).Adj (.inl (.inl (i, x))) (.inr ()) then 1 else 0) = _
  rw [hz, add_zero, Fintype.sum_prod_type]
  have h1 : ∀ j : Fin 15, (∑ y : Fin k, if (famHR k).Adj (.inl (.inl (i, x))) (.inl (.inr (j, y))) then 1 else 0) =
      if ceHR i.val j.val = true then 1 else 0 := fun j => by
    change (∑ y : Fin k, if x = y ∧ ceHR i.val j.val = true then 1 else 0) = _
    cases ceHR i.val j.val <;> simp
  simp_rw [h1]; exact hHR_d1 i

private lemma famHR_deg_y2 (k : ℕ) (j : Fin 15) (x : Fin k) :
    (famHR k).degree (.inl (.inr (j, x))) = cdY2 j.val := by
  rw [deg_eq_sum_ite, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  have h0 : (∑ p : Fin 15 × Fin k, if (famHR k).Adj (.inl (.inr (j, x))) (.inl (.inr p)) then 1 else 0) = 0 :=
    Finset.sum_eq_zero (fun _ _ => ite_eq_right_iff.mpr False.elim)
  have hz : (if (famHR k).Adj (.inl (.inr (j, x))) (.inr ()) then 1 else 0) = 0 :=
    ite_eq_right_iff.mpr False.elim
  rw [h0, add_zero]; change _ + (if (famHR k).Adj (.inl (.inr (j, x))) (.inr ()) then 1 else 0) = _
  rw [hz, add_zero, Fintype.sum_prod_type]
  have h1 : ∀ i : Fin 9, (∑ y : Fin k, if (famHR k).Adj (.inl (.inr (j, x))) (.inl (.inl (i, y))) then 1 else 0) =
      if ceHR i.val j.val = true then 1 else 0 := fun i => by
    change (∑ y : Fin k, if y = x ∧ ceHR i.val j.val = true then 1 else 0) = _
    cases ceHR i.val j.val <;> simp
  simp_rw [h1]; exact hHR_d2 j

private lemma famHR_deg_z (k : ℕ) : (famHR k).degree (.inr ()) = 0 := by
  rw [deg_eq_sum_ite]; exact Finset.sum_eq_zero (fun _ _ => ite_eq_right_iff.mpr False.elim)

private lemma famHL_edges (k : ℕ) : (famHL k).edgeFinset.card = 13 * k := by
  have h := (famHL k).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp_rw [famHL_deg_inl, famHL_deg_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm k, ← Finset.sum_mul, hSum_dX1, hSum_dX2] at h
  omega

private lemma famHR_edges (k : ℕ) : (famHR k).edgeFinset.card = 22 * k := by
  have h := (famHR k).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_unique (ι := Unit)] at h
  have h1 : (∑ i : Fin 9, ∑ x : Fin k, (famHR k).degree (.inl (.inl (i, x)))) = 22 * k := by
    simp_rw [famHR_deg_y1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_comm k, ← Finset.sum_mul, hSum_dY1]
  have h2 : (∑ j : Fin 15, ∑ x : Fin k, (famHR k).degree (.inl (.inr (j, x)))) = 22 * k := by
    simp_rw [famHR_deg_y2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_comm k, ← Finset.sum_mul, hSum_dY2]
  rw [h1, h2] at h; change _ + (famHR k).degree (.inr ()) = _ at h; rw [famHR_deg_z] at h; omega

private lemma cell1_sums (s : ℕ) (i j : Fin 9) :
    (∀ x : Fin (famK s), (∑ y : Fin (famK s), if cell1 s i.val j.val x y = true then (1 : ℤ) else 0) =
      if cisRow1 i.val j.val = true then seq1 s i.val j.val x else cN1 i.val j.val * 19 * famT s + cDel1 i.val j.val) ∧
    (∀ y : Fin (famK s), (∑ x : Fin (famK s), if cell1 s i.val j.val x y = true then (1 : ℤ) else 0) =
      if cisRow1 i.val j.val = true then cN1 i.val j.val * 19 * famT s + cDel1 i.val j.val else seq1 s i.val j.val y) := by
  have ⟨hk0, hk, _, h2Ma, _, _, _⟩ := fam_arith s
  have ⟨s1, s2, b1, b2⟩ := hB1_cell i j
  have htZ : (famT s : ℤ) = (1 : ℤ) + 2 * s := by unfold famT; push_cast; ring
  have hkZ : (famK s : ℤ) = 91 * 19 * ((1 : ℤ) + 2 * s) := by unfold famK famT; push_cast; ring
  have hseqB : ∀ x : Fin (famK s), 0 ≤ seq1 s i.val j.val x ∧ seq1 s i.val j.val x ≤ famK s := by
    intro x
    have ⟨ha1, ha2, hb1, hb2⟩ := ab_bounds (h := 9) rfl hk x.isLt
    have hc := cell_val_bounds (Int.natCast_nonneg s) h2Ma s1 s2 b1 b2 ha1 ha2 hb1 hb2 (le_refl 0) (le_refl 0)
    unfold seq1; rw [htZ, hkZ]; simpa only [add_zero] using hc
  have hseqSum : (∑ x : Fin (famK s), seq1 s i.val j.val x) =
      (cN1 i.val j.val * 19 * famT s + cDel1 i.val j.val) * (famK s : ℤ) := by
    unfold seq1
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, sum_aVal_zero (h := 9) rfl hk,
      sum_bVal_zero (h := 9) rfl hk, zero_mul, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  cases hr : cisRow1 i.val j.val
  · constructor
    · intro x; simp only [cell1, hr, Bool.false_eq_true, ↓reduceIte]; exact rsMatZ_col_sum_const hk0 _ hseqB hseqSum x
    · intro y; simp only [cell1, hr, Bool.false_eq_true, ↓reduceIte]; exact rsMatZ_row_sum hk0 0 _ hseqB y
  · constructor
    · intro x; simp only [cell1, hr, ↓reduceIte]; exact rsMatZ_row_sum hk0 0 _ hseqB x
    · intro y; simp only [cell1, hr, ↓reduceIte]; exact rsMatZ_col_sum_const hk0 _ hseqB hseqSum y

private lemma cell2_sums (s : ℕ) (i j : Fin 15) :
    (∀ x : Fin (famK s), (∑ y : Fin (famK s), if cell2 s i.val j.val x y = true then (1 : ℤ) else 0) =
      if cisRow2 i.val j.val = true then seq2 s i.val j.val x else cN2 i.val j.val * 19 * famT s + cDel2 i.val j.val) ∧
    (∀ y : Fin (famK s), (∑ x : Fin (famK s), if cell2 s i.val j.val x y = true then (1 : ℤ) else 0) =
      if cisRow2 i.val j.val = true then
        cN2 i.val j.val * 19 * famT s + cDel2 i.val j.val + exCol2 s i.val j.val y.val
      else seq2 s i.val j.val y) := by
  have ⟨hk0, hk, _, h2Ma, _, hq0, hqk⟩ := fam_arith s
  have ⟨s1, s2, b1, b2⟩ := hB2_cell i j
  have htZ : (famT s : ℤ) = (1 : ℤ) + 2 * s := by unfold famT; push_cast; ring
  have hkZ : (famK s : ℤ) = 91 * 19 * ((1 : ℤ) + 2 * s) := by unfold famK famT; push_cast; ring
  have hseqB : ∀ x : Fin (famK s), 0 ≤ seq2 s i.val j.val x ∧ seq2 s i.val j.val x ≤ famK s := by
    intro x
    have ⟨ha1, ha2, hb1, hb2⟩ := ab_bounds (h := 9) rfl hk x.isLt
    have hex : 0 ≤ exRow2 s i.val j.val x.val ∧ exRow2 s i.val j.val x.val ≤ cExtra2 i.val j.val := by
      unfold exRow2 cExtra2; split_ifs <;> simp_all
    have hc := cell_val_bounds (Int.natCast_nonneg s) h2Ma s1 s2 b1 b2 ha1 ha2 hb1 hb2 hex.1 hex.2
    unfold seq2; rw [htZ, hkZ]; exact hc
  have hbase : (∑ x : Fin (famK s), seq2 s i.val j.val x) =
      (cN2 i.val j.val * 19 * famT s + cDel2 i.val j.val) * (famK s : ℤ) +
      (∑ x : Fin (famK s), exRow2 s i.val j.val x.val) := by
    unfold seq2
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, sum_aVal_zero (h := 9) rfl hk,
      sum_bVal_zero (h := 9) rfl hk, zero_mul, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  by_cases h0 : j.val = 0 ∧ i.val = 0
  · have hrow : cisRow2 i.val j.val = true := by rw [h0.1, h0.2]; rfl
    have hP0 : (if j.val == 0 && i.val == 6 then famQ s else 0) = 0 := by rw [h0.1, h0.2]; rfl
    have hexR : ∀ x, exRow2 s i.val j.val x = if famK s - famQ s ≤ x then 1 else 0 := fun x => by
      simp [exRow2, h0.1, h0.2]
    have hexC : ∀ y, exCol2 s i.val j.val y = if y < famQ s then 1 else 0 := fun y => by
      simp [exCol2, h0.1, h0.2]
    have hsum : (∑ x : Fin (famK s), seq2 s i.val j.val x) =
        (cN2 i.val j.val * 19 * famT s + cDel2 i.val j.val) * famK s + famQ s := by
      rw [hbase]; congr 1; simp_rw [hexR]
      rw [sum_indicator_ge (famK s) (famK s - famQ s) (by omega), show famK s - (famK s - famQ s) = famQ s by omega]
    constructor
    · intro x; simp only [cell2, hrow, hP0, ↓reduceIte]; exact rsMatZ_row_sum hk0 0 _ hseqB x
    · intro y; simp only [cell2, hrow, hP0, hexC, ↓reduceIte]; exact rsMatZ_col_sum_prefix hk0 _ hseqB hqk hsum y
  · by_cases h1 : j.val = 0 ∧ i.val = 6
    · have hrow : cisRow2 i.val j.val = true := by rw [h1.1, h1.2]; rfl
      have hP0 : (if j.val == 0 && i.val == 6 then famQ s else 0) = famQ s := by rw [h1.1, h1.2]; rfl
      have hexR : ∀ x, exRow2 s i.val j.val x = if famQ s ≤ x then 1 else 0 := fun x => by
        simp [exRow2, h1.1, h1.2, show 6 ≠ 0 by omega]
      have hexC : ∀ y, exCol2 s i.val j.val y = if famQ s ≤ y then 1 else 0 := fun y => by
        simp [exCol2, h1.1, h1.2, show 6 ≠ 0 by omega]
      have hsum : (∑ x : Fin (famK s), seq2 s i.val j.val x) =
          (cN2 i.val j.val * 19 * famT s + cDel2 i.val j.val) * famK s + ((famK s - famQ s : ℕ) : ℤ) := by
        rw [hbase]; congr 1; simp_rw [hexR]
        exact sum_indicator_ge (famK s) (famQ s) (le_of_lt hqk)
      constructor
      · intro x; simp only [cell2, hrow, hP0, ↓reduceIte]; exact rsMatZ_row_sum hk0 (famQ s) _ hseqB x
      · intro y; simp only [cell2, hrow, hP0, hexC, ↓reduceIte]; exact rsMatZ_col_sum_suffix hk0 _ hseqB hq0 hqk hsum y
    · have hP0 : (if j.val == 0 && i.val == 6 then famQ s else 0) = 0 := by
        have : (j.val == 0 && i.val == 6) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; tauto
        simp [this]
      have hsum : (∑ x : Fin (famK s), seq2 s i.val j.val x) =
          (cN2 i.val j.val * 19 * famT s + cDel2 i.val j.val) * famK s := by
        rw [hbase]; simp only [exRow2, h0, h1, ↓reduceIte, Finset.sum_const_zero, add_zero]
      cases hr : cisRow2 i.val j.val
      · constructor
        · intro x; simp only [cell2, hr, Bool.false_eq_true, ↓reduceIte]; exact rsMatZ_col_sum_const hk0 _ hseqB hsum x
        · intro y; simp only [cell2, hr, Bool.false_eq_true, ↓reduceIte]; exact rsMatZ_row_sum hk0 0 _ hseqB y
      · constructor
        · intro x; simp only [cell2, hr, hP0, ↓reduceIte]; exact rsMatZ_row_sum hk0 0 _ hseqB x
        · intro y; simp only [cell2, hr, hP0, exCol2, h0, h1, ↓reduceIte, add_zero]; exact rsMatZ_col_sum_const hk0 _ hseqB hsum y

private lemma famM_row_X1 (s : ℕ) (i : Fin 9) (x : Fin (famK s)) :
    (∑ v : RType (famK s), if famM s (.inl (i, x)) v = true then (1 : ℤ) else 0) =
      (6 : ℤ) * famK s + 1 + cdX1 i.val ∧
    (∑ v : RType (famK s), if famM s (.inl (i, x)) v = true then ((famHR (famK s)).degree v : ℤ) else 0) =
      (∑ j : Fin 9, cN1 i.val j.val * (cdY1 j.val : ℤ)) * 19 * famT s +
      (∑ j : Fin 9, cDel1 i.val j.val * (cdY1 j.val : ℤ)) + ((x.val : ℤ) - famHalf s) := by
  have ⟨_, _, hhalf, _, _, _, _⟩ := fam_arith s
  have hrew : ∀ w : Fin 9 → ℤ,
      (∑ j : Fin 9, ∑ y : Fin (famK s), if cell1 s i.val j.val x y = true then w j else 0) =
      (∑ j : Fin 9, cN1 i.val j.val * w j) * 19 * famT s +
      (∑ j : Fin 9, cDel1 i.val j.val * w j) +
      aVal 19 (famMa s) x.val * (∑ j : Fin 9, if cisRow1 i.val j.val = true then w j * cV1 i.val j.val else 0) +
      bVal 19 9 x.val * (∑ j : Fin 9, if cisRow1 i.val j.val = true then w j * cE1 i.val j.val else 0) := by
    intro w
    have h1 : ∀ j : Fin 9, (∑ y : Fin (famK s), if cell1 s i.val j.val x y = true then w j else 0) =
        w j * (∑ y : Fin (famK s), if cell1 s i.val j.val x y = true then (1 : ℤ) else 0) := fun j => by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
    simp_rw [h1, (cell1_sums s i _).1 x, seq1]
    have h2 : ∀ j : Fin 9,
        w j * (if cisRow1 i.val j.val = true then
          cN1 i.val j.val * 19 * famT s + cDel1 i.val j.val +
          aVal 19 (famMa s) x.val * (if cisRow1 i.val j.val = true then cV1 i.val j.val else cU1 i.val j.val) +
          bVal 19 9 x.val * (if cisRow1 i.val j.val = true then cE1 i.val j.val else cF1 i.val j.val)
        else cN1 i.val j.val * 19 * famT s + cDel1 i.val j.val) =
        cN1 i.val j.val * w j * 19 * famT s + cDel1 i.val j.val * w j +
        aVal 19 (famMa s) x.val * (if cisRow1 i.val j.val = true then w j * cV1 i.val j.val else 0) +
        bVal 19 9 x.val * (if cisRow1 i.val j.val = true then w j * cE1 i.val j.val else 0) := fun j => by
      cases cisRow1 i.val j.val <;> simp <;> ring
    simp_rw [h2, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  constructor
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [famM, Bool.false_eq_true, ite_false, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_prod_type]
    have hr1 := hrew (fun _ => 1); simp only [mul_one, one_mul, hB1_rN i, hB1_rD i, hB1_rV i, hB1_rE i] at hr1
    rw [hr1]; unfold famK; push_cast; ring
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [famM, Bool.false_eq_true, ite_false, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_prod_type]; simp_rw [famHR_deg_y1]
    rw [hrew (fun j => (cdY1 j.val : ℤ)), hB1_rdV i, hB1_rdE i]
    have hab : (19 : ℤ) * aVal 19 (famMa s) x.val + bVal 19 9 x.val = (x.val : ℤ) - famHalf s := ab_linear hhalf
    linarith

private lemma famM_col_Y1 (s : ℕ) (j : Fin 9) (y : Fin (famK s)) :
    (∑ u : LType (famK s), if famM s u (.inl (.inl (j, y))) = true then (1 : ℤ) else 0) =
      (6 : ℤ) * famK s + cdY1 j.val ∧
    (∑ u : LType (famK s), if famM s u (.inl (.inl (j, y))) = true then ((famHL (famK s)).degree u : ℤ) else 0) =
      (∑ i : Fin 9, cN1 i.val j.val * (cdX1 i.val : ℤ)) * 19 * famT s +
      (∑ i : Fin 9, cDel1 i.val j.val * (cdX1 i.val : ℤ)) + ((y.val : ℤ) - famHalf s) := by
  have ⟨_, _, hhalf, _, _, _, _⟩ := fam_arith s
  have hrew : ∀ w : Fin 9 → ℤ,
      (∑ i : Fin 9, ∑ x : Fin (famK s), if cell1 s i.val j.val x y = true then w i else 0) =
      (∑ i : Fin 9, cN1 i.val j.val * w i) * 19 * famT s +
      (∑ i : Fin 9, cDel1 i.val j.val * w i) +
      aVal 19 (famMa s) y.val * (∑ i : Fin 9, if cisRow1 i.val j.val = true then 0 else w i * cU1 i.val j.val) +
      bVal 19 9 y.val * (∑ i : Fin 9, if cisRow1 i.val j.val = true then 0 else w i * cF1 i.val j.val) := by
    intro w
    have h1 : ∀ i : Fin 9, (∑ x : Fin (famK s), if cell1 s i.val j.val x y = true then w i else 0) =
        w i * (∑ x : Fin (famK s), if cell1 s i.val j.val x y = true then (1 : ℤ) else 0) := fun i => by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; split_ifs <;> ring
    simp_rw [h1, (cell1_sums s _ j).2 y, seq1]
    have h2 : ∀ i : Fin 9,
        w i * (if cisRow1 i.val j.val = true then cN1 i.val j.val * 19 * famT s + cDel1 i.val j.val
        else cN1 i.val j.val * 19 * famT s + cDel1 i.val j.val +
          aVal 19 (famMa s) y.val * (if cisRow1 i.val j.val = true then cV1 i.val j.val else cU1 i.val j.val) +
          bVal 19 9 y.val * (if cisRow1 i.val j.val = true then cE1 i.val j.val else cF1 i.val j.val)) =
        cN1 i.val j.val * w i * 19 * famT s + cDel1 i.val j.val * w i +
        aVal 19 (famMa s) y.val * (if cisRow1 i.val j.val = true then 0 else w i * cU1 i.val j.val) +
        bVal 19 9 y.val * (if cisRow1 i.val j.val = true then 0 else w i * cF1 i.val j.val) := fun i => by
      cases cisRow1 i.val j.val <;> simp <;> ring
    simp_rw [h2, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  constructor
  · rw [Fintype.sum_sum_type]
    simp only [famM, Bool.false_eq_true, ite_false, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_prod_type]
    have hc1 := hrew (fun _ => 1); simp only [mul_one, one_mul, hB1_cN j, hB1_cD j, hB1_cU j, hB1_cF j] at hc1
    rw [hc1]; unfold famK; push_cast; ring
  · rw [Fintype.sum_sum_type]
    simp only [famM, Bool.false_eq_true, ite_false, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_prod_type]; simp_rw [famHL_deg_inl]
    rw [hrew (fun i => (cdX1 i.val : ℤ)), hB1_cdU j, hB1_cdF j]
    have hab : (19 : ℤ) * aVal 19 (famMa s) y.val + bVal 19 9 y.val = (y.val : ℤ) - famHalf s := ab_linear hhalf
    linarith

private lemma famM_row_X2 (s : ℕ) (i : Fin 15) (x : Fin (famK s)) :
    (∑ v : RType (famK s), if famM s (.inr (i, x)) v = true then (1 : ℤ) else 0) =
      (6 : ℤ) * famK s + 1 + cdX2 i.val ∧
    (∑ v : RType (famK s), if famM s (.inr (i, x)) v = true then ((famHR (famK s)).degree v : ℤ) else 0) =
      (∑ j : Fin 15, cN2 i.val j.val * (cdY2 j.val : ℤ)) * 19 * famT s +
      (∑ j : Fin 15, cDel2 i.val j.val * (cdY2 j.val : ℤ)) + ((x.val : ℤ) - famHalf s) := by
  have ⟨_, _, hhalf, _, _, _, _⟩ := fam_arith s
  have hrow0 : cisRow2 0 0 = true := rfl
  have hrow1 : cisRow2 6 0 = true := rfl
  have hns0 : cinSBase 0 = false := rfl
  have hns1 : cinSBase 6 = false := rfl
  have hdy0 : cdY2 0 = 0 := rfl
  have hrew : ∀ w : Fin 15 → ℤ,
      (∑ j : Fin 15, ∑ y : Fin (famK s), if cell2 s i.val j.val x y = true then w j else 0) =
      (∑ j : Fin 15, cN2 i.val j.val * w j) * 19 * famT s +
      (∑ j : Fin 15, cDel2 i.val j.val * w j) +
      aVal 19 (famMa s) x.val * (∑ j : Fin 15, if cisRow2 i.val j.val = true then w j * cV2 i.val j.val else 0) +
      bVal 19 9 x.val * (∑ j : Fin 15, if cisRow2 i.val j.val = true then w j * cE2 i.val j.val else 0) +
      w ⟨0, by omega⟩ * exRow2 s i.val 0 x.val := by
    intro w
    have h1 : ∀ j : Fin 15, (∑ y : Fin (famK s), if cell2 s i.val j.val x y = true then w j else 0) =
        w j * (∑ y : Fin (famK s), if cell2 s i.val j.val x y = true then (1 : ℤ) else 0) := fun j => by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
    simp_rw [h1, (cell2_sums s i _).1 x, seq2]
    have h2 : ∀ j : Fin 15,
        w j * (if cisRow2 i.val j.val = true then
          cN2 i.val j.val * 19 * famT s + cDel2 i.val j.val +
          aVal 19 (famMa s) x.val * (if cisRow2 i.val j.val = true then cV2 i.val j.val else cU2 i.val j.val) +
          bVal 19 9 x.val * (if cisRow2 i.val j.val = true then cE2 i.val j.val else cF2 i.val j.val) +
          exRow2 s i.val j.val x.val
        else cN2 i.val j.val * 19 * famT s + cDel2 i.val j.val) =
        cN2 i.val j.val * w j * 19 * famT s + cDel2 i.val j.val * w j +
        aVal 19 (famMa s) x.val * (if cisRow2 i.val j.val = true then w j * cV2 i.val j.val else 0) +
        bVal 19 9 x.val * (if cisRow2 i.val j.val = true then w j * cE2 i.val j.val else 0) +
        w j * exRow2 s i.val j.val x.val := by
      intro j
      cases hr : cisRow2 i.val j.val
      · have hex0 : exRow2 s i.val j.val x.val = 0 := by
          by_cases h0 : j.val = 0 ∧ i.val = 0
          · rw [h0.1, h0.2, hrow0] at hr; exact Bool.noConfusion hr
          · by_cases h1 : j.val = 0 ∧ i.val = 6
            · rw [h1.1, h1.2, hrow1] at hr; exact Bool.noConfusion hr
            · simp only [exRow2, h0, h1, ↓reduceIte]
        simp only [hex0, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]; ring
      · simp; ring
    simp_rw [h2, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · intro j _ hjn; have : j.val ≠ 0 := fun e => hjn (Fin.ext e); simp [exRow2, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  constructor
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    simp only [famM, Bool.false_eq_true, ite_false, Finset.sum_const_zero, zero_add]
    rw [Fintype.sum_prod_type]
    have hr1 := hrew (fun _ => 1); simp only [mul_one, one_mul, hB2_rN i, hB2_rD i, hB2_rV i, hB2_rE i] at hr1
    rw [hr1]
    have hex1 : (cROff2 i.val : ℤ) + exRow2 s i.val 0 x.val + (if cStar s i.val x = true then 1 else 0) = 1 := by
      unfold cROff2 exRow2 cStar
      by_cases hi0 : i.val = 0
      · simp [hi0, hns0]; split_ifs <;> omega
      · by_cases hi1 : i.val = 6
        · simp [hi1, hns1]; split_ifs <;> omega
        · cases cinSBase i.val <;> simp [hi0, hi1]
    have hkZ : (famK s : ℤ) = 91 * 19 * famT s := by unfold famK; push_cast; ring
    linarith
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    simp only [famM, Bool.false_eq_true, ite_false, Finset.sum_const_zero, zero_add]
    rw [Fintype.sum_prod_type]; simp_rw [famHR_deg_y2]
    change _ + (if cStar s i.val x = true then ((famHR (famK s)).degree (.inr ()) : ℤ) else 0) = _
    rw [famHR_deg_z]; simp only [Nat.cast_zero, ite_self, add_zero]
    rw [hrew (fun j => (cdY2 j.val : ℤ)), hB2_rdV i, hB2_rdE i, hdy0]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hab : (19 : ℤ) * aVal 19 (famMa s) x.val + bVal 19 9 x.val = (x.val : ℤ) - famHalf s := ab_linear hhalf
    linarith

private lemma famM_col_Y2 (s : ℕ) (j : Fin 15) (y : Fin (famK s)) :
    (∑ u : LType (famK s), if famM s u (.inl (.inr (j, y))) = true then (1 : ℤ) else 0) =
      (6 : ℤ) * famK s + cdY2 j.val ∧
    (∑ u : LType (famK s), if famM s u (.inl (.inr (j, y))) = true then ((famHL (famK s)).degree u : ℤ) else 0) =
      (∑ i : Fin 15, cN2 i.val j.val * (cdX2 i.val : ℤ)) * 19 * famT s +
      (∑ i : Fin 15, cDel2 i.val j.val * (cdX2 i.val : ℤ)) + ((y.val : ℤ) - famHalf s) +
      (if j.val = 0 then (if famQ s ≤ y.val then 1 else 0) else 0) := by
  have ⟨_, _, hhalf, _, _, _, _⟩ := fam_arith s
  have hrow0 : cisRow2 0 0 = true := rfl
  have hrow1 : cisRow2 6 0 = true := rfl
  have hd0 : cdX2 0 = 0 := rfl
  have hd1 : cdX2 6 = 1 := rfl
  have hrew : ∀ w : Fin 15 → ℤ,
      (∑ i : Fin 15, ∑ x : Fin (famK s), if cell2 s i.val j.val x y = true then w i else 0) =
      (∑ i : Fin 15, cN2 i.val j.val * w i) * 19 * famT s +
      (∑ i : Fin 15, cDel2 i.val j.val * w i) +
      aVal 19 (famMa s) y.val * (∑ i : Fin 15, if cisRow2 i.val j.val = true then 0 else w i * cU2 i.val j.val) +
      bVal 19 9 y.val * (∑ i : Fin 15, if cisRow2 i.val j.val = true then 0 else w i * cF2 i.val j.val) +
      (if j.val = 0 then
        w ⟨0, by omega⟩ * (if y.val < famQ s then 1 else 0) +
        w ⟨6, by omega⟩ * (if famQ s ≤ y.val then 1 else 0)
      else 0) := by
    intro w
    have h1 : ∀ i : Fin 15, (∑ x : Fin (famK s), if cell2 s i.val j.val x y = true then w i else 0) =
        w i * (∑ x : Fin (famK s), if cell2 s i.val j.val x y = true then (1 : ℤ) else 0) := fun i => by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; split_ifs <;> ring
    simp_rw [h1, (cell2_sums s _ j).2 y, seq2]
    have h2 : ∀ i : Fin 15,
        w i * (if cisRow2 i.val j.val = true then
          cN2 i.val j.val * 19 * famT s + cDel2 i.val j.val + exCol2 s i.val j.val y.val
        else cN2 i.val j.val * 19 * famT s + cDel2 i.val j.val +
          aVal 19 (famMa s) y.val * (if cisRow2 i.val j.val = true then cV2 i.val j.val else cU2 i.val j.val) +
          bVal 19 9 y.val * (if cisRow2 i.val j.val = true then cE2 i.val j.val else cF2 i.val j.val) +
          exRow2 s i.val j.val y.val) =
        cN2 i.val j.val * w i * 19 * famT s + cDel2 i.val j.val * w i +
        aVal 19 (famMa s) y.val * (if cisRow2 i.val j.val = true then 0 else w i * cU2 i.val j.val) +
        bVal 19 9 y.val * (if cisRow2 i.val j.val = true then 0 else w i * cF2 i.val j.val) +
        w i * exCol2 s i.val j.val y.val := by
      intro i
      cases hr : cisRow2 i.val j.val
      · have hexR : exRow2 s i.val j.val y.val = 0 := by
          by_cases h0 : j.val = 0 ∧ i.val = 0
          · rw [h0.1, h0.2, hrow0] at hr; exact Bool.noConfusion hr
          · by_cases h1 : j.val = 0 ∧ i.val = 6
            · rw [h1.1, h1.2, hrow1] at hr; exact Bool.noConfusion hr
            · simp only [exRow2, h0, h1, ↓reduceIte]
        have hexC : exCol2 s i.val j.val y.val = 0 := by
          by_cases h0 : j.val = 0 ∧ i.val = 0
          · rw [h0.1, h0.2, hrow0] at hr; exact Bool.noConfusion hr
          · by_cases h1 : j.val = 0 ∧ i.val = 6
            · rw [h1.1, h1.2, hrow1] at hr; exact Bool.noConfusion hr
            · simp only [exCol2, h0, h1, ↓reduceIte]
        simp only [hexR, hexC, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]; ring
      · simp; ring
    simp_rw [h2, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    congr 1
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte]
      set a0 : Fin 15 := ⟨0, by omega⟩
      set a1 : Fin 15 := ⟨6, by omega⟩
      have hne : a0 ≠ a1 := by simp [a0, a1, Fin.ext_iff]
      rw [← Finset.sum_subset (Finset.subset_univ {a0, a1}) (fun i _ hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, a0, a1] at hi
        simp [exCol2, hi.1, hi.2])]
      rw [Finset.sum_pair hne]
      have he0 : exCol2 s a0.val 0 y.val = if y.val < famQ s then 1 else 0 := by simp [exCol2, a0]
      have he1 : exCol2 s a1.val 0 y.val = if famQ s ≤ y.val then 1 else 0 := by simp [exCol2, a1]
      rw [he0, he1]
    · simp only [hj, ↓reduceIte]; apply Finset.sum_eq_zero; intro i _; simp [exCol2, hj]
  constructor
  · rw [Fintype.sum_sum_type]
    simp only [famM, Bool.false_eq_true, ite_false, Finset.sum_const_zero, zero_add]
    rw [Fintype.sum_prod_type]
    have hc1 := hrew (fun _ => 1); simp only [mul_one, one_mul, hB2_cN j, hB2_cD j, hB2_cU j, hB2_cF j] at hc1
    rw [hc1]
    have hex : cCOff2 j.val + (if j.val = 0 then
        (if y.val < famQ s then (1 : ℤ) else 0) + (if famQ s ≤ y.val then 1 else 0) else 0) = 0 := by
      unfold cCOff2; by_cases hj : j.val = 0 <;> simp [hj]; split_ifs <;> omega
    have hkZ : (famK s : ℤ) = 91 * 19 * famT s := by unfold famK; push_cast; ring
    linarith
  · rw [Fintype.sum_sum_type]
    simp only [famM, Bool.false_eq_true, ite_false, Finset.sum_const_zero, zero_add]
    rw [Fintype.sum_prod_type]; simp_rw [famHL_deg_inr]
    rw [hrew (fun i => (cdX2 i.val : ℤ)), hB2_cdU j, hB2_cdF j]
    simp only [hd0, hd1, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add]
    have hab : (19 : ℤ) * aVal 19 (famMa s) y.val + bVal 19 9 y.val = (y.val : ℤ) - famHalf s := ab_linear hhalf
    linarith

private lemma famM_col_Z (s : ℕ) :
    (∑ u : LType (famK s), if famM s u (.inr ()) = true then (1 : ℤ) else 0) = (6 : ℤ) * famK s ∧
    (∑ u : LType (famK s), if famM s u (.inr ()) = true then ((famHL (famK s)).degree u : ℤ) else 0) =
      (13 : ℤ) * famK s - (1133 : ℤ) * 19 * famT s := by
  have ⟨_, _, _, _, _, _, hqk⟩ := fam_arith s
  have hns0 : cinSBase 0 = false := rfl
  have hns1 : cinSBase 6 = false := rfl
  have hd0 : cdX2 0 = 0 := rfl
  have hd1 : cdX2 6 = 1 := rfl
  have hrew : ∀ w : Fin 15 → ℤ,
      (∑ i : Fin 15, ∑ x : Fin (famK s), if cStar s i.val x = true then w i else 0) =
      (∑ i : Fin 15, if cinSBase i.val = true then w i else 0) * (famK s : ℤ) +
      w ⟨0, by omega⟩ * ((famK s - famQ s : ℕ) : ℤ) +
      w ⟨6, by omega⟩ * (famQ s : ℤ) := by
    intro w
    set a0 : Fin 15 := ⟨0, by omega⟩
    set a1 : Fin 15 := ⟨6, by omega⟩
    have hpt : ∀ i : Fin 15, (∑ x : Fin (famK s), if cStar s i.val x = true then w i else 0) =
        (if cinSBase i.val = true then w i * famK s else 0) +
        (if i = a0 then w i * ((famK s - famQ s : ℕ) : ℤ) else 0) +
        (if i = a1 then w i * famQ s else 0) := by
      intro i
      have hmul : (∑ x : Fin (famK s), if cStar s i.val x = true then w i else 0) =
          w i * (∑ x : Fin (famK s), if cStar s i.val x = true then (1 : ℤ) else 0) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; split_ifs <;> ring
      rw [hmul]
      by_cases h0 : i = a0
      · subst h0
        have hne : a0 ≠ a1 := by simp [a0, a1, Fin.ext_iff]
        simp only [cStar, a0, hns0, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, hne, zero_add, add_zero]
        rw [sum_indicator_lt (famK s) (famK s - famQ s) (by omega)]
      · by_cases h1 : i = a1
        · subst h1
          simp only [cStar, a1, hns1, Bool.false_eq_true, ↓reduceIte, show 6 ≠ 0 by omega,
            decide_eq_true_eq, h0, zero_add]
          rw [sum_indicator_lt (famK s) (famQ s) (le_of_lt hqk)]
        · have hn0 : i.val ≠ 0 := fun e => h0 (Fin.ext e)
          have hn1 : i.val ≠ 6 := fun e => h1 (Fin.ext e)
          cases hs : cinSBase i.val <;> simp [cStar, hs, h0, h1, hn0, hn1, mul_comm]
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
    congr 2; apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
  constructor
  · rw [Fintype.sum_sum_type]
    simp only [famM, Bool.false_eq_true, ite_false, Finset.sum_const_zero, zero_add]
    rw [Fintype.sum_prod_type]
    have hz1 := hrew (fun _ => 1); simp only [hSBase_cnt, one_mul] at hz1; rw [hz1]
    have hsub : ((famK s - famQ s : ℕ) : ℤ) = (famK s : ℤ) - famQ s := by omega
    linarith
  · rw [Fintype.sum_sum_type]
    simp only [famM, Bool.false_eq_true, ite_false, Finset.sum_const_zero, zero_add]
    rw [Fintype.sum_prod_type]; simp_rw [famHL_deg_inr]
    rw [hrew (fun i => (cdX2 i.val : ℤ)), hSBase_wt, hd0, hd1]
    simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, add_zero]
    unfold famK famQ; push_cast; ring

private lemma famRaw_regular (s : ℕ) : (famRawGraph s).IsRegularOfDegree (18 * famK s) := by
  intro w
  suffices h : ((famRawGraph s).degree w : ℤ) = (18 * famK s : ℕ) by omega
  rcases w with (⟨i,x⟩|⟨i,x⟩)|((⟨j,y⟩|⟨j,y⟩)|⟨⟩)
  · rw [zeroOverlapGraph_degree_inl, famHL_deg_inl, fam_card_R, (famM_row_X1 s i x).1]; push_cast; ring
  · rw [zeroOverlapGraph_degree_inl, famHL_deg_inr, fam_card_R, (famM_row_X2 s i x).1]; push_cast; ring
  · rw [zeroOverlapGraph_degree_inr, famHR_deg_y1, fam_card_L, (famM_col_Y1 s j y).1]; push_cast; ring
  · rw [zeroOverlapGraph_degree_inr, famHR_deg_y2, fam_card_L, (famM_col_Y2 s j y).1]; push_cast; ring
  · rw [zeroOverlapGraph_degree_inr, famHR_deg_z, fam_card_L, (famM_col_Z s).1]; push_cast; ring

private lemma famRaw_connected (s : ℕ) : (famRawGraph s).Connected := by
  have ⟨hk0, _, _, _, _, _, _⟩ := fam_arith s
  set x0 : Fin (famK s) := ⟨0, hk0⟩
  set u1 : LType (famK s) := .inl (⟨0, by omega⟩, x0)
  set u2 : LType (famK s) := .inr (⟨0, by omega⟩, x0)
  set v2 : RType (famK s) := .inr ()
  have hex : ∃ p : Fin 9 × Fin (famK s), famM s u1 (.inl (.inl p)) = false := by
    by_contra hall; push Not at hall
    have hallT : ∀ p : Fin 9 × Fin (famK s), famM s u1 (.inl (.inl p)) = true := fun p => by
      cases h : famM s u1 (.inl (.inl p)); exact absurd h (hall p); rfl
    have hsum := (famM_row_X1 s ⟨0, by omega⟩ x0).1
    change (∑ v : RType (famK s), if famM s u1 v = true then (1 : ℤ) else 0) = _ at hsum
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hsum
    have h1 : (∑ p : Fin 9 × Fin (famK s), if famM s u1 (.inl (.inl p)) = true then (1 : ℤ) else 0) =
        (9 : ℤ) * famK s := by
      simp only [hallT, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, mul_one]; push_cast; ring
    have h2 : (∑ p : Fin 15 × Fin (famK s), if famM s u1 (.inl (.inr p)) = true then (1 : ℤ) else 0) = 0 := by
      simp [u1, famM]
    have h3 : (∑ _ : Unit, if famM s u1 (.inr ()) = true then (1 : ℤ) else 0) = 0 := by
      simp [u1, famM]
    rw [h1, h2, h3] at hsum
    have hd0 : cdX1 0 = 0 := rfl
    have hkb : 1729 ≤ famK s := by unfold famK famT; omega
    dsimp only at hsum; rw [hd0] at hsum; omega
  rcases hex with ⟨p, hp⟩
  exact zeroOverlapGraph_connected _ _ (famM s) sideL sideR (fam_zo s)
    u1 u2 (.inl (.inl p)) v2 rfl rfl rfl rfl hp

private lemma famRaw_td_exact (s : ℕ) :
    (∀ (i : Fin 9) (x : Fin (famK s)),
      (triangleDegree (famRawGraph s) (.inl (.inl (i, x))) : ℤ) =
        tx1 i.val * 19 * famT s + cx1 i.val - ((x.val : ℤ) - famHalf s)) ∧
    (∀ (j : Fin 9) (y : Fin (famK s)),
      (triangleDegree (famRawGraph s) (.inr (.inl (.inl (j, y)))) : ℤ) =
        ty1 j.val * 19 * famT s + cy1 j.val - ((y.val : ℤ) - famHalf s)) ∧
    (∀ (i : Fin 15) (x : Fin (famK s)),
      (triangleDegree (famRawGraph s) (.inl (.inr (i, x))) : ℤ) =
        tx2 i.val * 19 * famT s + cx2 i.val - ((x.val : ℤ) - famHalf s)) ∧
    (∀ (j : Fin 15) (y : Fin (famK s)),
      (triangleDegree (famRawGraph s) (.inr (.inl (.inr (j, y)))) : ℤ) =
        ty2 j.val * 19 * famT s + cy2 j.val - ((y.val : ℤ) - famHalf s) -
          (if j.val = 0 then (if famQ s ≤ y.val then 1 else 0) else 0)) ∧
    ((triangleDegree (famRawGraph s) (.inr (.inr ())) : ℤ) = (1133 : ℤ) * 19 * famT s) := by
  have hkZ : (famK s : ℤ) = 91 * 19 * famT s := by unfold famK; push_cast; ring
  have hcastSum : ∀ {n : ℕ} (P : Fin n → Bool) (f : Fin n → ℕ) (t : ℕ),
      (∑ a : Fin n, if P a = true then f a else 0) = t →
      (∑ a : Fin n, if P a = true then (f a : ℤ) else 0) = (t : ℤ) := by
    intro n P f t ht
    have := congrArg (Nat.cast (R := ℤ)) ht; push_cast at this; exact this
  refine ⟨fun i x => ?_, fun j y => ?_, fun i x => ?_, fun j y => ?_, ?_⟩
  · rw [zeroOverlapGraph_triangleDegree_inl _ _ _ sideL sideR (fam_bipL _) (fam_bipR _) (fam_zo s)]
    rw [famHR_edges, famHL_deg_inl, fam_card_R, (famM_row_X1 s i x).1, (famM_row_X1 s i x).2]
    have hsig : (∑ u' : LType (famK s), if (famHL (famK s)).Adj (.inl (i, x)) u' then
        ∑ v : RType (famK s), if famM s u' v = true then (1 : ℤ) else 0 else 0) =
        (cdX1 i.val : ℤ) * ((6 : ℤ) * famK s + 1) + csigX1 i.val := by
      rw [Fintype.sum_sum_type]
      have h0 : (∑ p : Fin 9 × Fin (famK s), if (famHL (famK s)).Adj (.inl (i, x)) (.inl p) then
          ∑ v : RType (famK s), if famM s (.inl p) v = true then (1 : ℤ) else 0 else 0) = 0 :=
        Finset.sum_eq_zero (fun _ _ => ite_eq_right_iff.mpr False.elim)
      rw [h0, zero_add, Fintype.sum_prod_type]
      have h1 : ∀ l : Fin 15,
          (∑ y : Fin (famK s), if (famHL (famK s)).Adj (.inl (i, x)) (.inr (l, y)) then
            ∑ v, if famM s (.inr (l, y)) v = true then (1 : ℤ) else 0 else 0) =
          (if ceHL i.val l.val = true then (1 : ℤ) else 0) * ((6 : ℤ) * famK s + 1) +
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
    rw [famHL_edges, famHR_deg_y1, fam_card_L, (famM_col_Y1 s j y).1, (famM_col_Y1 s j y).2]
    have hsig : (∑ v' : RType (famK s), if (famHR (famK s)).Adj (.inl (.inl (j, y))) v' then
        ∑ u : LType (famK s), if famM s u v' = true then (1 : ℤ) else 0 else 0) =
        (cdY1 j.val : ℤ) * ((6 : ℤ) * famK s) + csigY1 j.val := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
      have h0 : (∑ p : Fin 9 × Fin (famK s), if (famHR (famK s)).Adj (.inl (.inl (j, y))) (.inl (.inl p)) then
          ∑ u : LType (famK s), if famM s u (.inl (.inl p)) = true then (1 : ℤ) else 0 else 0) = 0 :=
        Finset.sum_eq_zero (fun _ _ => ite_eq_right_iff.mpr False.elim)
      have hz : (if (famHR (famK s)).Adj (.inl (.inl (j, y))) (.inr ()) then
          ∑ u : LType (famK s), if famM s u (.inr ()) = true then (1 : ℤ) else 0 else 0) = 0 :=
        ite_eq_right_iff.mpr False.elim
      rw [h0, zero_add]; change _ + (if (famHR (famK s)).Adj (.inl (.inl (j, y))) (.inr ()) then _ else 0) = _
      rw [hz, add_zero, Fintype.sum_prod_type]
      have h1 : ∀ l : Fin 15,
          (∑ z : Fin (famK s), if (famHR (famK s)).Adj (.inl (.inl (j, y))) (.inl (.inr (l, z))) then
            ∑ u, if famM s u (.inl (.inr (l, z))) = true then (1 : ℤ) else 0 else 0) =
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
        ∑ v : RType (famK s), if famM s u' v = true then (1 : ℤ) else 0 else 0) =
        (cdX2 i.val : ℤ) * ((6 : ℤ) * famK s + 1) + csigX2 i.val := by
      rw [Fintype.sum_sum_type]
      have h0 : (∑ p : Fin 15 × Fin (famK s), if (famHL (famK s)).Adj (.inr (i, x)) (.inr p) then
          ∑ v : RType (famK s), if famM s (.inr p) v = true then (1 : ℤ) else 0 else 0) = 0 :=
        Finset.sum_eq_zero (fun _ _ => ite_eq_right_iff.mpr False.elim)
      rw [h0, add_zero, Fintype.sum_prod_type]
      have h1 : ∀ l : Fin 9,
          (∑ y : Fin (famK s), if (famHL (famK s)).Adj (.inr (i, x)) (.inl (l, y)) then
            ∑ v, if famM s (.inl (l, y)) v = true then (1 : ℤ) else 0 else 0) =
          (if ceHL l.val i.val = true then (1 : ℤ) else 0) * ((6 : ℤ) * famK s + 1) +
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
    rw [famHL_edges, famHR_deg_y2, fam_card_L, (famM_col_Y2 s j y).1, (famM_col_Y2 s j y).2]
    have hsig : (∑ v' : RType (famK s), if (famHR (famK s)).Adj (.inl (.inr (j, y))) v' then
        ∑ u : LType (famK s), if famM s u v' = true then (1 : ℤ) else 0 else 0) =
        (cdY2 j.val : ℤ) * ((6 : ℤ) * famK s) + csigY2 j.val := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
      have h0 : (∑ p : Fin 15 × Fin (famK s), if (famHR (famK s)).Adj (.inl (.inr (j, y))) (.inl (.inr p)) then
          ∑ u : LType (famK s), if famM s u (.inl (.inr p)) = true then (1 : ℤ) else 0 else 0) = 0 :=
        Finset.sum_eq_zero (fun _ _ => ite_eq_right_iff.mpr False.elim)
      have hz : (if (famHR (famK s)).Adj (.inl (.inr (j, y))) (.inr ()) then
          ∑ u : LType (famK s), if famM s u (.inr ()) = true then (1 : ℤ) else 0 else 0) = 0 :=
        ite_eq_right_iff.mpr False.elim
      rw [h0, add_zero]; change _ + (if (famHR (famK s)).Adj (.inl (.inr (j, y))) (.inr ()) then _ else 0) = _
      rw [hz, add_zero, Fintype.sum_prod_type]
      have h1 : ∀ l : Fin 9,
          (∑ z : Fin (famK s), if (famHR (famK s)).Adj (.inl (.inr (j, y))) (.inl (.inl (l, z))) then
            ∑ u, if famM s u (.inl (.inl (l, z))) = true then (1 : ℤ) else 0 else 0) =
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
  · rw [zeroOverlapGraph_triangleDegree_inr _ _ _ sideL sideR (fam_bipL _) (fam_bipR _) (fam_zo s)]
    rw [famHL_edges, famHR_deg_z, (famM_col_Z s).2]
    have h0 : (∑ v' : RType (famK s), if (famHR (famK s)).Adj (.inr ()) v' then
        ∑ u : LType (famK s), if famM s u v' = true then (1 : ℤ) else 0 else 0) = 0 :=
      Finset.sum_eq_zero (fun _ _ => ite_eq_right_iff.mpr False.elim)
    rw [h0]; push_cast; ring

private def blkOf {k : ℕ} : VType k → ℕ
  | .inl (.inl (i, _))        => cRankX1 i.val
  | .inl (.inr (i, _))        => cRankX2 i.val
  | .inr (.inl (.inl (j, _))) => cRankY1 j.val
  | .inr (.inl (.inr (j, _))) => cRankY2 j.val
  | .inr (.inr ())            => 12

private def blkLo (s r : ℕ) : ℤ :=
  cBlkT r * 19 * famT s + cBlkLoC r - (if cBlkTag r == 4 then 0 else famHalf s)

private def blkHi (s r : ℕ) : ℤ :=
  cBlkT r * 19 * famT s + cBlkHiC r + (if cBlkTag r == 4 then 0 else famHalf s)

private lemma famRaw_k3Irregular (s : ℕ) : IsK3Irregular (famRawGraph s) := by
  have ⟨_, _, _, _, h2h, _, _⟩ := fam_arith s
  have htd := famRaw_td_exact s
  have hstep : ∀ r, r + 1 < 49 → blkHi s r < blkLo s (r + 1) := by
    intro r hr
    have ⟨hsl, h0⟩ := hBlkStep r hr
    have htZ : (famT s : ℤ) = (1 : ℤ) + 2 * s := by unfold famT; push_cast; ring
    have h2hZ : 2 * (famHalf s : ℤ) = 1729 * ((1 : ℤ) + 2 * s) - 1 := by
      rw [h2h]; unfold famK famT; push_cast; ring
    have hg : 0 ≤ 2 * (s : ℤ) * ((2 * (cBlkT (r + 1) - cBlkT r) -
        (if cBlkTag r == 4 then 0 else 91) - (if cBlkTag (r + 1) == 4 then 0 else 91)) * 19) :=
      mul_nonneg (by omega) (by linarith)
    unfold blkHi blkLo; rw [htZ]
    cases ha : (cBlkTag r == 4) <;> cases hb : (cBlkTag (r + 1) == 4) <;>
      simp only [ha, hb, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero] at hsl h0 hg ⊢ <;> linarith
  have hsep : ∀ r1 r2, r1 < r2 → r2 < 49 → blkHi s r1 < blkLo s r2 := by
    intro r1 r2 hlt h2
    have hloHi : ∀ r < 49, blkLo s r ≤ blkHi s r := fun r hr => by
      have := hBlkLoHi r hr; unfold blkLo blkHi; split_ifs <;> omega
    have hind : ∀ d, r1 + d + 1 < 49 → blkHi s r1 < blkLo s (r1 + d + 1) := by
      intro d; induction d with
      | zero => exact hstep r1
      | succ d' ih => intro h; exact lt_trans (lt_of_lt_of_le (ih (by omega)) (hloHi _ (by omega))) (hstep _ h)
    have := hind (r2 - r1 - 1) (by omega)
    rwa [show r1 + (r2 - r1 - 1) + 1 = r2 by omega] at this
  have hZtag : cBlkTag 12 = 4 := rfl
  have hZT   : cBlkT 12 = 1133 := rfl
  have hZlo  : cBlkLoC 12 = 0 := rfl
  have hZhi  : cBlkHiC 12 = 0 := rfl
  have hbound : ∀ w : VType (famK s),
      blkOf w < 49 ∧
      blkLo s (blkOf w) ≤ (triangleDegree (famRawGraph s) w : ℤ) ∧
      (triangleDegree (famRawGraph s) w : ℤ) ≤ blkHi s (blkOf w) := by
    intro w
    rcases w with (⟨i,x⟩|⟨i,x⟩)|((⟨j,y⟩|⟨j,y⟩)|⟨⟩)
    · have ⟨h1, h2, _, h4, h5, h6⟩ := hRkX1 i; have := x.isLt
      simp only [blkOf, blkLo, blkHi, htd.1 i x, h2, h4, h5, h6, show (0 == 4) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact ⟨h1, by omega, by omega⟩
    · have ⟨h1, h2, _, h4, h5, h6⟩ := hRkX2 i; have := x.isLt
      simp only [blkOf, blkLo, blkHi, htd.2.2.1 i x, h2, h4, h5, h6, show (2 == 4) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact ⟨h1, by omega, by omega⟩
    · have ⟨h1, h2, _, h4, h5, h6⟩ := hRkY1 j; have := y.isLt
      simp only [blkOf, blkLo, blkHi, htd.2.1 j y, h2, h4, h5, h6, show (1 == 4) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact ⟨h1, by omega, by omega⟩
    · have ⟨h1, h2, _, h4, h5, h6⟩ := hRkY2 j; have := y.isLt
      simp only [blkOf, blkLo, blkHi, htd.2.2.2.1 j y, h2, h4, h5, h6, cCOff2, show (3 == 4) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      by_cases hj : j.val = 0
      · exact ⟨h1, by simp only [hj, beq_self_eq_true, ↓reduceIte]; split_ifs <;> omega, by simp only [hj, ↓reduceIte]; split_ifs <;> omega⟩
      · simp only [hj, beq_iff_eq, ↓reduceIte, add_zero]; exact ⟨h1, by omega, by omega⟩
    · simp only [blkOf, blkLo, blkHi, htd.2.2.2.2, hZtag, hZT, hZlo, hZhi, beq_self_eq_true, ↓reduceIte,
        add_zero, Nat.cast_zero, sub_zero]
      exact ⟨by omega, le_refl _, le_refl _⟩
  have hid : ∀ w : VType (famK s),
      match w with
      | .inl (.inl (i, _))        => cBlkTag (blkOf w) = 0 ∧ cBlkIdx (blkOf w) = i.val
      | .inr (.inl (.inl (j, _))) => cBlkTag (blkOf w) = 1 ∧ cBlkIdx (blkOf w) = j.val
      | .inl (.inr (i, _))        => cBlkTag (blkOf w) = 2 ∧ cBlkIdx (blkOf w) = i.val
      | .inr (.inl (.inr (j, _))) => cBlkTag (blkOf w) = 3 ∧ cBlkIdx (blkOf w) = j.val
      | .inr (.inr ())            => cBlkTag (blkOf w) = 4 ∧ cBlkIdx (blkOf w) = 0 := by
    rintro ((⟨i,_⟩|⟨i,_⟩)|((⟨j,_⟩|⟨j,_⟩)|⟨⟩))
    · have h := hRkX1 i; exact ⟨h.2.1, h.2.2.1⟩
    · have h := hRkX2 i; exact ⟨h.2.1, h.2.2.1⟩
    · have h := hRkY1 j; exact ⟨h.2.1, h.2.2.1⟩
    · have h := hRkY2 j; exact ⟨h.2.1, h.2.2.1⟩
    · exact ⟨hZtag, rfl⟩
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
  rcases u with (⟨i1,x1⟩|⟨i1,x1⟩)|((⟨j1,y1⟩|⟨j1,y1⟩)|⟨⟩) <;>
  rcases v with (⟨i2,x2⟩|⟨i2,x2⟩)|((⟨j2,y2⟩|⟨j2,y2⟩)|⟨⟩) <;>
  try (exfalso; omega)
  · have : i1 = i2 := Fin.ext (by omega); subst this
    rw [htd.1 i1 x1, htd.1 i1 x2] at heqZ
    exact congrArg (fun x => Sum.inl (Sum.inl (i1, x))) (Fin.ext (by omega))
  · have : i1 = i2 := Fin.ext (by omega); subst this
    rw [htd.2.2.1 i1 x1, htd.2.2.1 i1 x2] at heqZ
    exact congrArg (fun x => Sum.inl (Sum.inr (i1, x))) (Fin.ext (by omega))
  · have : j1 = j2 := Fin.ext (by omega); subst this
    rw [htd.2.1 j1 y1, htd.2.1 j1 y2] at heqZ
    exact congrArg (fun y => Sum.inr (Sum.inl (Sum.inl (j1, y)))) (Fin.ext (by omega))
  · have : j1 = j2 := Fin.ext (by omega); subst this
    rw [htd.2.2.2.1 j1 y1, htd.2.2.2.1 j1 y2] at heqZ
    exact congrArg (fun y => Sum.inr (Sum.inl (Sum.inr (j1, y)))) (Fin.ext (by split_ifs at heqZ <;> omega))
  · rfl

private lemma famRaw_card_edges (s : ℕ) :
    (famRawGraph s).edgeFinset.card = 432 * (famK s) ^ 2 + 9 * famK s := by
  have h := twice_card_edges_of_reg (famRaw_regular s)
  rw [fam_card_V] at h; nlinarith

private lemma famRaw_card_triangles (s : ℕ) :
    ((famRawGraph s).cliqueFinset 3).card = 420 * (famK s) ^ 2 - 207 * famK s := by
  have ⟨hk0, hk, hhalf, _, _, _, hqk⟩ := fam_arith s
  have htd := famRaw_td_exact s
  have hz0 := sum_x_sub_half_zero (h := 9) rfl hk hhalf
  have hblk : ∀ {n : ℕ} (fT fC : ℕ → ℤ),
      (∑ i : Fin n, ∑ x : Fin (famK s), (fT i.val * 19 * famT s + fC i.val - ((x.val : ℤ) - famHalf s))) =
      (∑ i : Fin n, fT i.val) * 19 * famT s * famK s + (∑ i : Fin n, fC i.val) * famK s := by
    intro n fT fC
    have h1 : ∀ i : Fin n, (∑ x : Fin (famK s), (fT i.val * 19 * famT s + fC i.val - ((x.val : ℤ) - famHalf s))) =
        fT i.val * 19 * famT s * famK s + fC i.val * famK s := fun i => by
      rw [Finset.sum_sub_distrib, hz0, sub_zero, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hSX1 : (∑ p : Fin 9 × Fin (famK s), (triangleDegree (famRawGraph s) (.inl (.inl p)) : ℤ)) =
      (∑ i : Fin 9, tx1 i.val) * 19 * famT s * famK s + (∑ i : Fin 9, cx1 i.val) * famK s := by
    rw [Fintype.sum_prod_type]; simp_rw [htd.1]; exact hblk tx1 cx1
  have hSX2 : (∑ p : Fin 15 × Fin (famK s), (triangleDegree (famRawGraph s) (.inl (.inr p)) : ℤ)) =
      (∑ i : Fin 15, tx2 i.val) * 19 * famT s * famK s + (∑ i : Fin 15, cx2 i.val) * famK s := by
    rw [Fintype.sum_prod_type]; simp_rw [htd.2.2.1]; exact hblk tx2 cx2
  have hSY1 : (∑ p : Fin 9 × Fin (famK s), (triangleDegree (famRawGraph s) (.inr (.inl (.inl p))) : ℤ)) =
      (∑ j : Fin 9, ty1 j.val) * 19 * famT s * famK s + (∑ j : Fin 9, cy1 j.val) * famK s := by
    rw [Fintype.sum_prod_type]; simp_rw [htd.2.1]; exact hblk ty1 cy1
  have hpen : (∑ j : Fin 15, ∑ y : Fin (famK s),
      if j.val = 0 then (if famQ s ≤ y.val then (1 : ℤ) else 0) else 0) =
      (41 : ℤ) * 19 * famT s := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp only [↓reduceIte]; rw [sum_indicator_ge (famK s) (famQ s) (le_of_lt hqk)]
      have hsub : ((famK s - famQ s : ℕ) : ℤ) = (famK s : ℤ) - famQ s := by omega
      rw [hsub]; unfold famK famQ; push_cast; ring
    · intro j _ hjn; have : j.val ≠ 0 := fun e => hjn (Fin.ext e); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hSY2 : (∑ p : Fin 15 × Fin (famK s), (triangleDegree (famRawGraph s) (.inr (.inl (.inr p))) : ℤ)) =
      (∑ j : Fin 15, ty2 j.val) * 19 * famT s * famK s + (∑ j : Fin 15, cy2 j.val) * famK s -
      (41 : ℤ) * 19 * famT s := by
    rw [Fintype.sum_prod_type]; simp_rw [htd.2.2.2.1]
    have hsp : ∀ j : Fin 15, (∑ y : Fin (famK s), (ty2 j.val * 19 * famT s + cy2 j.val - ((y.val : ℤ) - famHalf s) - (if j.val = 0 then if famQ s ≤ y.val then (1 : ℤ) else 0 else 0))) = (∑ y : Fin (famK s), (ty2 j.val * 19 * famT s + cy2 j.val - ((y.val : ℤ) - famHalf s))) - (∑ y : Fin (famK s), if j.val = 0 then if famQ s ≤ y.val then (1 : ℤ) else 0 else 0) := fun j => Finset.sum_sub_distrib _ _
    simp_rw [hsp]; rw [Finset.sum_sub_distrib, hblk ty2 cy2, hpen]
  have hSZ : (∑ u : Unit, (triangleDegree (famRawGraph s) (.inr (.inr u)) : ℤ)) = (1133 : ℤ) * 19 * famT s := by
    rw [Fintype.sum_unique (ι := Unit)]; exact htd.2.2.2.2
  have hsum3 := congrArg (Nat.cast (R := ℤ)) (sum_triangleDegree_eq_three_mul_card_triangles (famRawGraph s))
  push_cast at hsum3
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      hSX1, hSX2, hSY1, hSY2, hSZ] at hsum3
  have hfk : (famK s : ℤ) = 91 * 19 * famT s := by unfold famK; push_cast; ring
  have hcomb :
      3 * (((famRawGraph s).cliqueFinset 3).card : ℤ) =
      ((∑ i : Fin 9, tx1 i.val) + (∑ j : Fin 9, ty1 j.val) +
       (∑ i : Fin 15, tx2 i.val) + (∑ j : Fin 15, ty2 j.val)) *
        91 * (19 * (famT s : ℤ)) ^ 2 +
      (91 * ((∑ i : Fin 9, cx1 i.val) + (∑ j : Fin 9, cy1 j.val) +
       (∑ i : Fin 15, cx2 i.val) + (∑ j : Fin 15, cy2 j.val)) +
       (1133 - 41)) * (19 * (famT s : ℤ)) := by
    rw [← hsum3, hfk]; ring
  rw [hSumT, hSumC] at hcomb
  have hZ : (((famRawGraph s).cliqueFinset 3).card : ℤ) =
      420 * (famK s : ℤ) ^ 2 - 207 * (famK s : ℤ) := by
    rw [hfk]; ring_nf at hcomb ⊢; linarith
  have hle : 207 * famK s ≤ 420 * (famK s) ^ 2 := by
    have := hk0; nlinarith
  zify [hle]; exact hZ

/-! ### Part 7: Main Transported Theorems on `Fin (48 * k + 1)` -/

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

/-- **Main Infinite Family Theorem (Strong Asymptotic Refutation of Open Problem 2):**
For every `s : ℕ`, with `k = 1729 * (1 + 2 * s)`, there exists an explicit connected
`(18 * k)`-regular `K₃`-irregular simple graph `G` on `Fin (48 * k + 1)` with:
- `|E(G)| = 432 * k² + 9 * k`,
- `T(G) = 420 * k² - 207 * k`,
- `36 * T(G) < 35 * |E(G)|`,
- `T(G) + 12 * k² + 216 * k = |E(G)|`. -/
theorem infinite_family_strict_ratio (s : ℕ) :
    let k := 1729 * (1 + 2 * s)
    ∃ (G : SimpleGraph (Fin (48 * k + 1))) (_ : DecidableRel G.Adj),
      G.Connected ∧
      G.IsRegularOfDegree (18 * k) ∧
      IsK3Irregular G ∧
      G.edgeFinset.card = 432 * k ^ 2 + 9 * k ∧
      (G.cliqueFinset 3).card = 420 * k ^ 2 - 207 * k ∧
      36 * (G.cliqueFinset 3).card < 35 * G.edgeFinset.card ∧
      (G.cliqueFinset 3).card + 12 * k ^ 2 + 216 * k = G.edgeFinset.card := by
  obtain ⟨G, hdec, hconn, hreg, hk3, hE, hT⟩ :=
    transport_to_fin (famRawGraph s) (fam_card_V (famK s))
      (famRaw_connected s) (famRaw_regular s) (famRaw_k3Irregular s)
      (famRaw_card_edges s) (famRaw_card_triangles s)
  have hk : 1 ≤ famK s := (fam_arith s).1
  have hle : 207 * famK s ≤ 420 * (famK s) ^ 2 := by nlinarith
  have hrat : 36 * (420 * (famK s) ^ 2 - 207 * famK s) <
      35 * (432 * (famK s) ^ 2 + 9 * famK s) := by zify [hle]; nlinarith
  have hdef : (420 * (famK s) ^ 2 - 207 * famK s) + 12 * (famK s) ^ 2 +
      216 * famK s = 432 * (famK s) ^ 2 + 9 * famK s := by zify [hle]; ring
  have hrat' : 36 * (G.cliqueFinset 3).card < 35 * G.edgeFinset.card := by rw [hE, hT]; exact hrat
  have hdef' : (G.cliqueFinset 3).card + 12 * (famK s) ^ 2 + 216 * famK s = G.edgeFinset.card := by
    rw [hE, hT]; exact hdef
  exact ⟨G, hdec, hconn, hreg, hk3, hE, hT, hrat', hdef'⟩

/-- **Corollary 1:** There are infinitely many connected regular `K₃`-irregular graphs with
`T(G) < (35/36) |E(G)|` (of arbitrarily large order and regularity). -/
theorem infinitely_many_counterexamples (N : ℕ) :
    ∃ (n r : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      N ≤ n ∧ N ≤ r ∧ G.Connected ∧ G.IsRegularOfDegree r ∧ IsK3Irregular G ∧
      36 * (G.cliqueFinset 3).card < 35 * G.edgeFinset.card := by
  obtain ⟨G, hdec, hconn, hreg, hk3, _, _, hrat, _⟩ := infinite_family_strict_ratio N
  exact ⟨_, _, G, hdec, by omega, by omega, hconn, hreg, hk3, hrat⟩

/-- **Corollary 2:** The deficit `|E(G)| - T(G)` is unbounded above (`Ω(n²)`). -/
theorem unbounded_edge_triangle_deficit (K : ℕ) :
    ∃ (n r : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree r ∧ IsK3Irregular G ∧
      (G.cliqueFinset 3).card + K ≤ G.edgeFinset.card := by
  obtain ⟨G, hdec, hconn, hreg, hk3, _, _, _, hdef⟩ := infinite_family_strict_ratio K
  exact ⟨_, _, G, hdec, hconn, hreg, hk3, by nlinarith⟩

#print axioms infinite_family_strict_ratio
#print axioms infinitely_many_counterexamples
#print axioms unbounded_edge_triangle_deficit

end RegularK3Irregular
