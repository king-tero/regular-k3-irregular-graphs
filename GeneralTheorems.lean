import Mathlib

/-!
# General Structural Bounds for Regular $K_3$-Irregular Graphs

Self-contained, axiom-clean formal proofs (zero `sorry`, zero `native_decide`) of four general
theorems for finite simple `r`-regular `K₃`-irregular graphs `G` on `n` vertices:

1. **Complement invariance** (`isRegular_and_isK3Irregular_compl`): `Gᶜ` is `(n - 1 - r)`-regular
   and `K₃`-irregular.
2. **Order window** (`order_window_of_triangles_le_edges`): If `n ≥ 2` and
   `T(G) ≤ |E(G)|`, then `2 * r ≤ n ≤ 3 * r + 1`.
3. **Universal lower bounds** (`six_mul_triangles_ge_four_mul_edges_add_card`,
   `three_mul_triangles_ge_two_mul_edges`): Unconditionally, `3 * T(G) ≥ 2 * |E(G)|`
   (i.e., `T(G) ≥ (2 / 3) * |E(G)|`), and for every nontrivial graph (`n ≥ 2`),
   `6 * T(G) ≥ 4 * |E(G)| + n` (i.e., `3 * T(G) ≥ 2 * |E(G)| + n / 2`), so
   `T(G) = (2 / 3) * |E(G)|` is never attained for `n ≥ 2`.
4. **Automatic connectivity** (`connected_of_triangles_le_edges`): Every nonempty regular
   `K₃`-irregular graph with `T(G) ≤ |E(G)|` is connected.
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

/-- Sum of an injective function into `ℕ` bounded below by `m₀`:
`n * (2 * m₀) + n * (n - 1) ≤ 2 * ∑ v, f v`. -/
private lemma sum_ge_of_injective_ge {V : Type*} [Fintype V]
    {f : V → ℕ} (hinj : Function.Injective f) {m₀ : ℕ} (hm : ∀ v, m₀ ≤ f v) :
    Fintype.card V * (2 * m₀) + Fintype.card V * (Fintype.card V - 1) ≤ 2 * ∑ v : V, f v := by
  classical
  have hshift : ∑ v : V, f v = Fintype.card V * m₀ + ∑ v : V, (f v - m₀) := by
    have : ∀ v : V, f v = m₀ + (f v - m₀) := fun v => (Nat.add_sub_of_le (hm v)).symm
    conv_lhs => rw [Finset.sum_congr rfl (fun v _ => this v)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hshift]
  have hginj : Function.Injective (fun v => f v - m₀) := by
    intro u v h
    dsimp only at h
    apply hinj
    have hu := hm u; have hv := hm v; omega
  set S : Finset ℕ := Finset.univ.image (fun v => f v - m₀)
  have hScard : S.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ]
  have hSsum : ∑ v : V, (f v - m₀) = ∑ x ∈ S, x := by
    rw [Finset.sum_image (fun a _ b _ h => hginj h)]
  rw [hSsum, ← hScard]
  suffices h : ∀ T : Finset ℕ, T.card * (T.card - 1) ≤ 2 * ∑ x ∈ T, x by
    have hS := h S
    linarith [show S.card * (2 * m₀) = 2 * (S.card * m₀) by ring]
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    by_cases hne : T.Nonempty
    · set M := T.max' hne
      have hMT : M ∈ T := Finset.max'_mem T hne
      have hih := ih (T.erase M) (Finset.erase_ssubset hMT)
      have hcard : (T.erase M).card = T.card - 1 := Finset.card_erase_of_mem hMT
      rw [hcard] at hih
      have hM_ge : T.card - 1 ≤ M := by
        have hle : T ⊆ Finset.range (M + 1) := fun x hx =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' T x hx))
        have := Finset.card_le_card hle
        rw [Finset.card_range] at this; omega
      have hsum : ∑ x ∈ T, x = M + ∑ x ∈ T.erase M, x := (Finset.add_sum_erase T _ hMT).symm
      rw [hsum]
      set k := T.card - 1
      have hk : T.card = k + 1 := by have := Finset.card_pos.mpr hne; omega
      rw [hk]
      have hkk : (k + 1) * k = k * (k - 1) + 2 * k := by
        cases k with | zero => simp | succ m => simp; ring
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-! ### Twin-Freeness and Local `K₃`-Degree Bounds -/

/-- A `K₃`-irregular graph has no false twins (`N(u) = N(v)` implies `u = v`). -/
theorem eq_of_neighborFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hirr : IsK3Irregular G)
    {u v : V} (hN : G.neighborFinset u = G.neighborFinset v) : u = v := by
  apply hirr
  have h1 := two_mul_triangleDegree_eq_sum_common G u
  have h2 := two_mul_triangleDegree_eq_sum_common G v
  rw [hN] at h1
  omega

/-- A `K₃`-irregular graph has no true twins (`u ~ v` and `N(u) \ {v} = N(v) \ {u}`). -/
theorem not_true_twins {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hirr : IsK3Irregular G)
    {u v : V} (huv : G.Adj u v)
    (hN : (G.neighborFinset u).erase v = (G.neighborFinset v).erase u) : False := by
  apply G.ne_of_adj huv
  apply hirr
  have h1 := two_mul_triangleDegree_eq_sum_common G u
  have h2 := two_mul_triangleDegree_eq_sum_common G v
  have hvNu : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).mpr huv
  have huNv : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr huv.symm
  rw [← Finset.add_sum_erase _ _ hvNu] at h1
  rw [← Finset.add_sum_erase _ _ huNv] at h2
  have hhead : (G.neighborFinset v ∩ G.neighborFinset u).card =
      (G.neighborFinset u ∩ G.neighborFinset v).card := by rw [Finset.inter_comm]
  set S := (G.neighborFinset u).erase v
  have htail : ∑ x ∈ S, (G.neighborFinset x ∩ G.neighborFinset u).card =
      ∑ x ∈ S, (G.neighborFinset x ∩ G.neighborFinset v).card := by
    apply Finset.sum_congr rfl
    intro x hx
    have hxu : G.Adj x u :=
      ((SimpleGraph.mem_neighborFinset G u x).mp (Finset.mem_of_mem_erase hx)).symm
    have hxv : G.Adj x v :=
      ((SimpleGraph.mem_neighborFinset G v x).mp (Finset.mem_of_mem_erase (hN ▸ hx))).symm
    have hleft : G.neighborFinset x ∩ G.neighborFinset u = insert v (G.neighborFinset x ∩ S) := by
      ext y; simp only [S, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hxy, huy⟩
        by_cases hyv : y = v
        · exact Or.inl hyv
        · exact Or.inr ⟨hxy, hyv, huy⟩
      · rintro (rfl | ⟨hxy, _, huy⟩)
        · exact ⟨hxv, huv⟩
        · exact ⟨hxy, huy⟩
    have hright : G.neighborFinset x ∩ G.neighborFinset v = insert u (G.neighborFinset x ∩ S) := by
      rw [hN]
      ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hxy, hvy⟩
        by_cases hyu : y = u
        · exact Or.inl hyu
        · exact Or.inr ⟨hxy, hyu, hvy⟩
      · rintro (rfl | ⟨hxy, _, hvy⟩)
        · exact ⟨hxu, huv.symm⟩
        · exact ⟨hxy, hvy⟩
    have hv_not : v ∉ G.neighborFinset x ∩ S := by simp [S]
    have hu_not : u ∉ G.neighborFinset x ∩ S := by rw [hN]; simp
    rw [hleft, hright, Finset.card_insert_of_notMem hv_not, Finset.card_insert_of_notMem hu_not]
  rw [← hN] at h2
  omega

/-- Every vertex in `V \ N[v]` has at least one neighbor in `V \ N[v]` (no false twins). -/
private lemma exists_neighbor_outside {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hirr : IsK3Irregular G)
    (v w : V) (hw : w ∈ Finset.univ \ insert v (G.neighborFinset v)) :
    1 ≤ (G.neighborFinset w ∩ (Finset.univ \ insert v (G.neighborFinset v))).card := by
  set B := Finset.univ \ insert v (G.neighborFinset v)
  by_contra h0
  have hemp : G.neighborFinset w ∩ B = ∅ := Finset.card_eq_zero.mp (by omega)
  have hw_ne : w ≠ v := fun heq => by subst heq; simp [B] at hw
  have hvw_not : ¬ G.Adj v w := fun hadj => by simp [B, SimpleGraph.mem_neighborFinset, hadj] at hw
  have hsub : G.neighborFinset w ⊆ G.neighborFinset v := by
    intro x hx
    have hxnB : x ∉ B := fun hxB => Finset.notMem_empty x (hemp ▸ Finset.mem_inter.mpr ⟨hx, hxB⟩)
    simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_insert] at hxnB
    rcases hxnB with rfl | hxNv
    · exact absurd ((SimpleGraph.mem_neighborFinset G w x).mp hx).symm hvw_not
    · exact hxNv
  have hcard : (G.neighborFinset w).card = (G.neighborFinset v).card := by
    rw [card_nbr_eq hreg w, card_nbr_eq hreg v]
  exact hw_ne (eq_of_neighborFinset_eq hirr (Finset.eq_of_subset_of_card_le hsub hcard.ge))

/-- **Neighborhood lower bound** (Hak–Kozerenko–Serdiuk, arXiv:2507.18776v2, Lemma 3.7):
`r * (r - 1) ≤ 2 * t(v) + (n - r - 1) * (r - 1)` for every vertex `v`. -/
theorem two_mul_triangleDegree_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hirr : IsK3Irregular G) (v : V) :
    r * (r - 1) ≤ 2 * triangleDegree G v + (Fintype.card V - r - 1) * (r - 1) := by
  set Nv := G.neighborFinset v
  set B := Finset.univ \ insert v Nv
  have hNv_card : Nv.card = r := card_nbr_eq hreg v
  have hv_not : v ∉ Nv := G.notMem_neighborFinset_self v
  have hB_card : B.card = Fintype.card V - r - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_insert_of_notMem hv_not, hNv_card]
    omega
  have hcut := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (r := fun u w => G.Adj u w) (s := Nv) (t := B)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hcut
  have hlhs : ∑ u ∈ Nv, (B.filter (G.Adj u)).card + 2 * triangleDegree G v = r * (r - 1) := by
    rw [two_mul_triangleDegree_eq_sum_common G v, ← Finset.sum_add_distrib]
    have hterm : ∀ u ∈ Nv, (B.filter (G.Adj u)).card + (G.neighborFinset u ∩ Nv).card = r - 1 := by
      intro u hu
      have huv : G.Adj u v := ((SimpleGraph.mem_neighborFinset G v u).mp hu).symm
      have hfilt : B.filter (G.Adj u) = G.neighborFinset u ∩ B := by
        ext x; simp [SimpleGraph.mem_neighborFinset, and_comm]
      rw [hfilt]
      have hpart : (G.neighborFinset u ∩ B) ∪ (G.neighborFinset u ∩ Nv) =
          (G.neighborFinset u).erase v := by
        ext x
        simp only [B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
          true_and, Finset.mem_insert, not_or, Finset.mem_erase]
        constructor
        · rintro (⟨hux, hxv, _⟩ | ⟨hux, hxNv⟩)
          · exact ⟨hxv, hux⟩
          · exact ⟨fun h => hv_not (h ▸ hxNv), hux⟩
        · rintro ⟨hxv, hux⟩
          by_cases hxNv : x ∈ Nv
          · exact Or.inr ⟨hux, hxNv⟩
          · exact Or.inl ⟨hux, hxv, hxNv⟩
      have hdisj : Disjoint (G.neighborFinset u ∩ B) (G.neighborFinset u ∩ Nv) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [B, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, not_or] at h1
        exact h1.2.2.2 (Finset.mem_inter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj, hpart,
          Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u v).mpr huv),
          card_nbr_eq hreg u]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hNv_card, smul_eq_mul]
  have hrhs : ∑ w ∈ B, (Nv.filter (fun u => G.Adj u w)).card ≤ B.card * (r - 1) := by
    calc ∑ w ∈ B, (Nv.filter (fun u => G.Adj u w)).card
        ≤ ∑ _w ∈ B, (r - 1) := by
          apply Finset.sum_le_sum
          intro w hw
          have hfilt : Nv.filter (fun u => G.Adj u w) = G.neighborFinset w ∩ Nv := by
            ext x; simp [SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
          rw [hfilt]
          have hge1 : 1 ≤ (G.neighborFinset w ∩ B).card := exists_neighbor_outside hreg hirr v w hw
          have hdisj : Disjoint (G.neighborFinset w ∩ Nv) (G.neighborFinset w ∩ B) := by
            rw [Finset.disjoint_left]; intro x h1 h2
            simp only [B, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, not_or] at h2
            exact h2.2.2.2 (Finset.mem_inter.mp h1).2
          have hsub : (G.neighborFinset w ∩ Nv) ∪ (G.neighborFinset w ∩ B) ⊆ G.neighborFinset w :=
            Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj, card_nbr_eq hreg w] at hle
          omega
      _ = B.card * (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
  rw [hB_card] at hrhs
  linarith

/-- **Neighborhood upper bound** (no true twins): `2 * triangleDegree G v ≤ r * (r - 2)`. -/
theorem two_mul_triangleDegree_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hirr : IsK3Irregular G) (v : V) :
    2 * triangleDegree G v ≤ r * (r - 2) := by
  rw [two_mul_triangleDegree_eq_sum_common G v]
  calc ∑ u ∈ G.neighborFinset v, (G.neighborFinset u ∩ G.neighborFinset v).card
      ≤ ∑ _u ∈ G.neighborFinset v, (r - 2) := by
        apply Finset.sum_le_sum
        intro u hu
        have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
        have hsub1 : G.neighborFinset u ∩ G.neighborFinset v ⊆ (G.neighborFinset u).erase v := by
          intro x hx; simp only [Finset.mem_inter, Finset.mem_erase] at hx ⊢
          exact ⟨fun h => G.notMem_neighborFinset_self v (h ▸ hx.2), hx.1⟩
        have hsub2 : G.neighborFinset u ∩ G.neighborFinset v ⊆ (G.neighborFinset v).erase u := by
          intro x hx; simp only [Finset.mem_inter, Finset.mem_erase] at hx ⊢
          exact ⟨fun h => G.notMem_neighborFinset_self u (h ▸ hx.1), hx.2⟩
        have hc1 : ((G.neighborFinset u).erase v).card = r - 1 := by
          rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u v).mpr hvu.symm),
              card_nbr_eq hreg u]
        have hc2 : ((G.neighborFinset v).erase u).card = r - 1 := by
          rw [Finset.card_erase_of_mem hu, card_nbr_eq hreg v]
        have hle : (G.neighborFinset u ∩ G.neighborFinset v).card ≤ r - 1 :=
          (Finset.card_le_card hsub1).trans hc1.le
        have hne : (G.neighborFinset u ∩ G.neighborFinset v).card ≠ r - 1 := by
          intro heq
          have e1 := Finset.eq_of_subset_of_card_le hsub1 (by omega)
          have e2 := Finset.eq_of_subset_of_card_le hsub2 (by omega)
          exact not_true_twins hirr hvu.symm (e1.symm.trans e2)
        omega
    _ = r * (r - 2) := by rw [Finset.sum_const, card_nbr_eq hreg v, smul_eq_mul]

/-- Any nontrivial (`n ≥ 2`) `r`-regular `K₃`-irregular graph satisfies `r ≥ 5` and `n ≥ r + 3`. -/
theorem degree_and_order_lower_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hirr : IsK3Irregular G)
    (hn : 2 ≤ Fintype.card V) :
    5 ≤ r ∧ r + 3 ≤ Fintype.card V := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have hconst : ∀ x : V, triangleDegree G x = 0 := fun x => by
      have := two_mul_triangleDegree_le hreg hirr x; rw [hr0] at this; omega
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    exact hab (hirr ((hconst a).trans (hconst b).symm))
  set Nv := G.neighborFinset v
  set B := Finset.univ \ insert v Nv
  have hv_not : v ∉ Nv := G.notMem_neighborFinset_self v
  have hNv_card : Nv.card = r := card_nbr_eq hreg v
  have hins_card : (insert v Nv).card = r + 1 := by
    rw [Finset.card_insert_of_notMem hv_not, hNv_card]
  have hB_ne : B.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hall : insert v Nv = Finset.univ :=
      Finset.eq_univ_of_forall (fun x => hemp (Finset.mem_univ x))
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < Nv.card)
    have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
    have hinsu : insert u (G.neighborFinset u) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u), card_nbr_eq hreg u,
          ← hins_card, hall]
    have htw : (G.neighborFinset u).erase v = (G.neighborFinset v).erase u := by
      ext x
      have hx1 : x ∈ insert u (G.neighborFinset u) := hinsu ▸ Finset.mem_univ x
      have hx2 : x ∈ insert v Nv := hall ▸ Finset.mem_univ x
      simp only [Finset.mem_erase, Finset.mem_insert] at hx1 hx2 ⊢
      constructor
      · rintro ⟨hxv, hxu⟩
        exact ⟨fun h => G.notMem_neighborFinset_self u (h ▸ hxu), hx2.resolve_left hxv⟩
      · rintro ⟨hxu, hxv⟩
        exact ⟨fun h => hv_not (h ▸ hxv), hx1.resolve_left hxu⟩
    exact not_true_twins hirr hvu.symm htw
  obtain ⟨w, hw⟩ := hB_ne
  obtain ⟨w', hw'⟩ := Finset.card_pos.mp (exists_neighbor_outside hreg hirr v w hw)
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw'
  have hB2 : 2 ≤ B.card := by
    have hsub : ({w, w'} : Finset V) ⊆ B := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hw
      · exact hw'.2
    calc 2 = ({w, w'} : Finset V).card := by
          rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hw'.1]), Finset.card_singleton]
      _ ≤ B.card := Finset.card_le_card hsub
  have hn_ge : r + 3 ≤ Fintype.card V := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hins_card] at hB2
    omega
  have hsub_rng : Finset.univ.image (triangleDegree G) ⊆ Finset.range (r * (r - 2) / 2 + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨x, _, rfl⟩
    have hx := two_mul_triangleDegree_le hreg hirr x
    exact Finset.mem_range.mpr (by omega)
  have hn_le : Fintype.card V ≤ r * (r - 2) / 2 + 1 := by
    have := Finset.card_le_card hsub_rng
    rw [Finset.card_image_of_injective _ hirr, Finset.card_univ, Finset.card_range] at this
    exact this
  have hr5 : 5 ≤ r := by
    by_contra hlt
    have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> omega
  exact ⟨hr5, hn_ge⟩

/-! ### Theorem 1: Complement Invariance -/

/-- Exact complementary `K₃`-degree identity for any `r`-regular graph:
`2 * t_{Gᶜ}(v) + 2 * t_G(v) + n * r = (n - r - 1) * (n - r - 2) + 2 * r * r`. -/
theorem two_mul_triangleDegree_compl_add {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (v : V) :
    2 * triangleDegree Gᶜ v + 2 * triangleDegree G v + Fintype.card V * r =
      (Fintype.card V - r - 1) * (Fintype.card V - r - 2) + 2 * r * r := by
  set Nv := G.neighborFinset v
  set B := Finset.univ \ insert v Nv
  have hNc : Gᶜ.neighborFinset v = B := by
    ext x
    simp only [B, Nv, SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj,
      Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or, ne_comm]
  have hNv_card : Nv.card = r := card_nbr_eq hreg v
  have hv_not : v ∉ Nv := G.notMem_neighborFinset_self v
  have hB_card : B.card = Fintype.card V - r - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_insert_of_notMem hv_not, hNv_card]
    omega
  have hle_n : r + 1 ≤ Fintype.card V := by
    have := Finset.card_le_card (Finset.subset_univ (insert v Nv))
    rw [Finset.card_insert_of_notMem hv_not, hNv_card, Finset.card_univ] at this
    exact this
  have hB_sum : 2 * triangleDegree Gᶜ v + ∑ w ∈ B, (G.neighborFinset w ∩ B).card =
      B.card * (B.card - 1) := by
    rw [two_mul_triangleDegree_eq_sum_common Gᶜ v, hNc, ← Finset.sum_add_distrib]
    have ht : ∀ w ∈ B, (Gᶜ.neighborFinset w ∩ B).card + (G.neighborFinset w ∩ B).card =
        B.card - 1 := by
      intro w hw
      have hdisj : Disjoint (Gᶜ.neighborFinset w ∩ B) (G.neighborFinset w ∩ B) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj] at h1 h2
        exact h1.1.2 h2.1
      have hunion : (Gᶜ.neighborFinset w ∩ B) ∪ (G.neighborFinset w ∩ B) = B.erase w := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          SimpleGraph.compl_adj, Finset.mem_erase]
        constructor
        · rintro (⟨⟨hwx, _⟩, hxB⟩ | ⟨hwx, hxB⟩)
          · exact ⟨hwx.symm, hxB⟩
          · exact ⟨(G.ne_of_adj hwx).symm, hxB⟩
        · rintro ⟨hxw, hxB⟩
          by_cases hadj : G.Adj w x
          · exact Or.inr ⟨hadj, hxB⟩
          · exact Or.inl ⟨⟨hxw.symm, hadj⟩, hxB⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hw]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul]
  have hcut := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (r := fun u w => G.Adj u w) (s := Nv) (t := B)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hcut
  have hcutL : ∑ u ∈ Nv, (B.filter (G.Adj u)).card + 2 * triangleDegree G v + r = r * r := by
    rw [two_mul_triangleDegree_eq_sum_common G v]
    have ht : ∀ u ∈ Nv, (B.filter (G.Adj u)).card + (G.neighborFinset u ∩ Nv).card + 1 = r := by
      intro u hu
      have huv : G.Adj u v := ((SimpleGraph.mem_neighborFinset G v u).mp hu).symm
      have hf : B.filter (G.Adj u) = G.neighborFinset u ∩ B := by
        ext x; simp [SimpleGraph.mem_neighborFinset, and_comm]
      rw [hf]
      have hdisj : Disjoint (G.neighborFinset u ∩ B) (G.neighborFinset u ∩ Nv) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [B, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, not_or] at h1
        exact h1.2.2.2 (Finset.mem_inter.mp h2).2
      have hun : (G.neighborFinset u ∩ B) ∪ (G.neighborFinset u ∩ Nv) =
          (G.neighborFinset u).erase v := by
        ext x; simp only [B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
          true_and, Finset.mem_insert, not_or, Finset.mem_erase]
        constructor
        · rintro (⟨h1, h2, _⟩ | ⟨h1, h2⟩)
          · exact ⟨h2, h1⟩
          · exact ⟨fun h => hv_not (h ▸ h2), h1⟩
        · rintro ⟨h1, h2⟩
          by_cases hx : x ∈ Nv
          · exact Or.inr ⟨h2, hx⟩
          · exact Or.inl ⟨h2, h1, hx⟩
      rw [← Finset.card_union_of_disjoint hdisj, hun,
          Finset.card_erase_add_one ((SimpleGraph.mem_neighborFinset G u v).mpr huv),
          card_nbr_eq hreg u]
    have hsum := Finset.sum_congr rfl ht
    simp only [Finset.sum_add_distrib, Finset.sum_const, hNv_card, smul_eq_mul, mul_one] at hsum
    exact hsum
  have hcutR : ∑ w ∈ B, (Nv.filter (fun u => G.Adj u w)).card +
      ∑ w ∈ B, (G.neighborFinset w ∩ B).card = B.card * r := by
    rw [← Finset.sum_add_distrib]
    have ht : ∀ w ∈ B, (Nv.filter (fun u => G.Adj u w)).card +
        (G.neighborFinset w ∩ B).card = r := by
      intro w hw
      have hvw : ¬ G.Adj v w := fun h => by simp [B, Nv, SimpleGraph.mem_neighborFinset, h] at hw
      have hf : Nv.filter (fun u => G.Adj u w) = G.neighborFinset w ∩ Nv := by
        ext x; simp [SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
      rw [hf]
      have hdisj : Disjoint (G.neighborFinset w ∩ Nv) (G.neighborFinset w ∩ B) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [B, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, not_or] at h2
        exact h2.2.2.2 (Finset.mem_inter.mp h1).2
      have hun : (G.neighborFinset w ∩ Nv) ∪ (G.neighborFinset w ∩ B) = G.neighborFinset w := by
        ext x; simp only [B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
          true_and, Finset.mem_insert, not_or]
        constructor
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
        · intro h1
          by_cases hx : x ∈ Nv
          · exact Or.inl ⟨h1, hx⟩
          · exact Or.inr ⟨h1, fun h => hvw (h ▸ ((SimpleGraph.mem_neighborFinset G w x).mp h1).symm), hx⟩
      rw [← Finset.card_union_of_disjoint hdisj, hun, card_nbr_eq hreg w]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul]
  have hB_mul : B.card * r + (r + 1) * r = Fintype.card V * r := by
    rw [← add_mul, hB_card]; congr 1; omega
  have hsub2 : B.card - 1 = Fintype.card V - r - 2 := by rw [hB_card]; omega
  rw [hsub2, hB_card] at hB_sum
  nlinarith

/-- The complement of an `r`-regular `K₃`-irregular graph on `n` vertices is
`(n - 1 - r)`-regular and `K₃`-irregular. -/
theorem isRegular_and_isK3Irregular_compl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hirr : IsK3Irregular G) :
    Gᶜ.IsRegularOfDegree (Fintype.card V - 1 - r) ∧ IsK3Irregular Gᶜ := by
  refine ⟨hreg.compl, ?_⟩
  intro u v huv
  have hu := two_mul_triangleDegree_compl_add hreg u
  have hv := two_mul_triangleDegree_compl_add hreg v
  apply hirr
  omega

/-! ### Theorem 2: Order Window (`2r ≤ n ≤ 3r + 1`) -/

/-- Pure `K₃`-degree-sum form of the lower order bound: if `2 ≤ n < 2 * r`, then
`3 * n * r < 2 * ∑ v, triangleDegree G v` (i.e., `|E(G)| < T(G)`). -/
theorem strict_triangles_gt_edges_of_card_lt_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hirr : IsK3Irregular G)
    (hn2 : 2 ≤ Fintype.card V) (hn_lt : Fintype.card V < 2 * r) :
    3 * Fintype.card V * r < 2 * ∑ v : V, triangleDegree G v := by
  set n := Fintype.card V
  have ⟨hr5, _⟩ := degree_and_order_lower_bounds hreg hirr hn2
  set d := 2 * r - n
  have hd1 : 1 ≤ d := by omega
  set r1 := r - 1
  have hr1 : r = r1 + 1 := by omega
  set n1 := n - 1
  have hn1 : n = n1 + 1 := by omega
  set m₀ := ((d + 1) * r1 + 1) / 2
  have hm0 : ∀ v : V, m₀ ≤ triangleDegree G v := by
    intro v
    have hlb := two_mul_triangleDegree_ge hreg hirr v
    have hsub : n - r - 1 + (d + 1) = r := by omega
    have hkey : (d + 1) * r1 ≤ 2 * triangleDegree G v := by
      have : r * r1 = (n - r - 1) * r1 + (d + 1) * r1 := by rw [← add_mul, hsub]
      change r * r1 ≤ 2 * triangleDegree G v + (n - r - 1) * r1 at hlb
      omega
    omega
  have hsum := sum_ge_of_injective_ge hirr hm0
  have h2m0 : (d + 1) * r1 ≤ 2 * m₀ := by omega
  -- (d + 1)*(r - 1) + (n - 1) - 3*r = d*(r - 2) - 2 ≥ 1*3 - 2 = 1
  have hgap : 3 * r < (d + 1) * r1 + n1 := by
    have : n + d = 2 * r := by omega
    nlinarith
  have hmul : n * (3 * r) < n * (2 * m₀) + n * n1 := by nlinarith
  change n * (2 * m₀) + n * n1 ≤ 2 * ∑ v : V, triangleDegree G v at hsum
  nlinarith

/-- **Theorem (Order Window):** Every nontrivial (`n ≥ 2`) `r`-regular `K₃`-irregular
graph with `T(G) ≤ |E(G)|` satisfies `2 * r ≤ n ≤ 3 * r + 1`. -/
theorem order_window_of_triangles_le_edges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hirr : IsK3Irregular G)
    (hn2 : 2 ≤ Fintype.card V)
    (hle : (G.cliqueFinset 3).card ≤ G.edgeFinset.card) :
    2 * r ≤ Fintype.card V ∧ Fintype.card V ≤ 3 * r + 1 := by
  set n := Fintype.card V
  have hE : 2 * G.edgeFinset.card = n * r := twice_card_edges_of_reg hreg
  have hT := sum_triangleDegree_eq_three_mul_card_triangles G
  have h6 : 2 * ∑ v : V, triangleDegree G v ≤ 3 * n * r := by linarith
  constructor
  · by_contra hlt
    have hstr := strict_triangles_gt_edges_of_card_lt_two_mul hreg hirr hn2 (by omega)
    change 3 * n * r < 2 * ∑ v : V, triangleDegree G v at hstr
    omega
  · have hsum := sum_ge_of_injective_ge hirr (m₀ := 0) (fun _ => Nat.zero_le _)
    simp only [mul_zero, zero_add] at hsum
    have hle1 : n * (n - 1) ≤ n * (3 * r) := by nlinarith
    have hle2 : n - 1 ≤ 3 * r := Nat.le_of_mul_le_mul_left hle1 (by omega)
    omega

/-! ### Theorem 3: Universal Lower Bounds (`6T ≥ 4|E| + n` for `n ≥ 2`, `3T ≥ 2|E|` for all `n`) -/

/-- At `n = 2 * r + 1` (with `n ≥ 2`), no vertex can be triangle-free (`triangleDegree G v = 0`):
otherwise `N(v)` is independent, every vertex in `B = V \ N[v]` has degree `1` inside `B`,
and every vertex `a ∈ N(v)` has `2 * triangleDegree G a = r - 2`, contradicting `K₃`-irregularity. -/
theorem no_triangle_free_vertex_of_card_eq_two_mul_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hirr : IsK3Irregular G)
    (hn2 : 2 ≤ Fintype.card V) (hn : Fintype.card V = 2 * r + 1) (v : V) :
    1 ≤ triangleDegree G v := by
  have ⟨hr5, _⟩ := degree_and_order_lower_bounds hreg hirr hn2
  by_contra h0
  have hv0 : triangleDegree G v = 0 := by omega
  set Nv := G.neighborFinset v
  set B := Finset.univ \ insert v Nv
  have hv_not : v ∉ Nv := G.notMem_neighborFinset_self v
  have hNv_card : Nv.card = r := card_nbr_eq hreg v
  have hB_card : B.card = r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_insert_of_notMem hv_not, hNv_card]
    omega
  have hsum_zero : ∑ a ∈ Nv, (G.neighborFinset a ∩ Nv).card = 0 := by
    rw [← two_mul_triangleDegree_eq_sum_common G v, hv0]
  have hA_indep : ∀ a ∈ Nv, G.neighborFinset a ∩ Nv = ∅ := fun a ha =>
    Finset.card_eq_zero.mp (Finset.sum_eq_zero_iff.mp hsum_zero a ha)
  have hAB_eq : ∀ a ∈ Nv, G.neighborFinset a ∩ B = (G.neighborFinset a).erase v := by
    intro a ha
    ext x
    simp only [B, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, not_or, Finset.mem_erase]
    constructor
    · rintro ⟨hax, hxv, _⟩; exact ⟨hxv, hax⟩
    · rintro ⟨hxv, hax⟩
      refine ⟨hax, hxv, fun hxNv => ?_⟩
      exact Finset.notMem_empty x (hA_indep a ha ▸ Finset.mem_inter.mpr ⟨hax, hxNv⟩)
  have hAB_a : ∀ a ∈ Nv, (G.neighborFinset a ∩ B).card = r - 1 := by
    intro a ha
    have hav : G.Adj a v := ((SimpleGraph.mem_neighborFinset G v a).mp ha).symm
    rw [hAB_eq a ha, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G a v).mpr hav),
        card_nbr_eq hreg a]
  have hB_split : ∀ w ∈ B, (G.neighborFinset w ∩ Nv).card + (G.neighborFinset w ∩ B).card = r := by
    intro w hw
    have hw_not_v : w ≠ v := fun h => by subst h; simp [B] at hw
    have hw_not_adj : ¬ G.Adj w v := fun h => by
      simp [B, Nv, SimpleGraph.mem_neighborFinset, h.symm] at hw
    have hdisj : Disjoint (G.neighborFinset w ∩ Nv) (G.neighborFinset w ∩ B) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [B, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, not_or] at h2
      exact h2.2.2.2 (Finset.mem_inter.mp h1).2
    have hunion : (G.neighborFinset w ∩ Nv) ∪ (G.neighborFinset w ∩ B) = G.neighborFinset w := by
      ext x
      simp only [B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
        true_and, Finset.mem_insert, not_or]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases hxNv : x ∈ Nv
        · exact Or.inl ⟨hx, hxNv⟩
        · refine Or.inr ⟨hx, fun hxv => ?_, hxNv⟩
          subst hxv
          exact hw_not_adj ((SimpleGraph.mem_neighborFinset G w x).mp hx)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_nbr_eq hreg w]
  have hB_le : ∀ w ∈ B, (G.neighborFinset w ∩ Nv).card ≤ r - 1 := by
    intro w hw
    have h1 : 1 ≤ (G.neighborFinset w ∩ B).card := exists_neighbor_outside hreg hirr v w hw
    have h2 := hB_split w hw
    omega
  have hcut := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (r := fun a w => G.Adj a w) (s := Nv) (t := B)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hcut
  have hcut_l : ∑ a ∈ Nv, (B.filter (G.Adj a)).card = r * (r - 1) := by
    have h1 : ∀ a ∈ Nv, (B.filter (G.Adj a)).card = r - 1 := by
      intro a ha
      have hf : B.filter (G.Adj a) = G.neighborFinset a ∩ B := by
        ext x; simp [SimpleGraph.mem_neighborFinset, and_comm]
      rw [hf, hAB_a a ha]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, hNv_card, smul_eq_mul]
  have hcut_r : ∑ w ∈ B, (Nv.filter (fun a => G.Adj a w)).card =
      ∑ w ∈ B, (G.neighborFinset w ∩ Nv).card := by
    apply Finset.sum_congr rfl; intro w _
    congr 1; ext x; simp [SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
  have hsum_eq : ∑ w ∈ B, (G.neighborFinset w ∩ Nv).card = ∑ _w ∈ B, (r - 1) := by
    rw [Finset.sum_const, hB_card, smul_eq_mul, ← hcut_l, hcut, hcut_r]
  have hB_eq : ∀ w ∈ B, (G.neighborFinset w ∩ Nv).card = r - 1 :=
    (Finset.sum_eq_sum_iff_of_le hB_le).mp hsum_eq
  have hB_deg1 : ∀ w ∈ B, (G.neighborFinset w ∩ B).card = 1 := by
    intro w hw; have := hB_split w hw; have := hB_eq w hw; omega
  have hA_td : ∀ a ∈ Nv, 2 * triangleDegree G a = r - 2 := by
    intro a ha
    have hav : G.Adj a v := ((SimpleGraph.mem_neighborFinset G v a).mp ha).symm
    set B' := G.neighborFinset a ∩ B
    have hB'_sub : B' ⊆ B := Finset.inter_subset_right
    have hB'_card : B'.card = r - 1 := hAB_a a ha
    have hdiff_card : (B \ B').card = 1 := by
      rw [Finset.card_sdiff_of_subset hB'_sub, hB_card, hB'_card]; omega
    obtain ⟨ba, hba_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hba_mem : ba ∈ B \ B' := hba_eq ▸ Finset.mem_singleton_self ba
    have hbaB : ba ∈ B := (Finset.mem_sdiff.mp hba_mem).1
    have hba_not : ba ∉ B' := (Finset.mem_sdiff.mp hba_mem).2
    have hB_ins : B = insert ba B' := by
      ext x; simp only [Finset.mem_insert]
      constructor
      · intro hx
        by_cases hx' : x ∈ B'
        · exact Or.inr hx'
        · exact Or.inl (Finset.mem_singleton.mp (hba_eq ▸ Finset.mem_sdiff.mpr ⟨hx, hx'⟩))
      · rintro (rfl | hx')
        · exact hbaB
        · exact hB'_sub hx'
    have hNa_ins : G.neighborFinset a = insert v B' := by
      rw [show B' = (G.neighborFinset a).erase v from hAB_eq a ha,
          Finset.insert_erase ((SimpleGraph.mem_neighborFinset G a v).mpr hav)]
    have hv_not_B' : v ∉ B' := by simp [B', B]
    have htd := two_mul_triangleDegree_eq_sum_common G a
    rw [hNa_ins, Finset.sum_insert hv_not_B'] at htd
    have hhead0 : (G.neighborFinset v ∩ insert v B').card = 0 := by
      rw [← hNa_ins, Finset.inter_comm, hA_indep a ha, Finset.card_empty]
    have hstep : ∀ x ∈ B',
        (G.neighborFinset x ∩ insert v B').card + (if G.Adj ba x then 1 else 0) = 1 := by
      intro x hx
      have hxB : x ∈ B := hB'_sub hx
      have hx_not_v : ¬ G.Adj x v := fun h => by
        simp [B, Nv, SimpleGraph.mem_neighborFinset, h.symm] at hxB
      have hdropv : G.neighborFinset x ∩ insert v B' = G.neighborFinset x ∩ B' := by
        ext y; simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hxy, rfl | hy'⟩
          · exact absurd hxy hx_not_v
          · exact ⟨hxy, hy'⟩
        · rintro ⟨hxy, hy'⟩; exact ⟨hxy, Or.inr hy'⟩
      rw [hdropv]
      have hba_not_inter : ba ∉ G.neighborFinset x ∩ B' := fun h => hba_not (Finset.mem_inter.mp h).2
      have hdeg := hB_deg1 x hxB
      rw [hB_ins] at hdeg
      by_cases hbx : G.Adj ba x
      · have hins : G.neighborFinset x ∩ insert ba B' = insert ba (G.neighborFinset x ∩ B') := by
          ext y; simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨hxy, rfl | hy'⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxy, hy'⟩
          · rintro (rfl | ⟨hxy, hy'⟩)
            · exact ⟨hbx.symm, Or.inl rfl⟩
            · exact ⟨hxy, Or.inr hy'⟩
        rw [hins, Finset.card_insert_of_notMem hba_not_inter] at hdeg
        simp [hbx, hdeg]
      · have hno : G.neighborFinset x ∩ insert ba B' = G.neighborFinset x ∩ B' := by
          ext y; simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨hxy, rfl | hy'⟩
            · exact absurd hxy.symm hbx
            · exact ⟨hxy, hy'⟩
          · rintro ⟨hxy, hy'⟩; exact ⟨hxy, Or.inr hy'⟩
        rw [hno] at hdeg
        simp [hbx, hdeg]
    have hsum1 : ∑ x ∈ B', (G.neighborFinset x ∩ insert v B').card +
        ∑ x ∈ B', (if G.Adj ba x then 1 else 0) = r - 1 := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hstep, Finset.sum_const, smul_eq_mul,
          mul_one, hB'_card]
    have hsum_ba : ∑ x ∈ B', (if G.Adj ba x then 1 else 0) = 1 := by
      rw [← Finset.card_filter]
      have hflt : B'.filter (G.Adj ba) = G.neighborFinset ba ∩ B := by
        rw [hB_ins]
        ext y; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_insert,
          SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hy', hbay⟩; exact ⟨hbay, Or.inr hy'⟩
        · rintro ⟨hbay, rfl | hy'⟩
          · exact absurd hbay (G.loopless.irrefl y)
          · exact ⟨hy', hbay⟩
      rw [hflt, hB_deg1 ba hbaB]
    omega
  obtain ⟨a1, ha1, a2, ha2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Nv.card)
  have h1 := hA_td a1 ha1
  have h2 := hA_td a2 ha2
  exact hne (hirr (by omega))

/-- **Theorem (Strict Universal Lower Bound for `n ≥ 2`):** Every nontrivial (`n ≥ 2`)
finite `r`-regular `K₃`-irregular graph `G` satisfies `6 * T(G) ≥ 4 * |E(G)| + n`, i.e.,
`3 * T(G) ≥ 2 * |E(G)| + n / 2`. In particular, `T(G) = (2 / 3) * |E(G)|` is never attained
for `n ≥ 2`. -/
theorem six_mul_triangles_ge_four_mul_edges_add_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hirr : IsK3Irregular G)
    (hn2 : 2 ≤ Fintype.card V) :
    4 * G.edgeFinset.card + Fintype.card V ≤ 6 * (G.cliqueFinset 3).card := by
  set n := Fintype.card V with hn_def
  have hE : 2 * G.edgeFinset.card = n * r := twice_card_edges_of_reg hreg
  have hT := sum_triangleDegree_eq_three_mul_card_triangles G
  have ⟨hr5, _⟩ := degree_and_order_lower_bounds hreg hirr hn2
  have hgoal : 2 * (n * r) + n ≤ 2 * ∑ v : V, triangleDegree G v := by
    by_cases hge2 : 2 * r + 2 ≤ n
    · have hsum := sum_ge_of_injective_ge hirr (m₀ := 0) (fun _ => Nat.zero_le _)
      simp only [mul_zero, zero_add] at hsum
      have h1 : 2 * r + 1 ≤ n - 1 := by omega
      have h2 : n * (2 * r + 1) ≤ n * (n - 1) := Nat.mul_le_mul_left n h1
      linarith
    · by_cases heq1 : n = 2 * r + 1
      · have hm1 : ∀ v : V, 1 ≤ triangleDegree G v :=
          no_triangle_free_vertex_of_card_eq_two_mul_add_one hreg hirr hn2 heq1
        have hsum := sum_ge_of_injective_ge hirr hm1
        have h1 : 2 * r + 1 ≤ 2 * 1 + (n - 1) := by omega
        have h2 : n * (2 * r + 1) ≤ n * (2 * 1) + n * (n - 1) := by nlinarith
        linarith
      · by_cases heq0 : n = 2 * r
        · set m₀ := r / 2
          have hm0 : ∀ v : V, m₀ ≤ triangleDegree G v := by
            intro v
            have hlb := two_mul_triangleDegree_ge hreg hirr v
            have hsub : n - r - 1 = r - 1 := by omega
            have hmul : r * (r - 1) = (r - 1) * (r - 1) + (r - 1) := by
              set r1 := r - 1
              have hr1 : r = r1 + 1 := by omega
              rw [hr1]; ring
            change r * (r - 1) ≤ 2 * triangleDegree G v + (n - r - 1) * (r - 1) at hlb
            rw [hsub, hmul] at hlb
            omega
          have hsum := sum_ge_of_injective_ge hirr hm0
          have h1 : 2 * r + 1 ≤ 2 * m₀ + (n - 1) := by omega
          have h2 : n * (2 * r + 1) ≤ n * (2 * m₀) + n * (n - 1) := by nlinarith
          linarith
        · have hstr := strict_triangles_gt_edges_of_card_lt_two_mul hreg hirr hn2 (by omega)
          have hnr : 2 * (n * r) + n ≤ 3 * n * r := by nlinarith
          linarith
  linarith

/-- **Theorem (Universal Lower Bound):** Every finite `r`-regular `K₃`-irregular graph `G`
satisfies `3 * T(G) ≥ 2 * |E(G)|`, i.e., `T(G) ≥ (2 / 3) * |E(G)|`. -/
theorem three_mul_triangles_ge_two_mul_edges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hirr : IsK3Irregular G) :
    2 * G.edgeFinset.card ≤ 3 * (G.cliqueFinset 3).card := by
  by_cases hn2 : 2 ≤ Fintype.card V
  · have h := six_mul_triangles_ge_four_mul_edges_add_card hreg hirr hn2
    omega
  · have hemp : G.edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := G.mem_edgeFinset.mp he
        have : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨a, b, G.ne_of_adj hadj⟩
        omega
    omega

/-! ### Theorem 4: Automatic Connectivity -/

/-- Auxiliary lemma: every connected component of a nontrivial `r`-regular `K₃`-irregular
graph induces an `r`-regular `K₃`-irregular subgraph preserving `K₃`-degrees and having
at least `r + 3` vertices. -/
private lemma component_props {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hirr : IsK3Irregular G) (hr2 : 2 ≤ r)
    (c : G.ConnectedComponent) [DecidablePred (· ∈ c.supp)] :
    (G.induce c.supp).IsRegularOfDegree r ∧
    IsK3Irregular (G.induce c.supp) ∧
    (∀ u : c.supp, triangleDegree (G.induce c.supp) u = triangleDegree G u.val) ∧
    r + 3 ≤ Fintype.card c.supp := by
  let H : SimpleGraph c.supp := G.induce c.supp
  let emb : c.supp ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hclosed : ∀ (u : c.supp) (w : V), G.Adj u.val w → w ∈ c.supp := fun u w huw =>
    (SimpleGraph.ConnectedComponent.eq.mpr huw.reachable.symm).trans u.prop
  have hnbr : ∀ u : c.supp, (H.neighborFinset u).map emb = G.neighborFinset u.val := by
    intro u; ext w
    simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, SimpleGraph.mem_neighborFinset,
      H, SimpleGraph.induce_adj, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hclosed u w h, h⟩⟩
  have hHreg : H.IsRegularOfDegree r := by
    intro u
    rw [← H.card_neighborFinset_eq_degree, ← Finset.card_map emb, hnbr u, card_nbr_eq hreg u.val]
  have hHtd : ∀ u : c.supp, triangleDegree H u = triangleDegree G u.val := by
    intro u
    have h1 := two_mul_triangleDegree_eq_sum_common H u
    have h2 := two_mul_triangleDegree_eq_sum_common G u.val
    rw [← hnbr u, Finset.sum_map] at h2
    have hterm : ∀ x ∈ H.neighborFinset u,
        (H.neighborFinset x ∩ H.neighborFinset u).card =
          (G.neighborFinset (emb x) ∩ (H.neighborFinset u).map emb).card := by
      intro x _
      show (H.neighborFinset x ∩ H.neighborFinset u).card =
        (G.neighborFinset x.val ∩ (H.neighborFinset u).map emb).card
      rw [← hnbr x, ← Finset.map_inter, Finset.card_map]
    rw [Finset.sum_congr rfl hterm] at h1
    omega
  have hHirr : IsK3Irregular H := fun a b hab =>
    Subtype.ext (hirr (by rw [← hHtd a, ← hHtd b, hab]))
  obtain ⟨x0, hx0⟩ := c.exists_rep
  have hcard_ge2 : 2 ≤ Fintype.card c.supp := by
    have h1 : (H.neighborFinset ⟨x0, hx0⟩).card = r := card_nbr_eq hHreg ⟨x0, hx0⟩
    have h2 := Finset.card_le_card (Finset.subset_univ (H.neighborFinset ⟨x0, hx0⟩))
    rw [Finset.card_univ, h1] at h2; omega
  have ⟨_, hcard_ge⟩ := degree_and_order_lower_bounds hHreg hHirr hcard_ge2
  exact ⟨hHreg, hHirr, hHtd, hcard_ge⟩

/-- **Theorem (Automatic Connectivity):** Every nonempty finite `r`-regular `K₃`-irregular
graph with `T(G) ≤ |E(G)|` is connected. -/
theorem connected_of_triangles_le_edges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    [Nonempty V]
    (hreg : G.IsRegularOfDegree r) (hirr : IsK3Irregular G)
    (hle : (G.cliqueFinset 3).card ≤ G.edgeFinset.card) :
    G.Connected := by
  let : DecidableEq G.ConnectedComponent := Classical.decEq _
  let : ∀ c : G.ConnectedComponent, DecidablePred (· ∈ c.supp) := fun _ => Classical.decPred _
  let : Fintype G.ConnectedComponent :=
    Fintype.ofSurjective G.connectedComponentMk (fun c => c.exists_rep)
  set n := Fintype.card V with hn_def
  by_cases hn2 : 2 ≤ n
  · have ⟨hr5, _⟩ := degree_and_order_lower_bounds hreg hirr hn2
    have ⟨_, hn_ub⟩ := order_window_of_triangles_le_edges hreg hirr hn2 hle
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    by_contra hnot
    obtain ⟨v0⟩ := ‹Nonempty V›
    have htwo : ∀ c : G.ConnectedComponent, ∃ c' : G.ConnectedComponent, c' ≠ c := by
      intro c
      obtain ⟨x, rfl⟩ := c.exists_rep
      push Not at hnot
      obtain ⟨y, hxy⟩ := hnot x
      exact ⟨G.connectedComponentMk y, fun h => hxy (SimpleGraph.ConnectedComponent.eq.mp h.symm)⟩
    have hcard_sum : ∑ c : G.ConnectedComponent, Fintype.card c.supp = n := by
      have hf := Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ] at hf
      rw [hn_def, hf]
      apply Finset.sum_congr rfl
      intro c _
      rw [Fintype.card_subtype]
      congr 1
    have hstrict_comp : ∀ c : G.ConnectedComponent,
        3 * Fintype.card c.supp * r <
          2 * ∑ u ∈ Finset.univ.filter (fun x => G.connectedComponentMk x = c),
            triangleDegree G u := by
      intro c
      have ⟨hHreg, hHirr, hHtd, hge_c⟩ := component_props hreg hirr (by omega) c
      obtain ⟨c', hne_cc'⟩ := htwo c
      have ⟨_, _, _, hge_c'⟩ := component_props hreg hirr (by omega) c'
      have hpair : Fintype.card c.supp + Fintype.card c'.supp ≤ n := by
        rw [← hcard_sum]
        have := Finset.sum_le_sum_of_subset
          (f := fun k : G.ConnectedComponent => Fintype.card k.supp)
          (Finset.subset_univ ({c, c'} : Finset G.ConnectedComponent))
        rwa [Finset.sum_pair hne_cc'.symm] at this
      have hstr := strict_triangles_gt_edges_of_card_lt_two_mul hHreg hHirr (by omega) (by omega)
      have hsum_eq : ∑ u : c.supp, triangleDegree (G.induce c.supp) u =
          ∑ u ∈ Finset.univ.filter (fun x => G.connectedComponentMk x = c), triangleDegree G u := by
        rw [Finset.sum_congr rfl (fun u _ => hHtd u)]
        exact (Finset.sum_subtype (Finset.univ.filter (fun x => G.connectedComponentMk x = c))
          (p := fun x => x ∈ c.supp) (fun x => by simp) (triangleDegree G)).symm
      rwa [← hsum_eq]
    have htot_lt := Finset.sum_lt_sum_of_nonempty
      ⟨G.connectedComponentMk v0, Finset.mem_univ _⟩ (fun c _ => hstrict_comp c)
    have hlhs_eq : ∑ c : G.ConnectedComponent, 3 * Fintype.card c.supp * r = 3 * n * r := by
      rw [Finset.sum_congr rfl (fun c _ => show 3 * Fintype.card c.supp * r =
            (3 * r) * Fintype.card c.supp by ring),
          ← Finset.mul_sum, hcard_sum]; ring
    have hrhs_eq : ∑ c : G.ConnectedComponent,
        2 * ∑ u ∈ Finset.univ.filter (fun x => G.connectedComponentMk x = c),
          triangleDegree G u = 2 * ∑ u : V, triangleDegree G u := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) (triangleDegree G)
    rw [hlhs_eq, hrhs_eq] at htot_lt
    have hE : 2 * G.edgeFinset.card = n * r := twice_card_edges_of_reg hreg
    have hT := sum_triangleDegree_eq_three_mul_card_triangles G
    linarith
  · refine ⟨fun u v => ?_⟩
    have : u = v := Fintype.card_le_one_iff.mp (by omega) u v
    subst this; exact SimpleGraph.Reachable.refl u

#print axioms isRegular_and_isK3Irregular_compl
#print axioms order_window_of_triangles_le_edges
#print axioms no_triangle_free_vertex_of_card_eq_two_mul_add_one
#print axioms six_mul_triangles_ge_four_mul_edges_add_card
#print axioms three_mul_triangles_ge_two_mul_edges
#print axioms connected_of_triangles_le_edges

end RegularK3Irregular
