import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Shared Core Definitions for Regular `K₃`-Irregular Graphs

Shared definitions (`triangleDegree`, `IsK3Irregular`) and two elementary counting identities
(`sum_triangleDegree_eq_three_mul_card_triangles`, `two_mul_triangleDegree_eq_sum_common`)
imported by `GeneralTheorems`, `RefutationOpenProblem2`, `InfiniteFamily`, and `Checks`.
All definitions sit directly on Mathlib's `SimpleGraph` and `SimpleGraph.cliqueFinset 3`.
-/

open SimpleGraph Finset

namespace RegularK3Irregular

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

end RegularK3Irregular
