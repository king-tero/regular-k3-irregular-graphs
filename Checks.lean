import Defs
import GeneralTheorems
import RefutationOpenProblem2
import InfiniteFamily

/-!
# Definitional, Signature, and Axiom Audit for `RegularK3Irregular`

Included in `defaultTargets` so every `lake build` checks:
1. Definitional unfolding (`rfl`) of `triangleDegree`, `IsK3Irregular`, and `HasConnectedWitness`
   directly against Mathlib's `SimpleGraph`, `IsRegularOfDegree`, `Connected`, `edgeFinset`, and
   `cliqueFinset 3`.
2. Exact top-level type signatures of all 17 exported `RegularK3Irregular.*` theorems across
   `GeneralTheorems`, `RefutationOpenProblem2`, and `InfiniteFamily`.
3. Exact axiom footprints of all 17 exported theorems via `#guard_msgs in #print axioms`
   (standard Lean axioms `[propext, Classical.choice, Quot.sound]` only).
-/

open SimpleGraph Finset RegularK3Irregular

universe u

/-! ### 1. Definitional unfolding checks (`rfl`) -/

example {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    triangleDegree G v = ((G.cliqueFinset 3).filter (fun s => v ∈ s)).card := rfl

example {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsK3Irregular G = Function.Injective (triangleDegree G) := rfl

example (n r E T : ℕ) :
    HasConnectedWitness n r E T =
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.Connected ∧ G.IsRegularOfDegree r ∧ IsK3Irregular G ∧
        G.edgeFinset.card = E ∧ (G.cliqueFinset 3).card = T := rfl

/-! ### 2. Exact top-level type-signature guards (all 17 exported theorems) -/

-- `GeneralTheorems.lean` (6 exported theorems)

example :
    ∀ {V : Type u} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ},
      G.IsRegularOfDegree r → IsK3Irregular G →
      Gᶜ.IsRegularOfDegree (Fintype.card V - 1 - r) ∧ IsK3Irregular Gᶜ :=
  @RegularK3Irregular.isRegular_and_isK3Irregular_compl

example :
    ∀ {V : Type u} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ},
      G.IsRegularOfDegree r → IsK3Irregular G →
      2 ≤ Fintype.card V →
      (G.cliqueFinset 3).card ≤ G.edgeFinset.card →
      2 * r ≤ Fintype.card V ∧ Fintype.card V ≤ 3 * r + 1 :=
  @RegularK3Irregular.order_window_of_triangles_le_edges

example :
    ∀ {V : Type u} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ},
      G.IsRegularOfDegree r → IsK3Irregular G →
      2 ≤ Fintype.card V → Fintype.card V = 2 * r + 1 → ∀ v : V,
      1 ≤ triangleDegree G v :=
  @RegularK3Irregular.no_triangle_free_vertex_of_card_eq_two_mul_add_one

example :
    ∀ {V : Type u} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ},
      G.IsRegularOfDegree r → IsK3Irregular G →
      2 ≤ Fintype.card V →
      4 * G.edgeFinset.card + Fintype.card V ≤ 6 * (G.cliqueFinset 3).card :=
  @RegularK3Irregular.six_mul_triangles_ge_four_mul_edges_add_card

example :
    ∀ {V : Type u} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ},
      G.IsRegularOfDegree r → IsK3Irregular G →
      2 * G.edgeFinset.card ≤ 3 * (G.cliqueFinset 3).card :=
  @RegularK3Irregular.three_mul_triangles_ge_two_mul_edges

example :
    ∀ {V : Type u} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
      [Nonempty V],
      G.IsRegularOfDegree r → IsK3Irregular G →
      (G.cliqueFinset 3).card ≤ G.edgeFinset.card →
      G.Connected :=
  @RegularK3Irregular.connected_of_triangles_le_edges

-- `RefutationOpenProblem2.lean` (7 exported theorems)

example :
    ∃ (G : SimpleGraph (Fin 24)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree 9 ∧ IsK3Irregular G ∧
      G.edgeFinset.card = 108 ∧ (G.cliqueFinset 3).card = 100 ∧
      (G.cliqueFinset 3).card < G.edgeFinset.card ∧
      (∀ v : Fin 24, triangleDegree G v = v.val + 1) :=
  RegularK3Irregular.counterexample_24_9

example :
    ¬ (∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        2 ≤ n → G.Connected → G.IsRegularOfDegree r → IsK3Irregular G →
        G.edgeFinset.card < (G.cliqueFinset 3).card) :=
  RegularK3Irregular.not_always_triangles_gt_edges

example :
    ¬ (∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        2 ≤ n → G.Connected → G.IsRegularOfDegree r → IsK3Irregular G →
        G.edgeFinset.card ≤ (G.cliqueFinset 3).card) :=
  RegularK3Irregular.not_always_triangles_ge_edges

example :
    ∀ r ∈ ({9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25} : Finset ℕ),
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        2 ≤ n ∧ G.Connected ∧ G.IsRegularOfDegree r ∧ IsK3Irregular G ∧
        (G.cliqueFinset 3).card < G.edgeFinset.card :=
  RegularK3Irregular.strict_counterexamples_regularities_9_to_25

example :
    HasConnectedWitness 22 9 99 99 ∧
    HasConnectedWitness 24 9 108 100 ∧
    HasConnectedWitness 23 10 115 115 ∧
    HasConnectedWitness 24 10 120 108 ∧
    HasConnectedWitness 26 10 130 127 ∧
    HasConnectedWitness 28 11 154 150 ∧
    HasConnectedWitness 28 12 168 164 ∧
    HasConnectedWitness 32 13 208 190 ∧
    HasConnectedWitness 32 14 224 198 ∧
    HasConnectedWitness 34 14 238 202 ∧
    HasConnectedWitness 36 15 270 224 ∧
    HasConnectedWitness 38 16 304 240 ∧
    HasConnectedWitness 40 17 340 272 ∧
    HasConnectedWitness 42 18 378 312 ∧
    HasConnectedWitness 44 19 418 355 ∧
    HasConnectedWitness 44 20 440 391 ∧
    HasConnectedWitness 46 20 460 390 ∧
    HasConnectedWitness 48 20 480 412 ∧
    HasConnectedWitness 48 21 504 426 ∧
    HasConnectedWitness 50 21 525 444 ∧
    HasConnectedWitness 50 22 550 498 ∧
    HasConnectedWitness 52 23 598 532 ∧
    HasConnectedWitness 54 24 648 584 ∧
    HasConnectedWitness 56 25 700 639 :=
  RegularK3Irregular.all_twentyfour_witnesses

example :
    ∃ (G : SimpleGraph (Fin 22)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree 9 ∧ IsK3Irregular G ∧
      G.edgeFinset.card = 99 ∧ (G.cliqueFinset 3).card = 99 ∧
      (∀ v : Fin 22, triangleDegree G v = v.val + 3) ∧
      Gᶜ.Connected ∧ Gᶜ.IsRegularOfDegree 12 ∧ IsK3Irregular Gᶜ ∧
      Gᶜ.edgeFinset.card = 132 ∧ (Gᶜ.cliqueFinset 3).card = 253 ∧
      (∀ v : Fin 22, triangleDegree Gᶜ v = 45 - v.val) :=
  RegularK3Irregular.exists_22_9_with_12_regular_complement

example :
    (∃ (G : SimpleGraph (Fin 24)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree 10 ∧ IsK3Irregular G ∧
      G.edgeFinset.card = 120 ∧ (G.cliqueFinset 3).card = 108 ∧
      (∀ v : Fin 24, triangleDegree G v = v.val + 2)) ∧
    (∃ (G : SimpleGraph (Fin 23)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree 10 ∧ IsK3Irregular G ∧
      G.edgeFinset.card = 115 ∧ (G.cliqueFinset 3).card = 115 ∧
      (∀ v : Fin 23, triangleDegree G v = v.val + 4)) ∧
    (∃ (G : SimpleGraph (Fin 38)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree 16 ∧ IsK3Irregular G ∧
      G.edgeFinset.card = 304 ∧ (G.cliqueFinset 3).card = 240 ∧
      19 * (G.cliqueFinset 3).card = 15 * G.edgeFinset.card ∧
      ∃ v : Fin 38, triangleDegree G v = 0) ∧
    (∃ (G : SimpleGraph (Fin 40)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree 17 ∧ IsK3Irregular G ∧
      G.edgeFinset.card = 340 ∧ (G.cliqueFinset 3).card = 272 ∧
      5 * (G.cliqueFinset 3).card = 4 * G.edgeFinset.card ∧
      ∃ v : Fin 40, triangleDegree G v = 0) ∧
    (∃ (G : SimpleGraph (Fin 50)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree 21 ∧ IsK3Irregular G ∧
      G.edgeFinset.card = 525 ∧ (G.cliqueFinset 3).card = 444 ∧
      (G.cliqueFinset 3).card + 81 = G.edgeFinset.card ∧
      ∃ v : Fin 50, triangleDegree G v = 0) :=
  RegularK3Irregular.exists_highlighted_witnesses

-- `InfiniteFamily.lean` (4 exported theorems)

example :
    ∀ s : ℕ,
      let k := 14555 * (s + 1)
      ∃ (G : SimpleGraph (Fin (50 * k))) (_ : DecidableRel G.Adj),
        G.Connected ∧
        G.IsRegularOfDegree (19 * k) ∧
        IsK3Irregular G ∧
        G.edgeFinset.card = 475 * k ^ 2 ∧
        (G.cliqueFinset 3).card = 442 * k ^ 2 - 168 * k ∧
        475 * (G.cliqueFinset 3).card < 442 * G.edgeFinset.card ∧
        (G.cliqueFinset 3).card + 33 * k ^ 2 + 168 * k = G.edgeFinset.card :=
  RegularK3Irregular.infinite_family_strict_ratio

example :
    ∀ N : ℕ,
      (∃ (n r : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        N ≤ n ∧ N ≤ r ∧ Odd r ∧ G.Connected ∧ G.IsRegularOfDegree r ∧ IsK3Irregular G ∧
        475 * (G.cliqueFinset 3).card < 442 * G.edgeFinset.card) ∧
      (∃ (n r : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        N ≤ n ∧ N ≤ r ∧ Even r ∧ G.Connected ∧ G.IsRegularOfDegree r ∧ IsK3Irregular G ∧
        475 * (G.cliqueFinset 3).card < 442 * G.edgeFinset.card) :=
  RegularK3Irregular.infinitely_many_odd_and_even_regularities

example :
    ∀ N : ℕ,
      ∃ (n r : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        N ≤ n ∧ N ≤ r ∧ G.Connected ∧ G.IsRegularOfDegree r ∧ IsK3Irregular G ∧
        475 * (G.cliqueFinset 3).card < 442 * G.edgeFinset.card :=
  RegularK3Irregular.infinitely_many_counterexamples

example :
    ∀ K : ℕ,
      ∃ (n r : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.Connected ∧ G.IsRegularOfDegree r ∧ IsK3Irregular G ∧
        (G.cliqueFinset 3).card + K ≤ G.edgeFinset.card :=
  RegularK3Irregular.unbounded_edge_triangle_deficit

/-! ### 3. Standard-axiom audit (`#guard_msgs`) -/

/-- info: 'RegularK3Irregular.isRegular_and_isK3Irregular_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegularK3Irregular.isRegular_and_isK3Irregular_compl

/-- info: 'RegularK3Irregular.order_window_of_triangles_le_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegularK3Irregular.order_window_of_triangles_le_edges

/--
info: 'RegularK3Irregular.no_triangle_free_vertex_of_card_eq_two_mul_add_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms RegularK3Irregular.no_triangle_free_vertex_of_card_eq_two_mul_add_one

/--
info: 'RegularK3Irregular.six_mul_triangles_ge_four_mul_edges_add_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms RegularK3Irregular.six_mul_triangles_ge_four_mul_edges_add_card

/-- info: 'RegularK3Irregular.three_mul_triangles_ge_two_mul_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegularK3Irregular.three_mul_triangles_ge_two_mul_edges

/-- info: 'RegularK3Irregular.connected_of_triangles_le_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegularK3Irregular.connected_of_triangles_le_edges

/-- info: 'RegularK3Irregular.counterexample_24_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegularK3Irregular.counterexample_24_9

/-- info: 'RegularK3Irregular.not_always_triangles_gt_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegularK3Irregular.not_always_triangles_gt_edges

/-- info: 'RegularK3Irregular.not_always_triangles_ge_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegularK3Irregular.not_always_triangles_ge_edges

/--
info: 'RegularK3Irregular.strict_counterexamples_regularities_9_to_25' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms RegularK3Irregular.strict_counterexamples_regularities_9_to_25

/-- info: 'RegularK3Irregular.all_twentyfour_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegularK3Irregular.all_twentyfour_witnesses

/-- info: 'RegularK3Irregular.exists_22_9_with_12_regular_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegularK3Irregular.exists_22_9_with_12_regular_complement

/-- info: 'RegularK3Irregular.exists_highlighted_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegularK3Irregular.exists_highlighted_witnesses

/-- info: 'RegularK3Irregular.infinite_family_strict_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegularK3Irregular.infinite_family_strict_ratio

/--
info: 'RegularK3Irregular.infinitely_many_odd_and_even_regularities' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms RegularK3Irregular.infinitely_many_odd_and_even_regularities

/-- info: 'RegularK3Irregular.infinitely_many_counterexamples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegularK3Irregular.infinitely_many_counterexamples

/-- info: 'RegularK3Irregular.unbounded_edge_triangle_deficit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegularK3Irregular.unbounded_edge_triangle_deficit
