import Mathlib

/-!
# Formal Verification of All 19 Small-Regularity Witnesses and the `(22, 9)` Graph

This file formally verifies — with zero `sorry`, zero `native_decide`, and only the standard
Lean axioms `[propext, Classical.choice, Quot.sound]` — all 19 connected regular
`K₃`-irregular graphs with `T(G) ≤ |E(G)|` listed in Table 2 of the paper, plus the connected
`12`-regular complement of the `22`-vertex `9`-regular graph:

- **Question 2 of Hak–Kozerenko–Serdiuk (`arXiv:2507.18776v2`, Section 8, Question 2):**
  Strict counterexamples `T(G) < |E(G)|` for every regularity `r ∈ {9, 10, …, 20} ∪ {22}`,
  including `ce24r9Graph` (`n = 24, r = 9, |E| = 108, T = 100`, consecutive `K₃`-degrees
  `1, …, 24`), `ce24r10Graph` (`|E| = 120, T = 108`, consecutive `2, …, 25`),
  `ce38r16Graph` (`|E| = 304, T = 252`, `T/|E| = 63/76 < 0.83`),
  `ce46r20Graph` (`|E| = 460, T = 390`, `T - |E| = -70`), and
  `ce48r20Graph` (`|E| = 480, T = 412`, containing a triangle-free vertex `t(0) = 0`).
- **The `n = 22` case of Hak–Kozerenko–Serdiuk (`arXiv:2609.37978v3`, Section 5):**
  `n22r9Graph` (`n = 22, r = 9, |E| = T = 99`, consecutive `K₃`-degrees `3, …, 24`) together
  with its connected complement `n22r9Graphᶜ` (`n = 22, r = 12, |E| = 132, T = 253`,
  `K₃`-degrees `45 - v`).

All finite checks are reduced purely inside the Lean kernel via `rfl`.

Companion files:
- `GeneralTheorems.lean`: formal proofs of `6 * T(G) ≥ 4 * |E(G)| + n` (for `n ≥ 2`),
  `3 * T(G) ≥ 2 * |E(G)|`, `2 * r ≤ n ≤ 3 * r + 1`, complement invariance, and automatic
  connectivity when `T(G) ≤ |E(G)|`.
- `InfiniteFamily.lean`: formal proof of an explicit closed-form infinite family of connected
  regular `K₃`-irregular graphs with `36 * T(G) < 35 * |E(G)|` for all `s : ℕ`.
-/

open SimpleGraph Finset

namespace RegularK3Irregular

/-! ### Standard Definitions -/

/-- The `K₃`-degree (triangle-degree) of a vertex `v` in a finite simple graph `G`:
the number of triangles (`3`-cliques) of `G` that contain `v`. -/
def triangleDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  ((G.cliqueFinset 3).filter (fun s => v ∈ s)).card

/-- A finite simple graph `G` is `K₃`-irregular (triangle-distinct) if every vertex
belongs to a pairwise distinct number of triangles. -/
def IsK3Irregular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  Function.Injective (triangleDegree G)

/-! ### General Verification Lemmas -/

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
    have hfilt : Finset.univ.filter (fun v => v ∈ s) = s := by
      ext x; simp
    rw [hfilt]
    exact (SimpleGraph.mem_cliqueFinset_iff.mp hs).2
  rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Count unordered adjacent pairs inside a duplicate-free list `l` (counting each pair once
in list order: `u` precedes `w` in `l` and `adj u w = true`). -/
def countAdjPairs {α : Type*} (adj : α → α → Bool) : List α → ℕ
  | [] => 0
  | u :: rest => (rest.countP (fun w => adj u w)) + countAdjPairs adj rest

private def listPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | u :: rest => (rest.map (fun w => (u, w))) ++ listPairs rest

private lemma mem_listPairs_mem {α : Type*} :
    ∀ {l : List α} {u w : α}, (u, w) ∈ listPairs l → u ∈ l ∧ w ∈ l
  | [], _, _, h => by cases h
  | a :: rest, u, w, h => by
    simp only [listPairs, List.mem_append, List.mem_map] at h
    rcases h with ⟨b, hb, hEq⟩ | ht
    · cases hEq
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem a hb⟩
    · have ⟨h1, h2⟩ := mem_listPairs_mem ht
      exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩

private lemma listPairs_nodup {α : Type*} :
    ∀ {l : List α}, l.Nodup → (listPairs l).Nodup
  | [], _ => List.nodup_nil
  | u :: rest, h => by
    rw [List.nodup_cons] at h
    rcases h with ⟨hu, hrest⟩
    simp only [listPairs, List.nodup_append]
    refine ⟨?_, listPairs_nodup hrest, ?_⟩
    · exact hrest.map (fun a b hab => (Prod.mk.inj hab).2)
    · intro p hp1 q hp2 hpq
      subst hpq
      rw [List.mem_map] at hp1
      rcases hp1 with ⟨w, _, rfl⟩
      exact hu (mem_listPairs_mem hp2).1

private lemma mem_listPairs_ne {α : Type*} :
    ∀ {l : List α}, l.Nodup → ∀ {u w : α}, (u, w) ∈ listPairs l → u ≠ w
  | [], _, _, _, h => by cases h
  | a :: rest, hnd, u, w, h => by
    rw [List.nodup_cons] at hnd
    simp only [listPairs, List.mem_append, List.mem_map] at h
    rcases h with ⟨b, hb, hEq⟩ | ht
    · cases hEq
      intro heq; subst heq; exact hnd.1 hb
    · exact mem_listPairs_ne hnd.2 ht

private lemma mem_listPairs_or_swap {α : Type*} :
    ∀ {l : List α} {u w : α}, u ∈ l → w ∈ l → u ≠ w →
      (u, w) ∈ listPairs l ∨ (w, u) ∈ listPairs l
  | [], _, _, hu, _, _ => by cases hu
  | a :: rest, u, w, hu, hw, hne => by
    simp only [List.mem_cons] at hu hw
    rcases hu with rfl | hu'
    · rcases hw with rfl | hw'
      · exact absurd rfl hne
      · left
        simp only [listPairs, List.mem_append, List.mem_map]
        left; exact ⟨w, hw', rfl⟩
    · rcases hw with rfl | hw'
      · right
        simp only [listPairs, List.mem_append, List.mem_map]
        left; exact ⟨u, hu', rfl⟩
      · rcases mem_listPairs_or_swap hu' hw' hne with h | h
        · left; simp only [listPairs, List.mem_append]; right; exact h
        · right; simp only [listPairs, List.mem_append]; right; exact h

private lemma not_mem_listPairs_symm {α : Type*} :
    ∀ {l : List α}, l.Nodup → ∀ {u w : α}, (u, w) ∈ listPairs l → (w, u) ∉ listPairs l
  | [], _, _, _, h => by cases h
  | a :: rest, hnd, u, w, h1 => by
    rw [List.nodup_cons] at hnd
    simp only [listPairs, List.mem_append, List.mem_map] at h1
    rcases h1 with ⟨b, hb, hEq⟩ | ht
    · cases hEq
      intro h2
      simp only [listPairs, List.mem_append, List.mem_map] at h2
      rcases h2 with ⟨c, hc, hEq2⟩ | ht2
      · cases hEq2; exact hnd.1 hb
      · exact hnd.1 (mem_listPairs_mem ht2).2
    · intro h2
      simp only [listPairs, List.mem_append, List.mem_map] at h2
      rcases h2 with ⟨c, _, hEq2⟩ | ht2
      · cases hEq2; exact hnd.1 (mem_listPairs_mem ht).2
      · exact not_mem_listPairs_symm hnd.2 ht ht2

private lemma countAdjPairs_eq_length_filter {α : Type*} (adj : α → α → Bool) :
    ∀ l : List α, countAdjPairs adj l = ((listPairs l).filter (fun p => adj p.1 p.2)).length
  | [] => rfl
  | u :: rest => by
    simp only [countAdjPairs, listPairs, List.filter_append, List.length_append,
      List.filter_map, List.length_map, countAdjPairs_eq_length_filter adj rest]
    congr 1
    rw [List.countP_eq_length_filter]
    rfl

/-- Equivalence between `triangleDegree G v` and `countAdjPairs` over a verified neighbor list. -/
theorem triangleDegree_eq_countAdjPairs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (adjB : V → V → Bool) (hadj : ∀ x y, adjB x y = true ↔ G.Adj x y)
    (nbrs : V → List V) {v : V}
    (hnd : (nbrs v).Nodup)
    (hmem : ∀ u, u ∈ nbrs v ↔ G.Adj v u) :
    triangleDegree G v = countAdjPairs adjB (nbrs v) := by
  rw [countAdjPairs_eq_length_filter]
  set P : List (V × V) := (listPairs (nbrs v)).filter (fun p => adjB p.1 p.2)
  have hPnd : P.Nodup := (listPairs_nodup hnd).filter _
  rw [← List.toFinset_card_of_nodup hPnd]
  unfold triangleDegree
  symm
  refine Finset.card_bij (fun p _ => ({v, p.1, p.2} : Finset V)) ?_ ?_ ?_
  · intro p hp
    rw [List.mem_toFinset, List.mem_filter] at hp
    rcases hp with ⟨hp_in, hp_adj⟩
    have ⟨h1, h2⟩ := mem_listPairs_mem hp_in
    have hvu : G.Adj v p.1 := (hmem p.1).mp h1
    have hvw : G.Adj v p.2 := (hmem p.2).mp h2
    have huw : G.Adj p.1 p.2 := (hadj p.1 p.2).mp hp_adj
    rw [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff]
    refine ⟨⟨?_, ?_⟩, by simp⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hvu
      · exact hvw
      · exact hvu.symm
      · exact absurd rfl hxy
      · exact huw
      · exact hvw.symm
      · exact huw.symm
      · exact absurd rfl hxy
    · have hv1 : v ≠ p.1 := G.ne_of_adj hvu
      have hv2 : v ≠ p.2 := G.ne_of_adj hvw
      have h12 : p.1 ≠ p.2 := G.ne_of_adj huw
      rw [Finset.card_insert_of_notMem (by simp [hv1, hv2]),
          Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  · intro p1 hp1 p2 hp2 hEq
    rw [List.mem_toFinset, List.mem_filter] at hp1 hp2
    have h1_mem := mem_listPairs_mem hp1.1
    have h2_mem := mem_listPairs_mem hp2.1
    have hv1 : v ∉ ({p1.1, p1.2} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨G.ne_of_adj ((hmem _).mp h1_mem.1), G.ne_of_adj ((hmem _).mp h1_mem.2)⟩
    have hv2 : v ∉ ({p2.1, p2.2} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨G.ne_of_adj ((hmem _).mp h2_mem.1), G.ne_of_adj ((hmem _).mp h2_mem.2)⟩
    have hpair : ({p1.1, p1.2} : Finset V) = {p2.1, p2.2} := by
      have := congrArg (fun s => Finset.erase s v) hEq
      simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using this
    have hmem1 : p1.1 ∈ ({p2.1, p2.2} : Finset V) := by rw [← hpair]; simp
    have hmem2 : p1.2 ∈ ({p2.1, p2.2} : Finset V) := by rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    have hne1 : p1.1 ≠ p1.2 := mem_listPairs_ne hnd hp1.1
    rcases hmem1 with h11 | h12 <;> rcases hmem2 with h21 | h22
    · exact absurd (h11.trans h21.symm) hne1
    · exact Prod.ext h11 h22
    · exfalso
      have hswap : (p2.2, p2.1) ∈ listPairs (nbrs v) := by
        rw [← h12, ← h21]; exact hp1.1
      exact not_mem_listPairs_symm hnd hp2.1 hswap
    · exact absurd (h12.trans h22.symm) hne1
  · intro s hs
    rw [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff] at hs
    rcases hs with ⟨⟨hcl, hcard⟩, hv⟩
    have herase_card : (s.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hv, hcard]
    rcases Finset.card_eq_two.mp herase_card with ⟨a, b, hab, hser⟩
    have ha_er : a ∈ s.erase v := by rw [hser]; simp
    have hb_er : b ∈ s.erase v := by rw [hser]; simp
    have ha_s : a ∈ s := Finset.mem_of_mem_erase ha_er
    have hb_s : b ∈ s := Finset.mem_of_mem_erase hb_er
    have hva : v ≠ a := (Finset.mem_erase.mp ha_er).1.symm
    have hvb : v ≠ b := (Finset.mem_erase.mp hb_er).1.symm
    have ha_nb : a ∈ nbrs v := (hmem a).mpr (hcl hv ha_s hva)
    have hb_nb : b ∈ nbrs v := (hmem b).mpr (hcl hv hb_s hvb)
    have hab_adj : G.Adj a b := hcl ha_s hb_s hab
    have hs_eq : s = {v, a, b} := by
      rw [← Finset.insert_erase hv, hser]
    rcases mem_listPairs_or_swap ha_nb hb_nb hab with h1 | h2
    · refine ⟨(a, b), ?_, ?_⟩
      · rw [List.mem_toFinset, List.mem_filter]
        exact ⟨h1, (hadj a b).mpr hab_adj⟩
      · exact hs_eq.symm
    · refine ⟨(b, a), ?_, ?_⟩
      · rw [List.mem_toFinset, List.mem_filter]
        exact ⟨h2, (hadj b a).mpr hab_adj.symm⟩
      · rw [hs_eq]
        ext x; simp [or_comm]

/-- Regularity from verified neighbor lists. -/
theorem isRegularOfDegree_of_nbrList {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (nbrs : V → List V) {r : ℕ}
    (hnd : ∀ v, (nbrs v).Nodup)
    (hmem : ∀ v u, u ∈ nbrs v ↔ G.Adj v u)
    (hlen : ∀ v, (nbrs v).length = r) :
    G.IsRegularOfDegree r := by
  intro v
  rw [← G.card_neighborFinset_eq_degree]
  have hset : G.neighborFinset v = (nbrs v).toFinset := by
    ext u
    simp [SimpleGraph.mem_neighborFinset, hmem v u]
  rw [hset, List.toFinset_card_of_nodup (hnd v), hlen v]

/-- Connectivity from a verified BFS parent tree. -/
theorem connected_of_bfs {V : Type*}
    (G : SimpleGraph V) (root : V)
    (parent : V → V) (dist : V → ℕ)
    (hbfs : ∀ v, v ≠ root → G.Adj (parent v) v ∧ dist (parent v) < dist v) :
    G.Connected := by
  have : Nonempty V := ⟨root⟩
  have hreach : ∀ k (v : V), dist v = k → G.Reachable root v := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hdv
      by_cases hv : v = root
      · subst hv; exact SimpleGraph.Reachable.refl v
      · have ⟨hadj, hlt⟩ := hbfs v hv
        have hrp : G.Reachable root (parent v) := ih (dist (parent v)) (hdv ▸ hlt) (parent v) rfl
        exact hrp.trans hadj.reachable
  exact ⟨fun u v => (hreach (dist u) u rfl).symm.trans (hreach (dist v) v rfl)⟩


/-! ### Fast Pure-Kernel Verification Helpers (no `native_decide`) -/

private def allFinAux (P : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => allFinAux P k && P k

private lemma allFinAux_spec (P : ℕ → Bool) :
    ∀ k, allFinAux P k = true → ∀ i < k, P i = true
  | 0, _, _, hi => by omega
  | k + 1, h, i, hi => by
    simp only [allFinAux, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · exact allFinAux_spec P k h.1 i hlt
    · exact h.2

private def sumFinAux (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumFinAux f k + f k

private lemma sum_fin_eq_sumFinAux {n : ℕ} (f : ℕ → ℕ) :
    (∑ v : Fin n, f v.val) = sumFinAux f n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, sumFinAux]
    simp only [Fin.val_castSucc, Fin.val_last, ih]

/-- A strictly increasing function on `Fin n` is injective (verified in `O(n)`). -/
private lemma injective_of_step_lt {n : ℕ} (f : Fin n → ℕ)
    (hstep : ∀ (i : ℕ) (hi : i < n - 1), f ⟨i, by omega⟩ < f ⟨i + 1, by omega⟩) :
    Function.Injective f := by
  have hmono : StrictMono f := by
    intro a b hab
    have h : ∀ d k (hk : k + d + 1 < n), f ⟨k, by omega⟩ < f ⟨k + d + 1, hk⟩ := by
      intro d
      induction d with
      | zero => intro k hk; exact hstep k (by omega)
      | succ d' ih =>
        intro k hk
        exact (ih k (by omega)).trans (hstep (k + d' + 1) (by omega))
    have h1 := h (b.val - a.val - 1) a.val (by omega)
    have ha : (⟨a.val, by omega⟩ : Fin n) = a := Fin.ext rfl
    have hb : (⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ : Fin n) = b := Fin.ext (by dsimp; omega)
    rwa [ha, hb] at h1
  exact hmono.injective

/-- Strictly increasing check on a list of `ℕ`. -/
private def natListSortedLt (bound : ℕ) : List ℕ → Bool
  | [] => true
  | [a] => a < bound
  | a :: b :: rest => (a < b) && natListSortedLt bound (b :: rest)

private lemma natListSortedLt_lt_and_nodup {bound : ℕ} :
    ∀ {l : List ℕ}, natListSortedLt bound l = true → (∀ x ∈ l, x < bound) ∧ l.Nodup
  | [], _ => ⟨(fun _ h => by cases h), List.nodup_nil⟩
  | [a], h => by
    simp only [natListSortedLt, decide_eq_true_eq] at h
    exact ⟨fun x hx => by simp at hx; subst hx; exact h, List.nodup_singleton a⟩
  | a :: b :: rest, h => by
    simp only [natListSortedLt, Bool.and_eq_true, decide_eq_true_eq] at h
    have ⟨hlt, hnd⟩ := natListSortedLt_lt_and_nodup h.2
    have hgt : ∀ {c : ℕ} {xs : List ℕ}, natListSortedLt bound (c :: xs) = true →
        ∀ x ∈ xs, c < x := by
      intro c xs
      induction xs generalizing c with
      | nil => intro _ _ hx; cases hx
      | cons d tl ih =>
        intro hs x hx
        simp only [natListSortedLt, Bool.and_eq_true, decide_eq_true_eq] at hs
        rcases List.mem_cons.mp hx with rfl | hxtl
        · exact hs.1
        · exact hs.1.trans (ih hs.2 x hxtl)
    refine ⟨?_, List.nodup_cons.mpr ⟨?_, hnd⟩⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.1.trans (hlt b List.mem_cons_self)
      · exact hlt x hx'
    · intro ha
      rcases List.mem_cons.mp ha with rfl | harest
      · omega
      · exact absurd (h.1.trans (hgt h.2 a harest)) (Nat.lt_irrefl _)

/-- Build bitmask from a list of vertex indices via bitwise OR. -/
private def maskOfNatList : List ℕ → ℕ
  | [] => 0
  | u :: rest => (2 ^ u) ||| maskOfNatList rest

private lemma testBit_maskOfNatList :
    ∀ (l : List ℕ) (u : ℕ), Nat.testBit (maskOfNatList l) u = decide (u ∈ l)
  | [], u => by simp [maskOfNatList]
  | a :: rest, u => by
    simp only [maskOfNatList, Nat.testBit_or, Nat.testBit_two_pow, testBit_maskOfNatList rest u]
    by_cases hua : u = a
    · subst hua; simp
    · have hne : a ≠ u := Ne.symm hua
      simp [hua, hne]

/-- Convert a bounded `List ℕ` to `List (Fin n)` with zero per-element proof boilerplate. -/
private def toFinList (n : ℕ) (l : List ℕ) (h : ∀ x ∈ l, x < n) : List (Fin n) :=
  l.attach.map (fun ⟨x, hx⟩ => ⟨x, h x hx⟩)

private lemma toFinList_nodup {n : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < n) (hnd : l.Nodup) :
    (toFinList n l h).Nodup := by
  unfold toFinList
  exact (List.nodup_attach.mpr hnd).map (fun ⟨a, _⟩ ⟨b, _⟩ hab => by
    simp only [Fin.mk.injEq] at hab; subst hab; rfl)

private lemma toFinList_length {n : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < n) :
    (toFinList n l h).length = l.length := by
  simp [toFinList]

private lemma mem_toFinList {n : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < n) (u : Fin n) :
    u ∈ toFinList n l h ↔ u.val ∈ l := by
  simp only [toFinList, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨x, hx, hEq⟩; rw [← hEq]; exact hx
  · intro hu; exact ⟨u.val, hu, Fin.ext rfl⟩

/-- Fast pair-counting over `List ℕ` using a hoisted bitmask lookup (`O(r)` lookups instead of `O(r²)`),
and GMP-native bit test `Nat.testBit`! -/
private def countBitsInList (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: rest => (if Nat.testBit m w then 1 else 0) + countBitsInList m rest

private def countPairsMask (mask : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | u :: rest => countBitsInList (mask u) rest + countPairsMask mask rest

private lemma countBitsInList_eq_countP {n : ℕ} (m : ℕ) :
    ∀ (l : List ℕ) (h : ∀ x ∈ l, x < n),
      (toFinList n l h).countP (fun w => Nat.testBit m w.val) = countBitsInList m l
  | [], _ => rfl
  | a :: rest, h => by
    have hrest : ∀ x ∈ rest, x < n := fun x hx => h x (List.mem_cons_of_mem a hx)
    have hmap : toFinList n (a :: rest) h = ⟨a, h a List.mem_cons_self⟩ :: toFinList n rest hrest := by
      simp [toFinList]
    rw [hmap, List.countP_cons, countBitsInList, countBitsInList_eq_countP m rest hrest]
    cases Nat.testBit m a <;> simp [Nat.add_comm]

private lemma countAdjPairs_toFinList {n : ℕ} (mask : ℕ → ℕ) :
    ∀ (l : List ℕ) (h : ∀ x ∈ l, x < n),
      countAdjPairs (fun u v : Fin n => Nat.testBit (mask u.val) v.val) (toFinList n l h) =
        countPairsMask mask l
  | [], _ => rfl
  | a :: rest, h => by
    have hrest : ∀ x ∈ rest, x < n := fun x hx => h x (List.mem_cons_of_mem a hx)
    have hmap : toFinList n (a :: rest) h = ⟨a, h a List.mem_cons_self⟩ :: toFinList n rest hrest := by
      simp [toFinList]
    rw [hmap, countAdjPairs, countPairsMask, countBitsInList_eq_countP (mask a) rest hrest,
      countAdjPairs_toFinList mask rest hrest]

/-- Single bundled pure-kernel check for an `r`-regular, `K₃`-irregular, connected graph on `Fin n`
(with vertices ordered by strictly increasing `K₃`-degree). -/
private def checkMaskGraph (n r : ℕ) (mask : ℕ → ℕ) (nbrs : ℕ → List ℕ)
    (td parent dist : ℕ → ℕ) : Bool :=
  allFinAux (fun v =>
    let lv := nbrs v
    natListSortedLt n lv &&
    (lv.length == r) &&
    (maskOfNatList lv == mask v) &&
    !(Nat.testBit (mask v) v) &&
    lv.all (fun u => Nat.testBit (mask u) v) &&
    (countPairsMask mask lv == td v) &&
    (if v == 0 then true else
      let p := parent v
      (p < n) && Nat.testBit (mask p) v && (dist p < dist v))
  ) n &&
  allFinAux (fun i => td i < td (i + 1)) (n - 1)

private def maskSimpleGraph {n r : ℕ} (mask : ℕ → ℕ) (nbrs : ℕ → List ℕ)
    (td parent dist : ℕ → ℕ) (hchk : checkMaskGraph n r mask nbrs td parent dist = true) :
    SimpleGraph (Fin n) where
  Adj u v := Nat.testBit (mask u.val) v.val = true
  symm := by
    have hv := allFinAux_spec _ n (Bool.and_eq_true_iff.mp hchk).1
    have hdir : ∀ a b : Fin n, Nat.testBit (mask a.val) b.val = true →
        Nat.testBit (mask b.val) a.val = true := by
      intro a b hab
      have ha := hv a.val a.isLt
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ha
      have hmask : maskOfNatList (nbrs a.val) = mask a.val := ha.1.1.1.1.2
      have hmem : b.val ∈ nbrs a.val := by
        have := testBit_maskOfNatList (nbrs a.val) b.val
        rw [hmask, hab] at this
        exact of_decide_eq_true this.symm
      exact ha.1.1.2 b.val hmem
    exact ⟨fun u v h => hdir u v h⟩
  loopless := by
    have hv := allFinAux_spec _ n (Bool.and_eq_true_iff.mp hchk).1
    refine ⟨fun u hu => ?_⟩
    have h := hv u.val u.isLt
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [h.1.1.1.2] at hu
    exact Bool.noConfusion hu

private lemma maskSimpleGraph_props {n r totalTd : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (mask : ℕ → ℕ) (nbrs : ℕ → List ℕ) (td parent dist : ℕ → ℕ)
    (hG : ∀ u v : Fin n, G.Adj u v ↔ Nat.testBit (mask u.val) v.val = true)
    (hchk : checkMaskGraph n r mask nbrs td parent dist = true)
    (hsum : sumFinAux td n = totalTd) :
    G.Connected ∧
    G.IsRegularOfDegree r ∧
    (∀ v : Fin n, triangleDegree G v = td v.val) ∧
    IsK3Irregular G ∧
    2 * G.edgeFinset.card = n * r ∧
    3 * (G.cliqueFinset 3).card = totalTd := by
  have ⟨hball, hstepB⟩ := Bool.and_eq_true_iff.mp hchk
  have hv := allFinAux_spec _ n hball
  have hsorted : ∀ v : Fin n, natListSortedLt n (nbrs v.val) = true := fun v => by
    have h := hv v.val v.isLt; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1
  have hlt : ∀ v : Fin n, ∀ x ∈ nbrs v.val, x < n :=
    fun v => (natListSortedLt_lt_and_nodup (hsorted v)).1
  have hndN : ∀ v : Fin n, (nbrs v.val).Nodup :=
    fun v => (natListSortedLt_lt_and_nodup (hsorted v)).2
  let fnbrs : Fin n → List (Fin n) := fun v => toFinList n (nbrs v.val) (hlt v)
  have hnd : ∀ v, (fnbrs v).Nodup := fun v => toFinList_nodup (hlt v) (hndN v)
  have hmem : ∀ v u, u ∈ fnbrs v ↔ G.Adj v u := by
    intro v u
    have h := hv v.val v.isLt; simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hmask : maskOfNatList (nbrs v.val) = mask v.val := h.1.1.1.1.2
    rw [mem_toFinList, hG v u, ← hmask, testBit_maskOfNatList, decide_eq_true_eq]
  have hlen : ∀ v, (fnbrs v).length = r := by
    intro v
    have h := hv v.val v.isLt; simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [toFinList_length]; exact h.1.1.1.1.1.2
  have hreg : G.IsRegularOfDegree r := isRegularOfDegree_of_nbrList G fnbrs hnd hmem hlen
  have hconn : G.Connected := by
    let parF : Fin n → Fin n := fun v =>
      if h0 : v.val = 0 then ⟨0, hn⟩ else
        ⟨parent v.val, by
          have h := hv v.val v.isLt
          simp only [Bool.and_eq_true, beq_iff_eq, h0, ↓reduceIte, decide_eq_true_eq] at h
          exact h.2.1.1⟩
    refine connected_of_bfs G ⟨0, hn⟩ parF (fun v => dist v.val) ?_
    intro v hv0
    have hne : v.val ≠ 0 := fun heq => hv0 (Fin.ext heq)
    have h := hv v.val v.isLt
    simp only [Bool.and_eq_true, beq_iff_eq, hne, ↓reduceIte, decide_eq_true_eq] at h
    simp only [parF, hne, ↓reduceDIte]
    exact ⟨(hG _ _).mpr h.2.1.2, h.2.2⟩
  have htd : ∀ v : Fin n, triangleDegree G v = td v.val := by
    intro v
    have h := hv v.val v.isLt; simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [triangleDegree_eq_countAdjPairs G (fun a b => Nat.testBit (mask a.val) b.val)
          (fun a b => (hG a b).symm) fnbrs (hnd v) (hmem v)]
    rw [countAdjPairs_toFinList]
    exact h.1.2
  have hk3 : IsK3Irregular G := by
    intro u v heq
    rw [htd u, htd v] at heq
    have hst := allFinAux_spec _ (n - 1) hstepB
    exact injective_of_step_lt (fun x : Fin n => td x.val) (fun i hi => by
      have := hst i hi; simpa [decide_eq_true_eq] using this) heq
  have hE : 2 * G.edgeFinset.card = n * r := by
    have h := G.sum_degrees_eq_twice_card_edges
    have hd : ∀ v : Fin n, G.degree v = r := hreg
    simp [hd] at h; omega
  have hT : 3 * (G.cliqueFinset 3).card = totalTd := by
    have h := sum_triangleDegree_eq_three_mul_card_triangles G
    have hs : (∑ v : Fin n, triangleDegree G v) = totalTd := by
      simp_rw [htd, sum_fin_eq_sumFinAux, hsum]
    omega
  exact ⟨hconn, hreg, htd, hk3, hE, hT⟩

/-- Same check for a complement graph whose `K₃`-degrees are strictly decreasing! -/
private def checkComplMaskGraph (n r : ℕ) (origMask complMask : ℕ → ℕ) (nbrs : ℕ → List ℕ)
    (td parent dist : ℕ → ℕ) : Bool :=
  allFinAux (fun v =>
    let lv := nbrs v
    (complMask v == ((2 ^ n - 1) - origMask v - 2 ^ v)) &&
    (origMask v < 2 ^ n) &&
    natListSortedLt n lv &&
    (lv.length == r) &&
    (maskOfNatList lv == complMask v) &&
    (countPairsMask complMask lv == td v) &&
    (if v == 0 then true else
      let p := parent v
      (p < n) && Nat.testBit (complMask p) v && (dist p < dist v))
  ) n &&
  allFinAux (fun i => td (i + 1) < td i) (n - 1)


/-! ### Explicit witness `n22r9`: n = 22, r = 9, |E| = 99, T(G) = 99 (T - |E| = +0, T/|E| = 1.0000) -/

private def n22r9Mask (i : ℕ) : ℕ :=
  if i < 11 then
    if i < 5 then
      if i < 2 then
        (if i < 1 then 362798 else 2119377)
      else
        (if i < 3 then 1070801 else (if i < 4 then 160977 else 1351982))
    else
      if i < 8 then
        (if i < 6 then 2757841 else (if i < 7 then 2720046 else 1321262))
      else
        (if i < 9 then 1328849 else (if i < 10 then 2853126 else 1329454))
  else
    if i < 16 then
      if i < 13 then
        (if i < 12 then 1861249 else 2850862)
      else
        (if i < 14 then 1525912 else (if i < 15 then 1322254 else 2822737))
    else
      if i < 19 then
        (if i < 17 then 2798145 else (if i < 18 then 2732584 else 1076625))
      else
        (if i < 20 then 2333280 else (if i < 21 then 290196 else 758370))

private def n22r9Nbrs (i : ℕ) : List ℕ :=
  if i < 11 then
    if i < 5 then
      if i < 2 then
        (if i < 1 then [1, 2, 3, 5, 8, 11, 15, 16, 18] else [0, 4, 6, 7, 9, 10, 12, 14, 21])
      else
        if i < 3 then
          [0, 4, 6, 7, 9, 10, 12, 14, 20]
        else
          (if i < 4 then [0, 4, 6, 7, 10, 12, 13, 14, 17] else [1, 2, 3, 5, 8, 13, 15, 18, 20])
    else
      if i < 8 then
        if i < 6 then
          [0, 4, 6, 7, 10, 12, 17, 19, 21]
        else
          (if i < 7 then [1, 2, 3, 5, 8, 15, 16, 19, 21] else [1, 2, 3, 5, 8, 11, 13, 18, 20])
      else
        if i < 9 then
          [0, 4, 6, 7, 9, 10, 14, 18, 20]
        else
          (if i < 10 then [1, 2, 8, 11, 15, 16, 17, 19, 21] else [1, 2, 3, 5, 8, 11, 14, 18, 20])
  else
    if i < 16 then
      if i < 13 then
        (if i < 12 then [0, 7, 9, 10, 13, 14, 18, 19, 20] else [1, 2, 3, 5, 15, 16, 17, 19, 21])
      else
        if i < 14 then
          [3, 4, 7, 11, 14, 16, 17, 18, 20]
        else
          (if i < 15 then [1, 2, 3, 8, 10, 11, 13, 18, 20] else [0, 4, 6, 9, 12, 16, 17, 19, 21])
    else
      if i < 19 then
        if i < 17 then
          [0, 6, 9, 12, 13, 15, 17, 19, 21]
        else
          (if i < 18 then [3, 5, 9, 12, 13, 15, 16, 19, 21] else [0, 4, 7, 8, 10, 11, 13, 14, 20])
      else
        if i < 20 then
          [5, 6, 9, 11, 12, 15, 16, 17, 21]
        else
          (if i < 21 then [2, 4, 7, 8, 10, 11, 13, 14, 18] else [1, 5, 6, 9, 12, 15, 16, 17, 19])

private def n22r9Td (i : ℕ) : ℕ :=
  if i < 11 then
    if i < 5 then
      if i < 2 then
        (if i < 1 then 3 else 4)
      else
        (if i < 3 then 5 else (if i < 4 then 6 else 7))
    else
      if i < 8 then
        (if i < 6 then 8 else (if i < 7 then 9 else 10))
      else
        (if i < 9 then 11 else (if i < 10 then 12 else 13))
  else
    if i < 16 then
      if i < 13 then
        (if i < 12 then 14 else 15)
      else
        (if i < 14 then 16 else (if i < 15 then 17 else 18))
    else
      if i < 19 then
        (if i < 17 then 19 else (if i < 18 then 20 else 21))
      else
        (if i < 20 then 22 else (if i < 21 then 23 else 24))

private def n22r9Parent (i : ℕ) : ℕ :=
  if i < 11 then
    if i < 5 then
      if i < 2 then
        (if i < 1 then 0 else 0)
      else
        (if i < 3 then 0 else (if i < 4 then 0 else 1))
    else
      if i < 8 then
        (if i < 6 then 0 else (if i < 7 then 1 else 1))
      else
        (if i < 9 then 0 else (if i < 10 then 1 else 1))
  else
    if i < 16 then
      if i < 13 then
        (if i < 12 then 0 else 1)
      else
        (if i < 14 then 3 else (if i < 15 then 1 else 0))
    else
      if i < 19 then
        (if i < 17 then 0 else (if i < 18 then 3 else 0))
      else
        (if i < 20 then 5 else (if i < 21 then 2 else 1))

private def n22r9Dist (i : ℕ) : ℕ :=
  if i < 11 then
    if i < 5 then
      if i < 2 then
        (if i < 1 then 0 else 1)
      else
        (if i < 3 then 1 else (if i < 4 then 1 else 2))
    else
      if i < 8 then
        (if i < 6 then 1 else (if i < 7 then 2 else 2))
      else
        (if i < 9 then 1 else (if i < 10 then 2 else 2))
  else
    if i < 16 then
      if i < 13 then
        (if i < 12 then 1 else 2)
      else
        (if i < 14 then 2 else (if i < 15 then 2 else 1))
    else
      if i < 19 then
        (if i < 17 then 1 else (if i < 18 then 2 else 1))
      else
        (if i < 20 then 2 else (if i < 21 then 2 else 2))

private theorem n22r9_check :
    checkMaskGraph 22 9 n22r9Mask n22r9Nbrs n22r9Td n22r9Parent n22r9Dist = true := rfl

private theorem n22r9_td_sum : sumFinAux n22r9Td 22 = 297 := rfl

/-- Connected 9-regular K₃-irregular graph on 22 vertices (|E| = 99, T = 99, T - |E| = +0). -/
def n22r9Graph : SimpleGraph (Fin 22) where
  Adj u v := Nat.testBit (n22r9Mask u.val) v.val = true
  symm := (maskSimpleGraph n22r9Mask n22r9Nbrs n22r9Td n22r9Parent n22r9Dist n22r9_check).symm
  loopless := (maskSimpleGraph n22r9Mask n22r9Nbrs n22r9Td n22r9Parent n22r9Dist n22r9_check).loopless

instance n22r9Graph_decAdj : DecidableRel n22r9Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (Nat.testBit (n22r9Mask u.val) v.val = true))

private theorem n22r9_props :
    n22r9Graph.Connected ∧
    n22r9Graph.IsRegularOfDegree 9 ∧
    (∀ v : Fin 22, triangleDegree n22r9Graph v = n22r9Td v.val) ∧
    IsK3Irregular n22r9Graph ∧
    2 * n22r9Graph.edgeFinset.card = 22 * 9 ∧
    3 * (n22r9Graph.cliqueFinset 3).card = 297 :=
  maskSimpleGraph_props (by omega : 0 < 22) n22r9Graph n22r9Mask n22r9Nbrs n22r9Td
    n22r9Parent n22r9Dist (fun _ _ => Iff.rfl) n22r9_check n22r9_td_sum

theorem n22r9_connected : n22r9Graph.Connected := n22r9_props.1
theorem n22r9_regular : n22r9Graph.IsRegularOfDegree 9 := n22r9_props.2.1
theorem n22r9_triangleDegree (v : Fin 22) : triangleDegree n22r9Graph v = n22r9Td v.val :=
  n22r9_props.2.2.1 v
theorem n22r9_k3Irregular : IsK3Irregular n22r9Graph := n22r9_props.2.2.2.1
theorem n22r9_card_edges : n22r9Graph.edgeFinset.card = 99 := by
  have := n22r9_props.2.2.2.2.1; omega
theorem n22r9_card_triangles : (n22r9Graph.cliqueFinset 3).card = 99 := by
  have := n22r9_props.2.2.2.2.2; omega

/-- The `K₃`-degrees of `n22r9Graph` are precisely `3, 4, …, 24` (`v ↦ v.val + 3`). -/
theorem n22r9_triangleDegree_eq_add (v : Fin 22) :
    triangleDegree n22r9Graph v = v.val + 3 := by
  rw [n22r9_triangleDegree v]
  have h : allFinAux (fun i => n22r9Td i == i + 3) 22 = true := rfl
  exact beq_iff_eq.mp (allFinAux_spec _ 22 h v.val v.isLt)

theorem n22r9_triangles_le_edges :
    (n22r9Graph.cliqueFinset 3).card ≤ n22r9Graph.edgeFinset.card := by
  rw [n22r9_card_triangles, n22r9_card_edges]

/-! #### Complement of `n22r9Graph`: n = 22, r = 12, |E| = 132, T = 253 -/

private def n22r9ComplMask (i : ℕ) : ℕ :=
  if i < 11 then
    if i < 5 then
      if i < 2 then
        (if i < 1 then 3831504 else 2074924)
      else
        (if i < 3 then 3123498 else (if i < 4 then 4033318 else 2842305))
    else
      if i < 8 then
        (if i < 6 then 1436430 else (if i < 7 then 1474193 else 2872913))
      else
        (if i < 9 then 2865198 else (if i < 10 then 1340665 else 2863825))
  else
    if i < 16 then
      if i < 13 then
        (if i < 12 then 2331006 else 1339345)
      else
        (if i < 14 then 2660199 else (if i < 15 then 2855665 else 1338798))
    else
      if i < 19 then
        (if i < 17 then 1330622 else (if i < 18 then 1330647 else 2855534))
      else
        (if i < 20 then 1336735 else (if i < 21 then 2855531 else 1338781))
private def n22r9ComplNbrs (i : ℕ) : List ℕ :=
  if i < 11 then
    if i < 5 then
      if i < 2 then
        (if i < 1 then [4, 6, 7, 9, 10, 12, 13, 14, 17, 19, 20, 21] else [2, 3, 5, 8, 11, 13, 15, 16, 17, 18, 19, 20])
      else
        if i < 3 then
          [1, 3, 5, 8, 11, 13, 15, 16, 17, 18, 19, 21]
        else
          (if i < 4 then [1, 2, 5, 8, 9, 11, 15, 16, 18, 19, 20, 21] else [0, 6, 7, 9, 10, 11, 12, 14, 16, 17, 19, 21])
    else
      if i < 8 then
        if i < 6 then
          [1, 2, 3, 8, 9, 11, 13, 14, 15, 16, 18, 20]
        else
          (if i < 7 then [0, 4, 7, 9, 10, 11, 12, 13, 14, 17, 18, 20] else [0, 4, 6, 9, 10, 12, 14, 15, 16, 17, 19, 21])
      else
        if i < 9 then
          [1, 2, 3, 5, 11, 12, 13, 15, 16, 17, 19, 21]
        else
          (if i < 10 then [0, 3, 4, 5, 6, 7, 10, 12, 13, 14, 18, 20] else [0, 4, 6, 7, 9, 12, 13, 15, 16, 17, 19, 21])
  else
    if i < 16 then
      if i < 13 then
        (if i < 12 then [1, 2, 3, 4, 5, 6, 8, 12, 15, 16, 17, 21] else [0, 4, 6, 7, 8, 9, 10, 11, 13, 14, 18, 20])
      else
        if i < 14 then
          [0, 1, 2, 5, 6, 8, 9, 10, 12, 15, 19, 21]
        else
          (if i < 15 then [0, 4, 5, 6, 7, 9, 12, 15, 16, 17, 19, 21] else [1, 2, 3, 5, 7, 8, 10, 11, 13, 14, 18, 20])
    else
      if i < 19 then
        if i < 17 then
          [1, 2, 3, 4, 5, 7, 8, 10, 11, 14, 18, 20]
        else
          (if i < 18 then [0, 1, 2, 4, 6, 7, 8, 10, 11, 14, 18, 20] else [1, 2, 3, 5, 6, 9, 12, 15, 16, 17, 19, 21])
      else
        if i < 20 then
          [0, 1, 2, 3, 4, 7, 8, 10, 13, 14, 18, 20]
        else
          (if i < 21 then [0, 1, 3, 5, 6, 9, 12, 15, 16, 17, 19, 21] else [0, 2, 3, 4, 7, 8, 10, 11, 13, 14, 18, 20])
private def n22r9ComplTd (i : ℕ) : ℕ :=
  if i < 11 then
    if i < 5 then
      if i < 2 then
        (if i < 1 then 45 else 44)
      else
        (if i < 3 then 43 else (if i < 4 then 42 else 41))
    else
      if i < 8 then
        (if i < 6 then 40 else (if i < 7 then 39 else 38))
      else
        (if i < 9 then 37 else (if i < 10 then 36 else 35))
  else
    if i < 16 then
      if i < 13 then
        (if i < 12 then 34 else 33)
      else
        (if i < 14 then 32 else (if i < 15 then 31 else 30))
    else
      if i < 19 then
        (if i < 17 then 29 else (if i < 18 then 28 else 27))
      else
        (if i < 20 then 26 else (if i < 21 then 25 else 24))
private def n22r9ComplParent (i : ℕ) : ℕ :=
  if i < 11 then
    if i < 5 then
      if i < 2 then
        (if i < 1 then 0 else 13)
      else
        (if i < 3 then 13 else (if i < 4 then 9 else 0))
    else
      if i < 8 then
        (if i < 6 then 9 else (if i < 7 then 0 else 0))
      else
        (if i < 9 then 12 else (if i < 10 then 0 else 0))
  else
    if i < 16 then
      if i < 13 then
        (if i < 12 then 4 else 0)
      else
        (if i < 14 then 0 else (if i < 15 then 0 else 7))
    else
      if i < 19 then
        (if i < 17 then 4 else (if i < 18 then 0 else 6))
      else
        (if i < 20 then 0 else (if i < 21 then 0 else 0))
private def n22r9ComplDist (i : ℕ) : ℕ :=
  if i < 11 then
    if i < 5 then
      if i < 2 then
        (if i < 1 then 0 else 2)
      else
        (if i < 3 then 2 else (if i < 4 then 2 else 1))
    else
      if i < 8 then
        (if i < 6 then 2 else (if i < 7 then 1 else 1))
      else
        (if i < 9 then 2 else (if i < 10 then 1 else 1))
  else
    if i < 16 then
      if i < 13 then
        (if i < 12 then 2 else 1)
      else
        (if i < 14 then 1 else (if i < 15 then 1 else 2))
    else
      if i < 19 then
        (if i < 17 then 2 else (if i < 18 then 1 else 2))
      else
        (if i < 20 then 1 else (if i < 21 then 1 else 1))

private theorem n22r9Compl_check :
    checkComplMaskGraph 22 12 n22r9Mask n22r9ComplMask n22r9ComplNbrs
      n22r9ComplTd n22r9ComplParent n22r9ComplDist = true := rfl

private theorem n22r9Compl_adj_eq :
    allFinAux (fun a => allFinAux (fun b =>
      Nat.testBit (n22r9ComplMask a) b == ((a != b) && !Nat.testBit (n22r9Mask a) b)) 22) 22 = true := rfl

private theorem n22r9Compl_td_sum : sumFinAux n22r9ComplTd 22 = 759 := rfl

private lemma n22r9Compl_testBit_iff (a b : Fin 22) :
    Nat.testBit (n22r9ComplMask a.val) b.val = true ↔ n22r9Graphᶜ.Adj a b := by
  have h := allFinAux_spec _ 22 (allFinAux_spec _ 22 n22r9Compl_adj_eq a.val a.isLt) b.val b.isLt
  rw [beq_iff_eq] at h
  rw [h]
  simp only [SimpleGraph.compl_adj, n22r9Graph, Bool.and_eq_true, bne_iff_ne,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Fin.ext_iff]

theorem n22r9_compl_regular : n22r9Graphᶜ.IsRegularOfDegree 12 := by
  simpa using n22r9_regular.compl

theorem n22r9_compl_connected : n22r9Graphᶜ.Connected := by
  have hv := allFinAux_spec _ 22 (Bool.and_eq_true_iff.mp n22r9Compl_check).1
  let parF : Fin 22 → Fin 22 := fun v =>
    if h0 : v.val = 0 then ⟨0, by omega⟩ else
      ⟨n22r9ComplParent v.val, by
        have h := hv v.val v.isLt
        simp only [Bool.and_eq_true, beq_iff_eq, h0, ↓reduceIte, decide_eq_true_eq] at h
        exact h.2.1.1⟩
  refine connected_of_bfs n22r9Graphᶜ ⟨0, by omega⟩ parF (fun v => n22r9ComplDist v.val) ?_
  intro v hv0
  have hne : v.val ≠ 0 := fun heq => hv0 (Fin.ext heq)
  have h := hv v.val v.isLt
  simp only [Bool.and_eq_true, beq_iff_eq, hne, ↓reduceIte, decide_eq_true_eq] at h
  simp only [parF, hne, ↓reduceDIte]
  exact ⟨(n22r9Compl_testBit_iff ⟨n22r9ComplParent v.val, h.2.1.1⟩ v).mp h.2.1.2, h.2.2⟩

theorem n22r9_compl_triangleDegree (v : Fin 22) :
    triangleDegree n22r9Graphᶜ v = n22r9ComplTd v.val := by
  have hv := allFinAux_spec _ 22 (Bool.and_eq_true_iff.mp n22r9Compl_check).1
  have hsorted : ∀ x : Fin 22, natListSortedLt 22 (n22r9ComplNbrs x.val) = true := fun x => by
    have h := hv x.val x.isLt; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.2
  have hlt : ∀ x : Fin 22, ∀ y ∈ n22r9ComplNbrs x.val, y < 22 :=
    fun x => (natListSortedLt_lt_and_nodup (hsorted x)).1
  have hndN : ∀ x : Fin 22, (n22r9ComplNbrs x.val).Nodup :=
    fun x => (natListSortedLt_lt_and_nodup (hsorted x)).2
  let fnbrs : Fin 22 → List (Fin 22) := fun x => toFinList 22 (n22r9ComplNbrs x.val) (hlt x)
  have hmem : ∀ u, u ∈ fnbrs v ↔ n22r9Graphᶜ.Adj v u := by
    intro u
    have h := hv v.val v.isLt; simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [mem_toFinList, ← n22r9Compl_testBit_iff v u, ← h.1.1.2, testBit_maskOfNatList, decide_eq_true_eq]
  rw [triangleDegree_eq_countAdjPairs n22r9Graphᶜ
        (fun a b => Nat.testBit (n22r9ComplMask a.val) b.val) n22r9Compl_testBit_iff
        fnbrs (toFinList_nodup (hlt v) (hndN v)) hmem,
      countAdjPairs_toFinList]
  have h := hv v.val v.isLt; simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

theorem n22r9_compl_triangleDegree_eq_sub (v : Fin 22) :
    triangleDegree n22r9Graphᶜ v = 45 - v.val := by
  rw [n22r9_compl_triangleDegree v]
  have h : allFinAux (fun i => n22r9ComplTd i == 45 - i) 22 = true := rfl
  exact beq_iff_eq.mp (allFinAux_spec _ 22 h v.val v.isLt)

theorem n22r9_compl_k3Irregular : IsK3Irregular n22r9Graphᶜ := by
  have hst := allFinAux_spec _ 21 (Bool.and_eq_true_iff.mp n22r9Compl_check).2
  have hrev := injective_of_step_lt (fun i : Fin 22 => n22r9ComplTd (21 - i.val)) (fun i hi => by
    have h := hst (20 - i) (by omega)
    simp only [decide_eq_true_eq] at h
    have h1 : 20 - i + 1 = 21 - i := by omega
    have h2 : 20 - i = 21 - (i + 1) := by omega
    rwa [h1, h2] at h)
  intro u v heq
  rw [n22r9_compl_triangleDegree u, n22r9_compl_triangleDegree v] at heq
  have h2 := @hrev ⟨21 - u.val, by omega⟩ ⟨21 - v.val, by omega⟩ (by
    have hu : 21 - (21 - u.val) = u.val := by omega
    have hv : 21 - (21 - v.val) = v.val := by omega
    simpa [hu, hv] using heq)
  ext; simp only [Fin.mk.injEq] at h2; omega

theorem n22r9_compl_card_edges : n22r9Graphᶜ.edgeFinset.card = 132 := by
  have h := n22r9Graphᶜ.sum_degrees_eq_twice_card_edges
  have hd : ∀ v : Fin 22, n22r9Graphᶜ.degree v = 12 := n22r9_compl_regular
  simp [hd] at h; omega

theorem n22r9_compl_card_triangles : (n22r9Graphᶜ.cliqueFinset 3).card = 253 := by
  have h := sum_triangleDegree_eq_three_mul_card_triangles n22r9Graphᶜ
  have hs : (∑ v : Fin 22, triangleDegree n22r9Graphᶜ v) = 759 := by
    simp_rw [n22r9_compl_triangleDegree, sum_fin_eq_sumFinAux, n22r9Compl_td_sum]
  omega


/-! ### Explicit witness `ce24r9`: n = 24, r = 9, |E| = 108, T(G) = 100 (T - |E| = -8, T/|E| = 0.9259) -/

private def ce24r9Mask (i : ℕ) : ℕ :=
  if i < 12 then
    if i < 6 then
      if i < 3 then
        (if i < 1 then 159978 else (if i < 2 then 102165 else 1077482))
      else
        (if i < 4 then 8686869 else (if i < 5 then 2126058 else 1836821))
    else
      if i < 9 then
        (if i < 7 then 2690325 else (if i < 8 then 2625301 else 12976362))
      else
        (if i < 10 then 7225506 else (if i < 11 then 2642154 else 2707658))
  else
    if i < 18 then
      if i < 15 then
        (if i < 13 then 2673685 else (if i < 14 then 13991957 else 2629141))
      else
        (if i < 16 then 13840394 else (if i < 17 then 13805634 else 13992705))
    else
      if i < 21 then
        (if i < 19 then 13771560 else (if i < 20 then 2121440 else 13082660))
      else
        (if i < 22 then 548560 else (if i < 23 then 9937664 else 5742856))

private def ce24r9Nbrs (i : ℕ) : List ℕ :=
  if i < 12 then
    if i < 6 then
      if i < 3 then
        if i < 1 then
          [1, 3, 5, 6, 7, 12, 13, 14, 17]
        else
          (if i < 2 then [0, 2, 4, 8, 9, 10, 11, 15, 16] else [1, 3, 5, 6, 7, 12, 13, 14, 20])
      else
        if i < 4 then
          [0, 2, 4, 8, 10, 11, 15, 18, 23]
        else
          (if i < 5 then [1, 3, 5, 6, 7, 12, 13, 14, 21] else [0, 2, 4, 8, 9, 10, 18, 19, 20])
    else
      if i < 9 then
        if i < 7 then
          [0, 2, 4, 8, 10, 11, 16, 19, 21]
        else
          (if i < 8 then [0, 2, 4, 8, 9, 10, 11, 19, 21] else [1, 3, 5, 6, 7, 17, 18, 22, 23])
      else
        if i < 10 then
          [1, 5, 7, 14, 17, 18, 19, 21, 22]
        else
          (if i < 11 then [1, 3, 5, 6, 7, 12, 14, 19, 21] else [1, 3, 6, 7, 12, 14, 16, 19, 21])
  else
    if i < 18 then
      if i < 15 then
        if i < 13 then
          [0, 2, 4, 10, 11, 14, 15, 19, 21]
        else
          (if i < 14 then [0, 2, 4, 15, 16, 18, 20, 22, 23] else [0, 2, 4, 9, 10, 11, 12, 19, 21])
      else
        if i < 16 then
          [1, 3, 12, 13, 16, 17, 20, 22, 23]
        else
          (if i < 17 then [1, 6, 11, 13, 15, 17, 20, 22, 23] else [0, 8, 9, 15, 16, 18, 20, 22, 23])
    else
      if i < 21 then
        if i < 19 then
          [3, 5, 8, 9, 13, 17, 20, 22, 23]
        else
          (if i < 20 then [5, 6, 7, 9, 10, 11, 12, 14, 21] else [2, 5, 13, 15, 16, 17, 18, 22, 23])
      else
        if i < 22 then
          [4, 6, 7, 9, 10, 11, 12, 14, 19]
        else
          (if i < 23 then [8, 9, 13, 15, 16, 17, 18, 20, 23] else [3, 8, 13, 15, 16, 17, 18, 20, 22])

private def ce24r9Td (i : ℕ) : ℕ :=
  if i < 12 then
    if i < 6 then
      if i < 3 then
        (if i < 1 then 1 else (if i < 2 then 2 else 3))
      else
        (if i < 4 then 4 else (if i < 5 then 5 else 6))
    else
      if i < 9 then
        (if i < 7 then 7 else (if i < 8 then 8 else 9))
      else
        (if i < 10 then 10 else (if i < 11 then 11 else 12))
  else
    if i < 18 then
      if i < 15 then
        (if i < 13 then 13 else (if i < 14 then 14 else 15))
      else
        (if i < 16 then 16 else (if i < 17 then 17 else 18))
    else
      if i < 21 then
        (if i < 19 then 19 else (if i < 20 then 20 else 21))
      else
        (if i < 22 then 22 else (if i < 23 then 23 else 24))

private def ce24r9Parent (i : ℕ) : ℕ :=
  if i < 12 then
    if i < 6 then
      if i < 3 then
        (if i < 1 then 0 else (if i < 2 then 0 else 1))
      else
        (if i < 4 then 0 else (if i < 5 then 1 else 0))
    else
      if i < 9 then
        (if i < 7 then 0 else (if i < 8 then 0 else 1))
      else
        (if i < 10 then 1 else (if i < 11 then 1 else 1))
  else
    if i < 18 then
      if i < 15 then
        (if i < 13 then 0 else (if i < 14 then 0 else 0))
      else
        (if i < 16 then 1 else (if i < 17 then 1 else 0))
    else
      if i < 21 then
        (if i < 19 then 3 else (if i < 20 then 5 else 5))
      else
        (if i < 22 then 6 else (if i < 23 then 13 else 3))

private def ce24r9Dist (i : ℕ) : ℕ :=
  if i < 12 then
    if i < 6 then
      if i < 3 then
        (if i < 1 then 0 else (if i < 2 then 1 else 2))
      else
        (if i < 4 then 1 else (if i < 5 then 2 else 1))
    else
      if i < 9 then
        (if i < 7 then 1 else (if i < 8 then 1 else 2))
      else
        (if i < 10 then 2 else (if i < 11 then 2 else 2))
  else
    if i < 18 then
      if i < 15 then
        (if i < 13 then 1 else (if i < 14 then 1 else 1))
      else
        (if i < 16 then 2 else (if i < 17 then 2 else 1))
    else
      if i < 21 then
        (if i < 19 then 2 else (if i < 20 then 2 else 2))
      else
        (if i < 22 then 2 else (if i < 23 then 2 else 2))

private theorem ce24r9_check :
    checkMaskGraph 24 9 ce24r9Mask ce24r9Nbrs ce24r9Td ce24r9Parent ce24r9Dist = true := rfl

private theorem ce24r9_td_sum : sumFinAux ce24r9Td 24 = 300 := rfl

/-- Connected 9-regular K₃-irregular graph on 24 vertices (|E| = 108, T = 100, T - |E| = -8). -/
def ce24r9Graph : SimpleGraph (Fin 24) where
  Adj u v := Nat.testBit (ce24r9Mask u.val) v.val = true
  symm := (maskSimpleGraph ce24r9Mask ce24r9Nbrs ce24r9Td ce24r9Parent ce24r9Dist ce24r9_check).symm
  loopless := (maskSimpleGraph ce24r9Mask ce24r9Nbrs ce24r9Td ce24r9Parent ce24r9Dist ce24r9_check).loopless

instance ce24r9Graph_decAdj : DecidableRel ce24r9Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (Nat.testBit (ce24r9Mask u.val) v.val = true))

private theorem ce24r9_props :
    ce24r9Graph.Connected ∧
    ce24r9Graph.IsRegularOfDegree 9 ∧
    (∀ v : Fin 24, triangleDegree ce24r9Graph v = ce24r9Td v.val) ∧
    IsK3Irregular ce24r9Graph ∧
    2 * ce24r9Graph.edgeFinset.card = 24 * 9 ∧
    3 * (ce24r9Graph.cliqueFinset 3).card = 300 :=
  maskSimpleGraph_props (by omega : 0 < 24) ce24r9Graph ce24r9Mask ce24r9Nbrs ce24r9Td
    ce24r9Parent ce24r9Dist (fun _ _ => Iff.rfl) ce24r9_check ce24r9_td_sum

theorem ce24r9_connected : ce24r9Graph.Connected := ce24r9_props.1
theorem ce24r9_regular : ce24r9Graph.IsRegularOfDegree 9 := ce24r9_props.2.1
theorem ce24r9_triangleDegree (v : Fin 24) : triangleDegree ce24r9Graph v = ce24r9Td v.val :=
  ce24r9_props.2.2.1 v
theorem ce24r9_k3Irregular : IsK3Irregular ce24r9Graph := ce24r9_props.2.2.2.1
theorem ce24r9_card_edges : ce24r9Graph.edgeFinset.card = 108 := by
  have := ce24r9_props.2.2.2.2.1; omega
theorem ce24r9_card_triangles : (ce24r9Graph.cliqueFinset 3).card = 100 := by
  have := ce24r9_props.2.2.2.2.2; omega

/-- The `K₃`-degrees of `ce24r9Graph` are precisely `1, 2, …, 24` (`v ↦ v.val + 1`). -/
theorem ce24r9_triangleDegree_eq_add (v : Fin 24) :
    triangleDegree ce24r9Graph v = v.val + 1 := by
  rw [ce24r9_triangleDegree v]
  have h : allFinAux (fun i => ce24r9Td i == i + 1) 24 = true := rfl
  exact beq_iff_eq.mp (allFinAux_spec _ 24 h v.val v.isLt)

theorem ce24r9_triangles_strict_lt_edges :
    (ce24r9Graph.cliqueFinset 3).card < ce24r9Graph.edgeFinset.card := by
  rw [ce24r9_card_triangles, ce24r9_card_edges]; omega


/-! ### Explicit witness `n23r10`: n = 23, r = 10, |E| = 115, T(G) = 115 (T - |E| = +0, T/|E| = 1.0000) -/

private def n23r10Mask (i : ℕ) : ℕ :=
  if i < 11 then
    if i < 5 then
      if i < 2 then
        (if i < 1 then 1641196 else 5311212)
      else
        (if i < 3 then 423187 else (if i < 4 then 2413843 else 5835372))
    else
      if i < 8 then
        (if i < 6 then 2520083 else (if i < 7 then 6460691 else 2544899))
      else
        (if i < 9 then 5837516 else (if i < 10 then 2501907 else 2296556))
  else
    if i < 17 then
      if i < 14 then
        (if i < 12 then 2504211 else (if i < 13 then 2886124 else 5884452))
      else
        (if i < 15 then 6070444 else (if i < 16 then 5988552 else 5809427))
    else
      if i < 20 then
        (if i < 18 then 2395876 else (if i < 19 then 2251436 else 5370129))
      else
        (if i < 21 then 4841747 else (if i < 22 then 401128 else 1696082))

private def n23r10Nbrs (i : ℕ) : List ℕ :=
  if i < 11 then
    if i < 5 then
      if i < 2 then
        (if i < 1 then [2, 3, 5, 6, 7, 9, 11, 16, 19, 20] else [2, 3, 5, 6, 7, 9, 11, 16, 20, 22])
      else
        if i < 3 then
          [0, 1, 4, 8, 10, 12, 13, 14, 17, 18]
        else
          (if i < 4 then [0, 1, 4, 8, 10, 12, 14, 15, 18, 21] else [2, 3, 5, 6, 9, 11, 16, 19, 20, 22])
    else
      if i < 8 then
        if i < 6 then
          [0, 1, 4, 10, 12, 13, 14, 17, 18, 21]
        else
          (if i < 7 then [0, 1, 4, 8, 10, 12, 15, 17, 21, 22] else [0, 1, 8, 10, 12, 14, 15, 17, 18, 21])
      else
        if i < 9 then
          [2, 3, 6, 7, 9, 12, 16, 19, 20, 22]
        else
          (if i < 10 then [0, 1, 4, 8, 10, 11, 13, 17, 18, 21] else [2, 3, 5, 6, 7, 9, 11, 16, 17, 21])
  else
    if i < 17 then
      if i < 14 then
        if i < 12 then
          [0, 1, 4, 9, 10, 12, 13, 17, 18, 21]
        else
          (if i < 13 then [2, 3, 5, 6, 7, 8, 11, 18, 19, 21] else [2, 5, 9, 11, 14, 15, 16, 19, 20, 22])
      else
        if i < 15 then
          [2, 3, 5, 7, 13, 15, 18, 19, 20, 22]
        else
          (if i < 16 then [3, 6, 7, 13, 14, 16, 17, 19, 20, 22] else [0, 1, 4, 8, 10, 13, 15, 19, 20, 22])
    else
      if i < 20 then
        if i < 18 then
          [2, 5, 6, 7, 9, 10, 11, 15, 18, 21]
        else
          (if i < 19 then [2, 3, 5, 7, 9, 11, 12, 14, 17, 21] else [0, 4, 8, 12, 13, 14, 15, 16, 20, 22])
      else
        if i < 21 then
          [0, 1, 4, 8, 13, 14, 15, 16, 19, 22]
        else
          (if i < 22 then [3, 5, 6, 7, 9, 10, 11, 12, 17, 18] else [1, 4, 6, 8, 13, 14, 15, 16, 19, 20])

private def n23r10Td (i : ℕ) : ℕ :=
  if i < 11 then
    if i < 5 then
      if i < 2 then
        (if i < 1 then 4 else 5)
      else
        (if i < 3 then 6 else (if i < 4 then 7 else 8))
    else
      if i < 8 then
        (if i < 6 then 9 else (if i < 7 then 10 else 11))
      else
        (if i < 9 then 12 else (if i < 10 then 13 else 14))
  else
    if i < 17 then
      if i < 14 then
        (if i < 12 then 15 else (if i < 13 then 16 else 17))
      else
        (if i < 15 then 18 else (if i < 16 then 19 else 20))
    else
      if i < 20 then
        (if i < 18 then 21 else (if i < 19 then 22 else 23))
      else
        (if i < 21 then 24 else (if i < 22 then 25 else 26))

private def n23r10Parent (i : ℕ) : ℕ :=
  if i < 11 then
    if i < 5 then
      if i < 2 then
        (if i < 1 then 0 else 2)
      else
        (if i < 3 then 0 else (if i < 4 then 0 else 2))
    else
      if i < 8 then
        (if i < 6 then 0 else (if i < 7 then 0 else 0))
      else
        (if i < 9 then 2 else (if i < 10 then 0 else 2))
  else
    if i < 17 then
      if i < 14 then
        (if i < 12 then 0 else (if i < 13 then 2 else 2))
      else
        (if i < 15 then 2 else (if i < 16 then 3 else 0))
    else
      if i < 20 then
        (if i < 18 then 2 else (if i < 19 then 2 else 0))
      else
        (if i < 21 then 0 else (if i < 22 then 3 else 6))

private def n23r10Dist (i : ℕ) : ℕ :=
  if i < 11 then
    if i < 5 then
      if i < 2 then
        (if i < 1 then 0 else 2)
      else
        (if i < 3 then 1 else (if i < 4 then 1 else 2))
    else
      if i < 8 then
        (if i < 6 then 1 else (if i < 7 then 1 else 1))
      else
        (if i < 9 then 2 else (if i < 10 then 1 else 2))
  else
    if i < 17 then
      if i < 14 then
        (if i < 12 then 1 else (if i < 13 then 2 else 2))
      else
        (if i < 15 then 2 else (if i < 16 then 2 else 1))
    else
      if i < 20 then
        (if i < 18 then 2 else (if i < 19 then 2 else 1))
      else
        (if i < 21 then 1 else (if i < 22 then 2 else 2))

private theorem n23r10_check :
    checkMaskGraph 23 10 n23r10Mask n23r10Nbrs n23r10Td n23r10Parent n23r10Dist = true := rfl

private theorem n23r10_td_sum : sumFinAux n23r10Td 23 = 345 := rfl

/-- Connected 10-regular K₃-irregular graph on 23 vertices (|E| = 115, T = 115, T - |E| = +0). -/
def n23r10Graph : SimpleGraph (Fin 23) where
  Adj u v := Nat.testBit (n23r10Mask u.val) v.val = true
  symm := (maskSimpleGraph n23r10Mask n23r10Nbrs n23r10Td n23r10Parent n23r10Dist n23r10_check).symm
  loopless := (maskSimpleGraph n23r10Mask n23r10Nbrs n23r10Td n23r10Parent n23r10Dist n23r10_check).loopless

instance n23r10Graph_decAdj : DecidableRel n23r10Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (Nat.testBit (n23r10Mask u.val) v.val = true))

private theorem n23r10_props :
    n23r10Graph.Connected ∧
    n23r10Graph.IsRegularOfDegree 10 ∧
    (∀ v : Fin 23, triangleDegree n23r10Graph v = n23r10Td v.val) ∧
    IsK3Irregular n23r10Graph ∧
    2 * n23r10Graph.edgeFinset.card = 23 * 10 ∧
    3 * (n23r10Graph.cliqueFinset 3).card = 345 :=
  maskSimpleGraph_props (by omega : 0 < 23) n23r10Graph n23r10Mask n23r10Nbrs n23r10Td
    n23r10Parent n23r10Dist (fun _ _ => Iff.rfl) n23r10_check n23r10_td_sum

theorem n23r10_connected : n23r10Graph.Connected := n23r10_props.1
theorem n23r10_regular : n23r10Graph.IsRegularOfDegree 10 := n23r10_props.2.1
theorem n23r10_triangleDegree (v : Fin 23) : triangleDegree n23r10Graph v = n23r10Td v.val :=
  n23r10_props.2.2.1 v
theorem n23r10_k3Irregular : IsK3Irregular n23r10Graph := n23r10_props.2.2.2.1
theorem n23r10_card_edges : n23r10Graph.edgeFinset.card = 115 := by
  have := n23r10_props.2.2.2.2.1; omega
theorem n23r10_card_triangles : (n23r10Graph.cliqueFinset 3).card = 115 := by
  have := n23r10_props.2.2.2.2.2; omega

/-- The `K₃`-degrees of `n23r10Graph` are precisely `4, 5, …, 26` (`v ↦ v.val + 4`). -/
theorem n23r10_triangleDegree_eq_add (v : Fin 23) :
    triangleDegree n23r10Graph v = v.val + 4 := by
  rw [n23r10_triangleDegree v]
  have h : allFinAux (fun i => n23r10Td i == i + 4) 23 = true := rfl
  exact beq_iff_eq.mp (allFinAux_spec _ 23 h v.val v.isLt)

theorem n23r10_triangles_le_edges :
    (n23r10Graph.cliqueFinset 3).card ≤ n23r10Graph.edgeFinset.card := by
  rw [n23r10_card_triangles, n23r10_card_edges]


/-! ### Explicit witness `ce24r10`: n = 24, r = 10, |E| = 120, T(G) = 108 (T - |E| = -12, T/|E| = 0.9000) -/

private def ce24r10Mask (i : ℕ) : ℕ :=
  if i < 12 then
    if i < 6 then
      if i < 3 then
        (if i < 1 then 1181684 else (if i < 2 then 8521716 else 2226187))
      else
        (if i < 4 then 9569268 else (if i < 5 then 6354955 else 4843531))
    else
      if i < 9 then
        (if i < 7 then 6895627 else (if i < 8 then 7100427 else 7104523))
      else
        (if i < 10 then 9558027 else (if i < 11 then 14997507 else 6293492))
  else
    if i < 18 then
      if i < 15 then
        (if i < 13 then 8816340 else (if i < 14 then 2031988 else 6817716))
      else
        (if i < 16 then 9836084 else (if i < 17 then 10363492 else 9809931))
    else
      if i < 21 then
        (if i < 19 then 9680256 else (if i < 20 then 7430624 else 9413129))
      else
        (if i < 22 then 4738516 else (if i < 23 then 2641392 else 1545738))

private def ce24r10Nbrs (i : ℕ) : List ℕ :=
  if i < 12 then
    if i < 6 then
      if i < 3 then
        if i < 1 then
          [2, 4, 5, 6, 7, 8, 9, 10, 17, 20]
        else
          (if i < 2 then [2, 4, 5, 6, 7, 8, 9, 10, 17, 23] else [0, 1, 3, 11, 12, 13, 14, 15, 16, 21])
      else
        if i < 4 then
          [2, 4, 5, 6, 7, 8, 9, 17, 20, 23]
        else
          (if i < 5 then [0, 1, 3, 11, 12, 13, 14, 15, 21, 22] else [0, 1, 3, 11, 13, 14, 15, 16, 19, 22])
    else
      if i < 9 then
        if i < 7 then
          [0, 1, 3, 11, 12, 13, 16, 19, 21, 22]
        else
          (if i < 8 then [0, 1, 3, 11, 12, 14, 18, 19, 21, 22] else [0, 1, 3, 11, 13, 14, 18, 19, 21, 22])
      else
        if i < 10 then
          [0, 1, 3, 11, 12, 14, 15, 16, 20, 23]
        else
          (if i < 11 then [0, 1, 11, 12, 14, 15, 18, 21, 22, 23] else [2, 4, 5, 6, 7, 8, 9, 10, 21, 22])
  else
    if i < 18 then
      if i < 15 then
        if i < 13 then
          [2, 4, 6, 7, 9, 10, 15, 17, 18, 23]
        else
          (if i < 14 then [2, 4, 5, 6, 8, 16, 17, 18, 19, 20] else [2, 4, 5, 7, 8, 9, 10, 19, 21, 22])
      else
        if i < 16 then
          [2, 4, 5, 9, 10, 12, 17, 18, 20, 23]
        else
          (if i < 17 then [2, 5, 6, 9, 13, 17, 18, 19, 20, 23] else [0, 1, 3, 12, 13, 15, 16, 18, 20, 23])
    else
      if i < 21 then
        if i < 19 then
          [7, 8, 10, 12, 13, 15, 16, 17, 20, 23]
        else
          (if i < 20 then [5, 6, 7, 8, 13, 14, 16, 20, 21, 22] else [0, 3, 9, 13, 15, 16, 17, 18, 19, 23])
      else
        if i < 22 then
          [2, 4, 6, 7, 8, 10, 11, 14, 19, 22]
        else
          (if i < 23 then [4, 5, 6, 7, 8, 10, 11, 14, 19, 21] else [1, 3, 9, 10, 12, 15, 16, 17, 18, 20])

private def ce24r10Td (i : ℕ) : ℕ :=
  if i < 12 then
    if i < 6 then
      if i < 3 then
        (if i < 1 then 2 else (if i < 2 then 3 else 4))
      else
        (if i < 4 then 5 else (if i < 5 then 6 else 7))
    else
      if i < 9 then
        (if i < 7 then 8 else (if i < 8 then 9 else 10))
      else
        (if i < 10 then 11 else (if i < 11 then 12 else 13))
  else
    if i < 18 then
      if i < 15 then
        (if i < 13 then 14 else (if i < 14 then 15 else 16))
      else
        (if i < 16 then 17 else (if i < 17 then 18 else 19))
    else
      if i < 21 then
        (if i < 19 then 20 else (if i < 20 then 21 else 22))
      else
        (if i < 22 then 23 else (if i < 23 then 24 else 25))

private def ce24r10Parent (i : ℕ) : ℕ :=
  if i < 12 then
    if i < 6 then
      if i < 3 then
        (if i < 1 then 0 else (if i < 2 then 2 else 0))
      else
        (if i < 4 then 2 else (if i < 5 then 0 else 0))
    else
      if i < 9 then
        (if i < 7 then 0 else (if i < 8 then 0 else 0))
      else
        (if i < 10 then 0 else (if i < 11 then 0 else 2))
  else
    if i < 18 then
      if i < 15 then
        (if i < 13 then 2 else (if i < 14 then 2 else 2))
      else
        (if i < 16 then 2 else (if i < 17 then 2 else 0))
    else
      if i < 21 then
        (if i < 19 then 7 else (if i < 20 then 5 else 0))
      else
        (if i < 22 then 2 else (if i < 23 then 4 else 9))

private def ce24r10Dist (i : ℕ) : ℕ :=
  if i < 12 then
    if i < 6 then
      if i < 3 then
        (if i < 1 then 0 else (if i < 2 then 2 else 1))
      else
        (if i < 4 then 2 else (if i < 5 then 1 else 1))
    else
      if i < 9 then
        (if i < 7 then 1 else (if i < 8 then 1 else 1))
      else
        (if i < 10 then 1 else (if i < 11 then 1 else 2))
  else
    if i < 18 then
      if i < 15 then
        (if i < 13 then 2 else (if i < 14 then 2 else 2))
      else
        (if i < 16 then 2 else (if i < 17 then 2 else 1))
    else
      if i < 21 then
        (if i < 19 then 2 else (if i < 20 then 2 else 1))
      else
        (if i < 22 then 2 else (if i < 23 then 2 else 2))

private theorem ce24r10_check :
    checkMaskGraph 24 10 ce24r10Mask ce24r10Nbrs ce24r10Td ce24r10Parent ce24r10Dist = true := rfl

private theorem ce24r10_td_sum : sumFinAux ce24r10Td 24 = 324 := rfl

/-- Connected 10-regular K₃-irregular graph on 24 vertices (|E| = 120, T = 108, T - |E| = -12). -/
def ce24r10Graph : SimpleGraph (Fin 24) where
  Adj u v := Nat.testBit (ce24r10Mask u.val) v.val = true
  symm := (maskSimpleGraph ce24r10Mask ce24r10Nbrs ce24r10Td ce24r10Parent ce24r10Dist ce24r10_check).symm
  loopless := (maskSimpleGraph ce24r10Mask ce24r10Nbrs ce24r10Td ce24r10Parent ce24r10Dist ce24r10_check).loopless

instance ce24r10Graph_decAdj : DecidableRel ce24r10Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (Nat.testBit (ce24r10Mask u.val) v.val = true))

private theorem ce24r10_props :
    ce24r10Graph.Connected ∧
    ce24r10Graph.IsRegularOfDegree 10 ∧
    (∀ v : Fin 24, triangleDegree ce24r10Graph v = ce24r10Td v.val) ∧
    IsK3Irregular ce24r10Graph ∧
    2 * ce24r10Graph.edgeFinset.card = 24 * 10 ∧
    3 * (ce24r10Graph.cliqueFinset 3).card = 324 :=
  maskSimpleGraph_props (by omega : 0 < 24) ce24r10Graph ce24r10Mask ce24r10Nbrs ce24r10Td
    ce24r10Parent ce24r10Dist (fun _ _ => Iff.rfl) ce24r10_check ce24r10_td_sum

theorem ce24r10_connected : ce24r10Graph.Connected := ce24r10_props.1
theorem ce24r10_regular : ce24r10Graph.IsRegularOfDegree 10 := ce24r10_props.2.1
theorem ce24r10_triangleDegree (v : Fin 24) : triangleDegree ce24r10Graph v = ce24r10Td v.val :=
  ce24r10_props.2.2.1 v
theorem ce24r10_k3Irregular : IsK3Irregular ce24r10Graph := ce24r10_props.2.2.2.1
theorem ce24r10_card_edges : ce24r10Graph.edgeFinset.card = 120 := by
  have := ce24r10_props.2.2.2.2.1; omega
theorem ce24r10_card_triangles : (ce24r10Graph.cliqueFinset 3).card = 108 := by
  have := ce24r10_props.2.2.2.2.2; omega

/-- The `K₃`-degrees of `ce24r10Graph` are precisely `2, 3, …, 25` (`v ↦ v.val + 2`). -/
theorem ce24r10_triangleDegree_eq_add (v : Fin 24) :
    triangleDegree ce24r10Graph v = v.val + 2 := by
  rw [ce24r10_triangleDegree v]
  have h : allFinAux (fun i => ce24r10Td i == i + 2) 24 = true := rfl
  exact beq_iff_eq.mp (allFinAux_spec _ 24 h v.val v.isLt)

theorem ce24r10_triangles_strict_lt_edges :
    (ce24r10Graph.cliqueFinset 3).card < ce24r10Graph.edgeFinset.card := by
  rw [ce24r10_card_triangles, ce24r10_card_edges]; omega


/-! ### Explicit witness `ce26r10`: n = 26, r = 10, |E| = 130, T(G) = 127 (T - |E| = -3, T/|E| = 0.9769) -/

private def ce26r10Mask (i : ℕ) : ℕ :=
  if i < 13 then
    if i < 6 then
      if i < 3 then
        (if i < 1 then 110252 else (if i < 2 then 8433324 else 938323))
      else
        (if i < 4 then 3031379 else (if i < 5 then 8498348 else 39080019))
    else
      if i < 9 then
        (if i < 7 then 21507244 else (if i < 8 then 11555155 else 51481228))
      else
        (if i < 11 then (if i < 10 then 53362947 else 55840851) else (if i < 12 then 10572115 else 12070052))
  else
    if i < 19 then
      if i < 16 then
        (if i < 14 then 15274067 else (if i < 15 then 11078316 else 55968019))
      else
        (if i < 17 then 11168017 else (if i < 18 then 55935500 else 54691372))
    else
      if i < 22 then
        (if i < 20 then 10580556 else (if i < 21 then 54695328 else 9009800))
      else
        (if i < 24 then (if i < 23 then 51815520 else 2717842) else (if i < 25 then 39225152 else 22447904))

private def ce26r10Nbrs (i : ℕ) : List ℕ :=
  if i < 13 then
    if i < 6 then
      if i < 3 then
        if i < 1 then
          [2, 3, 5, 7, 9, 10, 11, 13, 15, 16]
        else
          (if i < 2 then [2, 3, 5, 7, 9, 10, 11, 13, 15, 23] else [0, 1, 4, 6, 8, 12, 14, 17, 18, 19])
      else
        if i < 4 then
          [0, 1, 4, 6, 8, 14, 17, 18, 19, 21]
        else
          (if i < 5 then [2, 3, 5, 7, 10, 11, 13, 15, 16, 23] else [0, 1, 4, 6, 12, 14, 18, 20, 22, 25])
    else
      if i < 9 then
        if i < 7 then
          [2, 3, 5, 7, 10, 11, 13, 19, 22, 24]
        else
          (if i < 8 then [0, 1, 4, 6, 8, 12, 14, 20, 21, 23] else [2, 3, 7, 9, 11, 15, 16, 20, 24, 25])
      else
        if i < 11 then
          (if i < 10 then [0, 1, 8, 14, 17, 18, 19, 21, 24, 25] else [0, 1, 4, 6, 12, 18, 20, 22, 24, 25])
        else
          (if i < 12 then [0, 1, 4, 6, 8, 12, 14, 16, 21, 23] else [2, 5, 7, 10, 11, 13, 19, 20, 21, 23])
  else
    if i < 19 then
      if i < 16 then
        if i < 14 then
          [0, 1, 4, 6, 12, 16, 19, 21, 22, 23]
        else
          (if i < 15 then [2, 3, 5, 7, 9, 11, 16, 19, 21, 23] else [0, 1, 4, 8, 17, 18, 20, 22, 24, 25])
      else
        if i < 17 then
          [0, 4, 8, 11, 13, 14, 17, 19, 21, 23]
        else
          (if i < 18 then [2, 3, 9, 15, 16, 18, 20, 22, 24, 25] else [2, 3, 5, 9, 10, 15, 17, 22, 24, 25])
    else
      if i < 22 then
        if i < 20 then
          [2, 3, 6, 9, 12, 13, 14, 16, 21, 23]
        else
          (if i < 21 then [5, 7, 8, 10, 12, 15, 17, 22, 24, 25] else [3, 7, 9, 11, 12, 13, 14, 16, 19, 23])
      else
        if i < 24 then
          (if i < 23 then [5, 6, 10, 13, 15, 17, 18, 20, 24, 25] else [1, 4, 7, 11, 12, 13, 14, 16, 19, 21])
        else
          (if i < 25 then [6, 8, 9, 10, 15, 17, 18, 20, 22, 25] else [5, 8, 9, 10, 15, 17, 18, 20, 22, 24])

private def ce26r10Td (i : ℕ) : ℕ :=
  if i < 13 then
    if i < 6 then
      if i < 3 then
        (if i < 1 then 2 else (if i < 2 then 3 else 4))
      else
        (if i < 4 then 5 else (if i < 5 then 6 else 7))
    else
      if i < 9 then
        (if i < 7 then 8 else (if i < 8 then 9 else 10))
      else
        (if i < 11 then (if i < 10 then 11 else 12) else (if i < 12 then 13 else 14))
  else
    if i < 19 then
      if i < 16 then
        (if i < 14 then 15 else (if i < 15 then 16 else 17))
      else
        (if i < 17 then 18 else (if i < 18 then 19 else 20))
    else
      if i < 22 then
        (if i < 20 then 21 else (if i < 21 then 22 else 23))
      else
        (if i < 24 then (if i < 23 then 25 else 26) else (if i < 25 then 27 else 28))

private def ce26r10Parent (i : ℕ) : ℕ :=
  if i < 13 then
    if i < 6 then
      if i < 3 then
        (if i < 1 then 0 else (if i < 2 then 2 else 0))
      else
        (if i < 4 then 0 else (if i < 5 then 2 else 0))
    else
      if i < 9 then
        (if i < 7 then 2 else (if i < 8 then 0 else 2))
      else
        (if i < 11 then (if i < 10 then 0 else 0) else (if i < 12 then 0 else 2))
  else
    if i < 19 then
      if i < 16 then
        (if i < 14 then 0 else (if i < 15 then 2 else 0))
      else
        (if i < 17 then 0 else (if i < 18 then 2 else 2))
    else
      if i < 22 then
        (if i < 20 then 2 else (if i < 21 then 5 else 3))
      else
        (if i < 24 then (if i < 23 then 5 else 7) else (if i < 25 then 9 else 5))

private def ce26r10Dist (i : ℕ) : ℕ :=
  if i < 13 then
    if i < 6 then
      if i < 3 then
        (if i < 1 then 0 else (if i < 2 then 2 else 1))
      else
        (if i < 4 then 1 else (if i < 5 then 2 else 1))
    else
      if i < 9 then
        (if i < 7 then 2 else (if i < 8 then 1 else 2))
      else
        (if i < 11 then (if i < 10 then 1 else 1) else (if i < 12 then 1 else 2))
  else
    if i < 19 then
      if i < 16 then
        (if i < 14 then 1 else (if i < 15 then 2 else 1))
      else
        (if i < 17 then 1 else (if i < 18 then 2 else 2))
    else
      if i < 22 then
        (if i < 20 then 2 else (if i < 21 then 2 else 2))
      else
        (if i < 24 then (if i < 23 then 2 else 2) else (if i < 25 then 2 else 2))

private theorem ce26r10_check :
    checkMaskGraph 26 10 ce26r10Mask ce26r10Nbrs ce26r10Td ce26r10Parent ce26r10Dist = true := rfl

private theorem ce26r10_td_sum : sumFinAux ce26r10Td 26 = 381 := rfl

/-- Connected 10-regular K₃-irregular graph on 26 vertices (|E| = 130, T = 127, T - |E| = -3). -/
def ce26r10Graph : SimpleGraph (Fin 26) where
  Adj u v := Nat.testBit (ce26r10Mask u.val) v.val = true
  symm := (maskSimpleGraph ce26r10Mask ce26r10Nbrs ce26r10Td ce26r10Parent ce26r10Dist ce26r10_check).symm
  loopless := (maskSimpleGraph ce26r10Mask ce26r10Nbrs ce26r10Td ce26r10Parent ce26r10Dist ce26r10_check).loopless

instance ce26r10Graph_decAdj : DecidableRel ce26r10Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (Nat.testBit (ce26r10Mask u.val) v.val = true))

private theorem ce26r10_props :
    ce26r10Graph.Connected ∧
    ce26r10Graph.IsRegularOfDegree 10 ∧
    (∀ v : Fin 26, triangleDegree ce26r10Graph v = ce26r10Td v.val) ∧
    IsK3Irregular ce26r10Graph ∧
    2 * ce26r10Graph.edgeFinset.card = 26 * 10 ∧
    3 * (ce26r10Graph.cliqueFinset 3).card = 381 :=
  maskSimpleGraph_props (by omega : 0 < 26) ce26r10Graph ce26r10Mask ce26r10Nbrs ce26r10Td
    ce26r10Parent ce26r10Dist (fun _ _ => Iff.rfl) ce26r10_check ce26r10_td_sum

theorem ce26r10_connected : ce26r10Graph.Connected := ce26r10_props.1
theorem ce26r10_regular : ce26r10Graph.IsRegularOfDegree 10 := ce26r10_props.2.1
theorem ce26r10_triangleDegree (v : Fin 26) : triangleDegree ce26r10Graph v = ce26r10Td v.val :=
  ce26r10_props.2.2.1 v
theorem ce26r10_k3Irregular : IsK3Irregular ce26r10Graph := ce26r10_props.2.2.2.1
theorem ce26r10_card_edges : ce26r10Graph.edgeFinset.card = 130 := by
  have := ce26r10_props.2.2.2.2.1; omega
theorem ce26r10_card_triangles : (ce26r10Graph.cliqueFinset 3).card = 127 := by
  have := ce26r10_props.2.2.2.2.2; omega

theorem ce26r10_triangles_strict_lt_edges :
    (ce26r10Graph.cliqueFinset 3).card < ce26r10Graph.edgeFinset.card := by
  rw [ce26r10_card_triangles, ce26r10_card_edges]; omega


/-! ### Explicit witness `ce28r11`: n = 28, r = 11, |E| = 154, T(G) = 150 (T - |E| = -4, T/|E| = 0.9740) -/

private def ce28r11Mask (i : ℕ) : ℕ :=
  if i < 14 then
    if i < 7 then
      if i < 3 then
        (if i < 1 then 1202036 else (if i < 2 then 8542068 else 5089419))
      else
        (if i < 5 then (if i < 4 then 135288692 else 54634635) else (if i < 6 then 103385227 else 73705611))
    else
      if i < 10 then
        (if i < 8 then 84023156 else (if i < 9 then 174629003 else 154738827))
      else
        (if i < 12 then (if i < 11 then 180947083 else 84964468) else (if i < 13 then 86321291 else 77732692))
  else
    if i < 21 then
      if i < 17 then
        (if i < 15 then 86476811 else (if i < 16 then 177488244 else 86136372))
      else
        (if i < 19 then (if i < 18 then 94986371 else 198234180) else (if i < 20 then 181536548 else 181176841))
    else
      if i < 24 then
        (if i < 22 then 84112224 else (if i < 23 then 177997140 else 173974530))
      else
        (if i < 26 then (if i < 25 then 69687952 else 148669744) else (if i < 27 then 19101920 else 48006920))

private def ce28r11Nbrs (i : ℕ) : List ℕ :=
  if i < 14 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          [2, 4, 5, 6, 8, 9, 10, 12, 14, 17, 20]
        else
          (if i < 2 then [2, 4, 5, 6, 8, 9, 10, 12, 14, 17, 23] else [0, 1, 3, 7, 11, 13, 15, 16, 18, 19, 22])
      else
        if i < 5 then
          (if i < 4 then [2, 4, 5, 6, 8, 9, 10, 12, 14, 20, 27] else [0, 1, 3, 7, 11, 13, 15, 16, 22, 24, 25])
        else
          (if i < 6 then [0, 1, 3, 7, 11, 15, 16, 19, 21, 25, 26] else [0, 1, 3, 7, 11, 13, 15, 18, 21, 22, 26])
    else
      if i < 10 then
        if i < 8 then
          [2, 4, 5, 6, 8, 9, 10, 12, 17, 24, 26]
        else
          (if i < 9 then [0, 1, 3, 7, 13, 15, 19, 21, 22, 25, 27] else [0, 1, 3, 7, 13, 16, 19, 20, 21, 24, 27])
      else
        if i < 12 then
          (if i < 11 then [0, 1, 3, 7, 11, 16, 19, 22, 23, 25, 27] else [2, 4, 5, 6, 10, 12, 13, 14, 20, 24, 26])
        else
          (if i < 13 then [0, 1, 3, 7, 11, 13, 16, 18, 21, 24, 26] else [2, 4, 6, 8, 9, 11, 12, 17, 21, 23, 26])
  else
    if i < 21 then
      if i < 17 then
        if i < 15 then
          [0, 1, 3, 11, 15, 16, 17, 18, 21, 24, 26]
        else
          (if i < 16 then [2, 4, 5, 6, 8, 14, 18, 20, 23, 25, 27] else [2, 4, 5, 9, 10, 12, 14, 17, 21, 24, 26])
      else
        if i < 19 then
          (if i < 18 then [0, 1, 7, 13, 14, 16, 19, 21, 23, 24, 26] else [2, 6, 12, 14, 15, 20, 22, 23, 24, 25, 27])
        else
          (if i < 20 then [2, 5, 8, 9, 10, 17, 20, 22, 23, 25, 27] else [0, 3, 9, 11, 15, 18, 19, 22, 23, 25, 27])
    else
      if i < 24 then
        if i < 22 then
          [5, 6, 8, 9, 12, 13, 14, 16, 17, 24, 26]
        else
          (if i < 23 then [2, 4, 6, 8, 10, 18, 19, 20, 23, 25, 27] else [1, 10, 13, 15, 17, 18, 19, 20, 22, 25, 27])
      else
        if i < 26 then
          (if i < 25 then [4, 7, 9, 11, 12, 14, 16, 17, 18, 21, 26] else [4, 5, 8, 10, 15, 18, 19, 20, 22, 23, 27])
        else
          (if i < 27 then [5, 6, 7, 11, 12, 13, 14, 16, 17, 21, 24] else [3, 8, 9, 10, 15, 18, 19, 20, 22, 23, 25])

private def ce28r11Td (i : ℕ) : ℕ :=
  if i < 14 then
    if i < 7 then
      if i < 3 then
        (if i < 1 then 2 else (if i < 2 then 3 else 4))
      else
        (if i < 5 then (if i < 4 then 5 else 6) else (if i < 6 then 7 else 8))
    else
      if i < 10 then
        (if i < 8 then 9 else (if i < 9 then 10 else 11))
      else
        (if i < 12 then (if i < 11 then 12 else 13) else (if i < 13 then 14 else 15))
  else
    if i < 21 then
      if i < 17 then
        (if i < 15 then 16 else (if i < 16 then 17 else 18))
      else
        (if i < 19 then (if i < 18 then 19 else 21) else (if i < 20 then 22 else 23))
    else
      if i < 24 then
        (if i < 22 then 24 else (if i < 23 then 25 else 26))
      else
        (if i < 26 then (if i < 25 then 27 else 30) else (if i < 27 then 31 else 32))

private def ce28r11Parent (i : ℕ) : ℕ :=
  if i < 14 then
    if i < 7 then
      if i < 3 then
        (if i < 1 then 0 else (if i < 2 then 2 else 0))
      else
        (if i < 5 then (if i < 4 then 2 else 0) else (if i < 6 then 0 else 0))
    else
      if i < 10 then
        (if i < 8 then 2 else (if i < 9 then 0 else 0))
      else
        (if i < 12 then (if i < 11 then 0 else 2) else (if i < 13 then 0 else 2))
  else
    if i < 21 then
      if i < 17 then
        (if i < 15 then 0 else (if i < 16 then 2 else 2))
      else
        (if i < 19 then (if i < 18 then 0 else 2) else (if i < 20 then 2 else 0))
    else
      if i < 24 then
        (if i < 22 then 5 else (if i < 23 then 2 else 10))
      else
        (if i < 26 then (if i < 25 then 4 else 4) else (if i < 27 then 5 else 8))

private def ce28r11Dist (i : ℕ) : ℕ :=
  if i < 14 then
    if i < 7 then
      if i < 3 then
        (if i < 1 then 0 else (if i < 2 then 2 else 1))
      else
        (if i < 5 then (if i < 4 then 2 else 1) else (if i < 6 then 1 else 1))
    else
      if i < 10 then
        (if i < 8 then 2 else (if i < 9 then 1 else 1))
      else
        (if i < 12 then (if i < 11 then 1 else 2) else (if i < 13 then 1 else 2))
  else
    if i < 21 then
      if i < 17 then
        (if i < 15 then 1 else (if i < 16 then 2 else 2))
      else
        (if i < 19 then (if i < 18 then 1 else 2) else (if i < 20 then 2 else 1))
    else
      if i < 24 then
        (if i < 22 then 2 else (if i < 23 then 2 else 2))
      else
        (if i < 26 then (if i < 25 then 2 else 2) else (if i < 27 then 2 else 2))

private theorem ce28r11_check :
    checkMaskGraph 28 11 ce28r11Mask ce28r11Nbrs ce28r11Td ce28r11Parent ce28r11Dist = true := rfl

private theorem ce28r11_td_sum : sumFinAux ce28r11Td 28 = 450 := rfl

/-- Connected 11-regular K₃-irregular graph on 28 vertices (|E| = 154, T = 150, T - |E| = -4). -/
def ce28r11Graph : SimpleGraph (Fin 28) where
  Adj u v := Nat.testBit (ce28r11Mask u.val) v.val = true
  symm := (maskSimpleGraph ce28r11Mask ce28r11Nbrs ce28r11Td ce28r11Parent ce28r11Dist ce28r11_check).symm
  loopless := (maskSimpleGraph ce28r11Mask ce28r11Nbrs ce28r11Td ce28r11Parent ce28r11Dist ce28r11_check).loopless

instance ce28r11Graph_decAdj : DecidableRel ce28r11Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (Nat.testBit (ce28r11Mask u.val) v.val = true))

private theorem ce28r11_props :
    ce28r11Graph.Connected ∧
    ce28r11Graph.IsRegularOfDegree 11 ∧
    (∀ v : Fin 28, triangleDegree ce28r11Graph v = ce28r11Td v.val) ∧
    IsK3Irregular ce28r11Graph ∧
    2 * ce28r11Graph.edgeFinset.card = 28 * 11 ∧
    3 * (ce28r11Graph.cliqueFinset 3).card = 450 :=
  maskSimpleGraph_props (by omega : 0 < 28) ce28r11Graph ce28r11Mask ce28r11Nbrs ce28r11Td
    ce28r11Parent ce28r11Dist (fun _ _ => Iff.rfl) ce28r11_check ce28r11_td_sum

theorem ce28r11_connected : ce28r11Graph.Connected := ce28r11_props.1
theorem ce28r11_regular : ce28r11Graph.IsRegularOfDegree 11 := ce28r11_props.2.1
theorem ce28r11_triangleDegree (v : Fin 28) : triangleDegree ce28r11Graph v = ce28r11Td v.val :=
  ce28r11_props.2.2.1 v
theorem ce28r11_k3Irregular : IsK3Irregular ce28r11Graph := ce28r11_props.2.2.2.1
theorem ce28r11_card_edges : ce28r11Graph.edgeFinset.card = 154 := by
  have := ce28r11_props.2.2.2.2.1; omega
theorem ce28r11_card_triangles : (ce28r11Graph.cliqueFinset 3).card = 150 := by
  have := ce28r11_props.2.2.2.2.2; omega

theorem ce28r11_triangles_strict_lt_edges :
    (ce28r11Graph.cliqueFinset 3).card < ce28r11Graph.edgeFinset.card := by
  rw [ce28r11_card_triangles, ce28r11_card_edges]; omega


/-! ### Explicit witness `ce28r12`: n = 28, r = 12, |E| = 168, T(G) = 164 (T - |E| = -4, T/|E| = 0.9762) -/

private def ce28r12Mask (i : ℕ) : ℕ :=
  if i < 14 then
    if i < 7 then
      if i < 3 then
        (if i < 1 then 9486008 else (if i < 2 then 135315128 else 143670968))
      else
        (if i < 5 then (if i < 4 then 19874119 else 40583495) else (if i < 6 then 40714567 else 201375416))
    else
      if i < 10 then
        (if i < 8 then 89014599 else (if i < 9 then 50380472 else 235864391))
      else
        (if i < 12 then (if i < 11 then 109527367 else 254296391) else (if i < 13 then 51233095 else 224543047))
  else
    if i < 21 then
      if i < 17 then
        (if i < 15 then 101235896 else (if i < 16 then 15552835 else 61904440))
      else
        (if i < 19 then (if i < 18 then 244590232 else 14325416) else (if i < 20 then 42261176 else 233242631))
    else
      if i < 24 then
        (if i < 22 then 164735032 else (if i < 23 then 229941424 else 41911301))
      else
        (if i < 26 then (if i < 25 then 208746888 else 9133872) else (if i < 27 then 156397248 else 91368006))

private def ce28r12Nbrs (i : ℕ) : List ℕ :=
  if i < 14 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          [3, 4, 5, 7, 9, 10, 11, 12, 13, 15, 20, 23]
        else
          (if i < 2 then [3, 4, 5, 7, 9, 10, 11, 12, 13, 15, 20, 27] else [3, 4, 5, 7, 9, 10, 11, 12, 13, 20, 23, 27])
      else
        if i < 5 then
          (if i < 4 then [0, 1, 2, 6, 8, 14, 16, 17, 18, 19, 21, 24] else [0, 1, 2, 6, 8, 14, 16, 17, 19, 21, 22, 25])
        else
          (if i < 6 then [0, 1, 2, 6, 8, 14, 16, 18, 19, 21, 22, 25] else [3, 4, 5, 7, 9, 10, 11, 12, 13, 15, 26, 27])
    else
      if i < 10 then
        if i < 8 then
          [0, 1, 2, 6, 8, 14, 17, 18, 19, 22, 24, 26]
        else
          (if i < 9 then [3, 4, 5, 7, 9, 10, 11, 12, 13, 15, 24, 25] else [0, 1, 2, 6, 8, 16, 17, 18, 19, 25, 26, 27])
      else
        if i < 12 then
          (if i < 11 then [0, 1, 2, 6, 8, 14, 16, 17, 18, 23, 25, 26] else [0, 1, 2, 6, 8, 14, 19, 21, 24, 25, 26, 27])
        else
          (if i < 13 then [0, 1, 2, 6, 8, 14, 15, 16, 18, 19, 24, 25] else [0, 1, 2, 6, 8, 14, 17, 21, 22, 24, 26, 27])
  else
    if i < 21 then
      if i < 17 then
        if i < 15 then
          [3, 4, 5, 7, 10, 11, 12, 13, 15, 19, 25, 26]
        else
          (if i < 16 then [0, 1, 6, 8, 12, 14, 16, 18, 19, 21, 22, 23] else [3, 4, 5, 9, 10, 12, 15, 20, 21, 23, 24, 25])
      else
        if i < 19 then
          (if i < 18 then [3, 4, 7, 9, 10, 13, 18, 20, 23, 25, 26, 27] else [3, 5, 7, 9, 10, 12, 15, 17, 19, 20, 22, 23])
        else
          (if i < 20 then [3, 4, 5, 7, 9, 11, 12, 14, 15, 18, 23, 25] else [0, 1, 2, 16, 17, 18, 21, 22, 23, 24, 26, 27])
    else
      if i < 24 then
        if i < 22 then
          [3, 4, 5, 11, 13, 15, 16, 20, 22, 23, 24, 27]
        else
          if i < 23 then
            [4, 5, 7, 13, 15, 18, 20, 21, 23, 24, 26, 27]
          else
            [0, 2, 10, 15, 16, 17, 18, 19, 20, 21, 22, 25]
      else
        if i < 26 then
          (if i < 25 then [3, 7, 8, 11, 12, 13, 16, 20, 21, 22, 26, 27] else [4, 5, 8, 9, 10, 11, 12, 14, 16, 17, 19, 23])
        else
          (if i < 27 then [6, 7, 9, 10, 11, 13, 14, 17, 20, 22, 24, 27] else [1, 2, 6, 9, 11, 13, 17, 20, 21, 22, 24, 26])

private def ce28r12Td (i : ℕ) : ℕ :=
  if i < 14 then
    if i < 7 then
      if i < 3 then
        (if i < 1 then 4 else (if i < 2 then 5 else 6))
      else
        (if i < 5 then (if i < 4 then 7 else 8) else (if i < 6 then 9 else 10))
    else
      if i < 10 then
        (if i < 8 then 11 else (if i < 9 then 12 else 13))
      else
        (if i < 12 then (if i < 11 then 14 else 15) else (if i < 13 then 16 else 17))
  else
    if i < 21 then
      if i < 17 then
        (if i < 15 then 18 else (if i < 16 then 19 else 20))
      else
        (if i < 19 then (if i < 18 then 21 else 22) else (if i < 20 then 23 else 24))
    else
      if i < 24 then
        (if i < 22 then 25 else (if i < 23 then 26 else 27))
      else
        (if i < 26 then (if i < 25 then 28 else 29) else (if i < 27 then 30 else 33))

private def ce28r12Parent (i : ℕ) : ℕ :=
  if i < 14 then
    if i < 7 then
      if i < 3 then
        (if i < 1 then 0 else (if i < 2 then 3 else 3))
      else
        (if i < 5 then (if i < 4 then 0 else 0) else (if i < 6 then 0 else 3))
    else
      if i < 10 then
        (if i < 8 then 0 else (if i < 9 then 3 else 0))
      else
        (if i < 12 then (if i < 11 then 0 else 0) else (if i < 13 then 0 else 0))
  else
    if i < 21 then
      if i < 17 then
        (if i < 15 then 3 else (if i < 16 then 0 else 3))
      else
        (if i < 19 then (if i < 18 then 3 else 3) else (if i < 20 then 3 else 0))
    else
      if i < 24 then
        (if i < 22 then 3 else (if i < 23 then 4 else 0))
      else
        (if i < 26 then (if i < 25 then 3 else 4) else (if i < 27 then 7 else 9))

private def ce28r12Dist (i : ℕ) : ℕ :=
  if i < 14 then
    if i < 7 then
      if i < 3 then
        (if i < 1 then 0 else (if i < 2 then 2 else 2))
      else
        (if i < 5 then (if i < 4 then 1 else 1) else (if i < 6 then 1 else 2))
    else
      if i < 10 then
        (if i < 8 then 1 else (if i < 9 then 2 else 1))
      else
        (if i < 12 then (if i < 11 then 1 else 1) else (if i < 13 then 1 else 1))
  else
    if i < 21 then
      if i < 17 then
        (if i < 15 then 2 else (if i < 16 then 1 else 2))
      else
        (if i < 19 then (if i < 18 then 2 else 2) else (if i < 20 then 2 else 1))
    else
      if i < 24 then
        (if i < 22 then 2 else (if i < 23 then 2 else 1))
      else
        (if i < 26 then (if i < 25 then 2 else 2) else (if i < 27 then 2 else 2))

private theorem ce28r12_check :
    checkMaskGraph 28 12 ce28r12Mask ce28r12Nbrs ce28r12Td ce28r12Parent ce28r12Dist = true := rfl

private theorem ce28r12_td_sum : sumFinAux ce28r12Td 28 = 492 := rfl

/-- Connected 12-regular K₃-irregular graph on 28 vertices (|E| = 168, T = 164, T - |E| = -4). -/
def ce28r12Graph : SimpleGraph (Fin 28) where
  Adj u v := Nat.testBit (ce28r12Mask u.val) v.val = true
  symm := (maskSimpleGraph ce28r12Mask ce28r12Nbrs ce28r12Td ce28r12Parent ce28r12Dist ce28r12_check).symm
  loopless := (maskSimpleGraph ce28r12Mask ce28r12Nbrs ce28r12Td ce28r12Parent ce28r12Dist ce28r12_check).loopless

instance ce28r12Graph_decAdj : DecidableRel ce28r12Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (Nat.testBit (ce28r12Mask u.val) v.val = true))

private theorem ce28r12_props :
    ce28r12Graph.Connected ∧
    ce28r12Graph.IsRegularOfDegree 12 ∧
    (∀ v : Fin 28, triangleDegree ce28r12Graph v = ce28r12Td v.val) ∧
    IsK3Irregular ce28r12Graph ∧
    2 * ce28r12Graph.edgeFinset.card = 28 * 12 ∧
    3 * (ce28r12Graph.cliqueFinset 3).card = 492 :=
  maskSimpleGraph_props (by omega : 0 < 28) ce28r12Graph ce28r12Mask ce28r12Nbrs ce28r12Td
    ce28r12Parent ce28r12Dist (fun _ _ => Iff.rfl) ce28r12_check ce28r12_td_sum

theorem ce28r12_connected : ce28r12Graph.Connected := ce28r12_props.1
theorem ce28r12_regular : ce28r12Graph.IsRegularOfDegree 12 := ce28r12_props.2.1
theorem ce28r12_triangleDegree (v : Fin 28) : triangleDegree ce28r12Graph v = ce28r12Td v.val :=
  ce28r12_props.2.2.1 v
theorem ce28r12_k3Irregular : IsK3Irregular ce28r12Graph := ce28r12_props.2.2.2.1
theorem ce28r12_card_edges : ce28r12Graph.edgeFinset.card = 168 := by
  have := ce28r12_props.2.2.2.2.1; omega
theorem ce28r12_card_triangles : (ce28r12Graph.cliqueFinset 3).card = 164 := by
  have := ce28r12_props.2.2.2.2.2; omega

theorem ce28r12_triangles_strict_lt_edges :
    (ce28r12Graph.cliqueFinset 3).card < ce28r12Graph.edgeFinset.card := by
  rw [ce28r12_card_triangles, ce28r12_card_edges]; omega


/-! ### Explicit witness `ce32r13`: n = 32, r = 13, |E| = 208, T(G) = 190 (T - |E| = -18, T/|E| = 0.9135) -/

private def ce32r13Mask (i : ℕ) : ℕ :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        (if i < 2 then (if i < 1 then 2482032 else 537255792) else (if i < 3 then 539320176 else 539090800))
      else
        (if i < 6 then (if i < 5 then 182067343 else 165290127) else (if i < 7 then 1171792015 else 807769968))
    else
      if i < 12 then
        (if i < 10 then (if i < 9 then 1527390351 else 3444056207) else (if i < 11 then 496509071 else 2535071759))
      else
        (if i < 14 then (if i < 13 then 1723998351 else 874536816) else (if i < 15 then 916070415 else 869925003))
  else
    if i < 24 then
      if i < 20 then
        (if i < 18 then (if i < 17 then 3434217615 else 2200295728) else (if i < 19 then 3478257799 else 847302512))
      else
        (if i < 22 then (if i < 21 then 3422932080 else 4064485517) else (if i < 23 then 3810824816 else 956945520))
    else
      if i < 28 then
        (if i < 26 then (if i < 25 then 2294714208 else 1148115216) else (if i < 27 then 3256188480 else 3516204848))
      else
        (if i < 30 then (if i < 29 then 2829643136 else 283701390) else (if i < 31 then 2390037312 else 1568082432))

private def ce32r13Nbrs (i : ℕ) : List ℕ :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            [4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 18, 21]
          else
            [4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 18, 29]
        else
          if i < 3 then
            [4, 5, 6, 8, 9, 10, 11, 12, 14, 16, 18, 21, 29]
          else
            [4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 21, 29]
      else
        if i < 6 then
          if i < 5 then
            [0, 1, 2, 3, 7, 13, 17, 19, 20, 22, 23, 25, 27]
          else
            [0, 1, 2, 3, 7, 13, 17, 19, 20, 22, 23, 24, 27]
        else
          if i < 7 then
            [0, 1, 2, 3, 7, 13, 19, 20, 22, 23, 24, 26, 30]
          else
            [4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 21, 28, 29]
    else
      if i < 12 then
        if i < 10 then
          if i < 9 then
            [0, 1, 2, 3, 7, 13, 17, 19, 24, 25, 27, 28, 30]
          else
            [0, 1, 2, 3, 7, 13, 19, 22, 24, 26, 27, 30, 31]
        else
          if i < 11 then
            [0, 1, 2, 3, 7, 13, 19, 20, 23, 24, 26, 27, 28]
          else
            [0, 1, 2, 3, 13, 17, 19, 20, 24, 25, 26, 28, 31]
      else
        if i < 14 then
          if i < 13 then
            [0, 1, 2, 3, 7, 13, 17, 22, 23, 25, 26, 29, 30]
          else
            [4, 5, 6, 8, 9, 10, 11, 12, 14, 21, 26, 28, 29]
        else
          if i < 15 then
            [0, 1, 2, 3, 13, 17, 19, 20, 23, 25, 26, 28, 29]
          else
            [0, 1, 3, 7, 17, 19, 20, 22, 23, 24, 25, 28, 29]
  else
    if i < 24 then
      if i < 20 then
        if i < 18 then
          if i < 17 then
            [0, 1, 2, 3, 7, 17, 20, 21, 23, 26, 27, 30, 31]
          else
            [4, 5, 8, 11, 12, 14, 15, 16, 18, 21, 24, 25, 31]
        else
          if i < 19 then
            [0, 1, 2, 7, 17, 20, 22, 24, 25, 26, 27, 30, 31]
          else
            [4, 5, 6, 8, 9, 10, 11, 14, 15, 23, 25, 28, 29]
      else
        if i < 22 then
          if i < 21 then
            [4, 5, 6, 10, 11, 14, 15, 16, 18, 26, 27, 30, 31]
          else
            [0, 2, 3, 7, 13, 16, 17, 22, 25, 28, 29, 30, 31]
        else
          if i < 23 then
            [4, 5, 6, 9, 12, 15, 18, 21, 24, 25, 29, 30, 31]
          else
            [4, 5, 6, 10, 12, 14, 15, 16, 19, 24, 27, 28, 29]
    else
      if i < 28 then
        if i < 26 then
          if i < 25 then
            [5, 6, 8, 9, 10, 11, 15, 17, 18, 22, 23, 27, 31]
          else
            [4, 8, 11, 12, 14, 15, 17, 18, 19, 21, 22, 26, 30]
        else
          if i < 27 then
            [6, 9, 10, 11, 12, 13, 14, 16, 18, 20, 25, 30, 31]
          else
            [4, 5, 8, 9, 10, 16, 18, 20, 23, 24, 28, 30, 31]
      else
        if i < 30 then
          if i < 29 then
            [7, 8, 10, 11, 13, 14, 15, 19, 21, 23, 27, 29, 31]
          else
            [1, 2, 3, 7, 12, 13, 14, 15, 19, 21, 22, 23, 28]
        else
          if i < 31 then
            [6, 8, 9, 12, 16, 18, 20, 21, 22, 25, 26, 27, 31]
          else
            [9, 11, 16, 17, 18, 20, 21, 22, 24, 26, 27, 28, 30]

private def ce32r13Td (i : ℕ) : ℕ :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        (if i < 2 then (if i < 1 then 1 else 3) else (if i < 3 then 4 else 5))
      else
        (if i < 6 then (if i < 5 then 6 else 7) else (if i < 7 then 8 else 9))
    else
      if i < 12 then
        (if i < 10 then (if i < 9 then 10 else 11) else (if i < 11 then 12 else 13))
      else
        (if i < 14 then (if i < 13 then 14 else 15) else (if i < 15 then 16 else 17))
  else
    if i < 24 then
      if i < 20 then
        (if i < 18 then (if i < 17 then 18 else 19) else (if i < 19 then 20 else 21))
      else
        (if i < 22 then (if i < 21 then 22 else 23) else (if i < 23 then 24 else 25))
    else
      if i < 28 then
        (if i < 26 then (if i < 25 then 26 else 28) else (if i < 27 then 29 else 30))
      else
        (if i < 30 then (if i < 29 then 31 else 32) else (if i < 31 then 34 else 37))

private def ce32r13Parent (i : ℕ) : ℕ :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        (if i < 2 then (if i < 1 then 0 else 4) else (if i < 3 then 4 else 4))
      else
        (if i < 6 then (if i < 5 then 0 else 0) else (if i < 7 then 0 else 4))
    else
      if i < 12 then
        (if i < 10 then (if i < 9 then 0 else 0) else (if i < 11 then 0 else 0))
      else
        (if i < 14 then (if i < 13 then 0 else 4) else (if i < 15 then 0 else 0))
  else
    if i < 24 then
      if i < 20 then
        (if i < 18 then (if i < 17 then 0 else 4) else (if i < 19 then 0 else 4))
      else
        (if i < 22 then (if i < 21 then 4 else 0) else (if i < 23 then 4 else 4))
    else
      if i < 28 then
        (if i < 26 then (if i < 25 then 5 else 4) else (if i < 27 then 6 else 4))
      else
        (if i < 30 then (if i < 29 then 8 else 12) else (if i < 31 then 6 else 9))

private def ce32r13Dist (i : ℕ) : ℕ :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        (if i < 2 then (if i < 1 then 0 else 2) else (if i < 3 then 2 else 2))
      else
        (if i < 6 then (if i < 5 then 1 else 1) else (if i < 7 then 1 else 2))
    else
      if i < 12 then
        (if i < 10 then (if i < 9 then 1 else 1) else (if i < 11 then 1 else 1))
      else
        (if i < 14 then (if i < 13 then 1 else 2) else (if i < 15 then 1 else 1))
  else
    if i < 24 then
      if i < 20 then
        (if i < 18 then (if i < 17 then 1 else 2) else (if i < 19 then 1 else 2))
      else
        (if i < 22 then (if i < 21 then 2 else 1) else (if i < 23 then 2 else 2))
    else
      if i < 28 then
        (if i < 26 then (if i < 25 then 2 else 2) else (if i < 27 then 2 else 2))
      else
        (if i < 30 then (if i < 29 then 2 else 2) else (if i < 31 then 2 else 2))

private theorem ce32r13_check :
    checkMaskGraph 32 13 ce32r13Mask ce32r13Nbrs ce32r13Td ce32r13Parent ce32r13Dist = true := rfl

private theorem ce32r13_td_sum : sumFinAux ce32r13Td 32 = 570 := rfl

/-- Connected 13-regular K₃-irregular graph on 32 vertices (|E| = 208, T = 190, T - |E| = -18). -/
def ce32r13Graph : SimpleGraph (Fin 32) where
  Adj u v := Nat.testBit (ce32r13Mask u.val) v.val = true
  symm := (maskSimpleGraph ce32r13Mask ce32r13Nbrs ce32r13Td ce32r13Parent ce32r13Dist ce32r13_check).symm
  loopless := (maskSimpleGraph ce32r13Mask ce32r13Nbrs ce32r13Td ce32r13Parent ce32r13Dist ce32r13_check).loopless

instance ce32r13Graph_decAdj : DecidableRel ce32r13Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (Nat.testBit (ce32r13Mask u.val) v.val = true))

private theorem ce32r13_props :
    ce32r13Graph.Connected ∧
    ce32r13Graph.IsRegularOfDegree 13 ∧
    (∀ v : Fin 32, triangleDegree ce32r13Graph v = ce32r13Td v.val) ∧
    IsK3Irregular ce32r13Graph ∧
    2 * ce32r13Graph.edgeFinset.card = 32 * 13 ∧
    3 * (ce32r13Graph.cliqueFinset 3).card = 570 :=
  maskSimpleGraph_props (by omega : 0 < 32) ce32r13Graph ce32r13Mask ce32r13Nbrs ce32r13Td
    ce32r13Parent ce32r13Dist (fun _ _ => Iff.rfl) ce32r13_check ce32r13_td_sum

theorem ce32r13_connected : ce32r13Graph.Connected := ce32r13_props.1
theorem ce32r13_regular : ce32r13Graph.IsRegularOfDegree 13 := ce32r13_props.2.1
theorem ce32r13_triangleDegree (v : Fin 32) : triangleDegree ce32r13Graph v = ce32r13Td v.val :=
  ce32r13_props.2.2.1 v
theorem ce32r13_k3Irregular : IsK3Irregular ce32r13Graph := ce32r13_props.2.2.2.1
theorem ce32r13_card_edges : ce32r13Graph.edgeFinset.card = 208 := by
  have := ce32r13_props.2.2.2.2.1; omega
theorem ce32r13_card_triangles : (ce32r13Graph.cliqueFinset 3).card = 190 := by
  have := ce32r13_props.2.2.2.2.2; omega

theorem ce32r13_triangles_strict_lt_edges :
    (ce32r13Graph.cliqueFinset 3).card < ce32r13Graph.edgeFinset.card := by
  rw [ce32r13_card_triangles, ce32r13_card_edges]; omega


/-! ### Explicit witness `ce32r14`: n = 32, r = 14, |E| = 224, T(G) = 198 (T - |E| = -26, T/|E| = 0.8839) -/

private def ce32r14Mask (i : ℕ) : ℕ :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        (if i < 2 then (if i < 1 then 75856880 else 335903728) else (if i < 3 then 344030192 else 344284144))
      else
        (if i < 6 then (if i < 5 then 595231759 else 1232765967) else (if i < 7 then 2740618255 else 1769604111))
    else
      if i < 12 then
        (if i < 10 then (if i < 9 then 1802535951 else 3812131855) else (if i < 11 then 1418028016 else 3949101071))
      else
        (if i < 14 then (if i < 13 then 1333395471 else 3932849159) else (if i < 15 then 2590671887 else 470641520))
  else
    if i < 24 then
      if i < 20 then
        (if i < 18 then (if i < 17 then 2172552207 else 2225436912) else (if i < 19 then 2338030603 else 1619391216))
      else
        (if i < 22 then (if i < 21 then 897913840 else 2189654960) else (if i < 23 then 2298837488 else 2117731341))
    else
      if i < 28 then
        (if i < 26 then (if i < 25 then 2421496816 else 3366222672) else (if i < 27 then 4036137999 else 851769760))
      else
        (if i < 30 then (if i < 29 then 3985687566 else 1553476560) else (if i < 31 then 914898848 else 392653376))

private def ce32r14Nbrs (i : ℕ) : List ℕ :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            [4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 18, 23, 26]
          else
            [4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 18, 26, 28]
        else
          if i < 3 then
            [4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 23, 26, 28]
          else
            [4, 5, 6, 7, 8, 9, 11, 12, 14, 16, 18, 23, 26, 28]
      else
        if i < 6 then
          if i < 5 then
            [0, 1, 2, 3, 10, 15, 17, 19, 20, 21, 22, 24, 25, 29]
          else
            [0, 1, 2, 3, 10, 15, 17, 19, 20, 21, 22, 24, 27, 30]
        else
          if i < 7 then
            [0, 1, 2, 3, 10, 15, 17, 19, 20, 22, 24, 25, 29, 31]
          else
            [0, 1, 2, 3, 10, 17, 19, 20, 21, 22, 24, 27, 29, 30]
    else
      if i < 12 then
        if i < 10 then
          if i < 9 then
            [0, 1, 2, 3, 10, 15, 20, 21, 22, 24, 25, 27, 29, 30]
          else
            [0, 1, 2, 3, 10, 15, 19, 20, 21, 24, 25, 29, 30, 31]
        else
          if i < 11 then
            [4, 5, 6, 7, 8, 9, 13, 14, 16, 18, 23, 26, 28, 30]
          else
            [0, 1, 2, 3, 15, 17, 21, 22, 24, 25, 27, 29, 30, 31]
      else
        if i < 14 then
          if i < 13 then
            [0, 1, 2, 3, 17, 19, 20, 21, 22, 24, 25, 26, 27, 30]
          else
            [0, 1, 2, 10, 15, 17, 19, 21, 22, 25, 27, 29, 30, 31]
        else
          if i < 15 then
            [0, 1, 2, 3, 10, 15, 17, 19, 21, 22, 25, 27, 28, 31]
          else
            [4, 5, 6, 8, 9, 11, 13, 14, 16, 18, 19, 26, 27, 28]
  else
    if i < 24 then
      if i < 20 then
        if i < 18 then
          if i < 17 then
            [0, 1, 2, 3, 10, 15, 17, 18, 19, 20, 21, 22, 24, 31]
          else
            [4, 5, 6, 7, 11, 12, 13, 14, 16, 18, 21, 23, 26, 31]
        else
          if i < 19 then
            [0, 1, 3, 10, 15, 16, 17, 19, 20, 22, 24, 25, 27, 31]
          else
            [4, 5, 6, 7, 9, 12, 13, 14, 15, 16, 18, 23, 29, 30]
      else
        if i < 22 then
          if i < 21 then
            [4, 5, 6, 7, 8, 9, 12, 16, 18, 23, 24, 26, 28, 29]
          else
            [4, 5, 7, 8, 9, 11, 12, 13, 14, 16, 17, 23, 25, 31]
        else
          if i < 23 then
            [4, 5, 6, 7, 8, 11, 12, 13, 14, 16, 18, 24, 27, 31]
          else
            [0, 2, 3, 10, 17, 19, 20, 21, 25, 26, 27, 28, 29, 30]
    else
      if i < 28 then
        if i < 26 then
          if i < 25 then
            [4, 5, 6, 7, 8, 9, 11, 12, 16, 18, 20, 22, 28, 31]
          else
            [4, 6, 8, 9, 11, 12, 13, 14, 18, 21, 23, 27, 30, 31]
        else
          if i < 27 then
            [0, 1, 2, 3, 10, 12, 15, 17, 20, 23, 28, 29, 30, 31]
          else
            [5, 7, 8, 11, 12, 13, 14, 15, 18, 22, 23, 25, 28, 29]
      else
        if i < 30 then
          if i < 29 then
            [1, 2, 3, 10, 14, 15, 20, 23, 24, 26, 27, 29, 30, 31]
          else
            [4, 6, 7, 8, 9, 11, 13, 19, 20, 23, 26, 27, 28, 30]
        else
          if i < 31 then
            [5, 7, 8, 9, 10, 11, 12, 13, 19, 23, 25, 26, 28, 29]
          else
            [6, 9, 11, 13, 14, 16, 17, 18, 21, 22, 24, 25, 26, 28]

private def ce32r14Td (i : ℕ) : ℕ :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        (if i < 2 then (if i < 1 then 3 else 4) else (if i < 3 then 5 else 6))
      else
        (if i < 6 then (if i < 5 then 7 else 8) else (if i < 7 then 9 else 10))
    else
      if i < 12 then
        (if i < 10 then (if i < 9 then 11 else 12) else (if i < 11 then 13 else 14))
      else
        (if i < 14 then (if i < 13 then 15 else 16) else (if i < 15 then 17 else 18))
  else
    if i < 24 then
      if i < 20 then
        (if i < 18 then (if i < 17 then 19 else 20) else (if i < 19 then 21 else 22))
      else
        (if i < 22 then (if i < 21 then 23 else 24) else (if i < 23 then 25 else 26))
    else
      if i < 28 then
        (if i < 26 then (if i < 25 then 27 else 28) else (if i < 27 then 29 else 30))
      else
        (if i < 30 then (if i < 29 then 31 else 32) else (if i < 31 then 33 else 36))

private def ce32r14Parent (i : ℕ) : ℕ :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        (if i < 2 then (if i < 1 then 0 else 4) else (if i < 3 then 4 else 4))
      else
        (if i < 6 then (if i < 5 then 0 else 0) else (if i < 7 then 0 else 0))
    else
      if i < 12 then
        (if i < 10 then (if i < 9 then 0 else 0) else (if i < 11 then 4 else 0))
      else
        (if i < 14 then (if i < 13 then 0 else 0) else (if i < 15 then 0 else 4))
  else
    if i < 24 then
      if i < 20 then
        (if i < 18 then (if i < 17 then 0 else 4) else (if i < 19 then 0 else 4))
      else
        (if i < 22 then (if i < 21 then 4 else 4) else (if i < 23 then 4 else 0))
    else
      if i < 28 then
        (if i < 26 then (if i < 25 then 4 else 4) else (if i < 27 then 0 else 5))
      else
        (if i < 30 then (if i < 29 then 14 else 4) else (if i < 31 then 5 else 6))

private def ce32r14Dist (i : ℕ) : ℕ :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        (if i < 2 then (if i < 1 then 0 else 2) else (if i < 3 then 2 else 2))
      else
        (if i < 6 then (if i < 5 then 1 else 1) else (if i < 7 then 1 else 1))
    else
      if i < 12 then
        (if i < 10 then (if i < 9 then 1 else 1) else (if i < 11 then 2 else 1))
      else
        (if i < 14 then (if i < 13 then 1 else 1) else (if i < 15 then 1 else 2))
  else
    if i < 24 then
      if i < 20 then
        (if i < 18 then (if i < 17 then 1 else 2) else (if i < 19 then 1 else 2))
      else
        (if i < 22 then (if i < 21 then 2 else 2) else (if i < 23 then 2 else 1))
    else
      if i < 28 then
        (if i < 26 then (if i < 25 then 2 else 2) else (if i < 27 then 1 else 2))
      else
        (if i < 30 then (if i < 29 then 2 else 2) else (if i < 31 then 2 else 2))

private theorem ce32r14_check :
    checkMaskGraph 32 14 ce32r14Mask ce32r14Nbrs ce32r14Td ce32r14Parent ce32r14Dist = true := rfl

private theorem ce32r14_td_sum : sumFinAux ce32r14Td 32 = 594 := rfl

/-- Connected 14-regular K₃-irregular graph on 32 vertices (|E| = 224, T = 198, T - |E| = -26). -/
def ce32r14Graph : SimpleGraph (Fin 32) where
  Adj u v := Nat.testBit (ce32r14Mask u.val) v.val = true
  symm := (maskSimpleGraph ce32r14Mask ce32r14Nbrs ce32r14Td ce32r14Parent ce32r14Dist ce32r14_check).symm
  loopless := (maskSimpleGraph ce32r14Mask ce32r14Nbrs ce32r14Td ce32r14Parent ce32r14Dist ce32r14_check).loopless

instance ce32r14Graph_decAdj : DecidableRel ce32r14Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (Nat.testBit (ce32r14Mask u.val) v.val = true))

private theorem ce32r14_props :
    ce32r14Graph.Connected ∧
    ce32r14Graph.IsRegularOfDegree 14 ∧
    (∀ v : Fin 32, triangleDegree ce32r14Graph v = ce32r14Td v.val) ∧
    IsK3Irregular ce32r14Graph ∧
    2 * ce32r14Graph.edgeFinset.card = 32 * 14 ∧
    3 * (ce32r14Graph.cliqueFinset 3).card = 594 :=
  maskSimpleGraph_props (by omega : 0 < 32) ce32r14Graph ce32r14Mask ce32r14Nbrs ce32r14Td
    ce32r14Parent ce32r14Dist (fun _ _ => Iff.rfl) ce32r14_check ce32r14_td_sum

theorem ce32r14_connected : ce32r14Graph.Connected := ce32r14_props.1
theorem ce32r14_regular : ce32r14Graph.IsRegularOfDegree 14 := ce32r14_props.2.1
theorem ce32r14_triangleDegree (v : Fin 32) : triangleDegree ce32r14Graph v = ce32r14Td v.val :=
  ce32r14_props.2.2.1 v
theorem ce32r14_k3Irregular : IsK3Irregular ce32r14Graph := ce32r14_props.2.2.2.1
theorem ce32r14_card_edges : ce32r14Graph.edgeFinset.card = 224 := by
  have := ce32r14_props.2.2.2.2.1; omega
theorem ce32r14_card_triangles : (ce32r14Graph.cliqueFinset 3).card = 198 := by
  have := ce32r14_props.2.2.2.2.2; omega

theorem ce32r14_triangles_strict_lt_edges :
    (ce32r14Graph.cliqueFinset 3).card < ce32r14Graph.edgeFinset.card := by
  rw [ce32r14_card_triangles, ce32r14_card_edges]; omega


/-! ### Explicit witness `ce34r14`: n = 34, r = 14, |E| = 238, T(G) = 202 (T - |E| = -36, T/|E| = 0.8487) -/

private def ce34r14Mask (i : ℕ) : ℕ :=
  if i < 17 then
    if i < 8 then
      if i < 4 then
        (if i < 2 then (if i < 1 then 8908768 else 1074261984) else (if i < 3 then 1082388448 else 1082585056))
      else
        (if i < 6 then (if i < 5 then 2156359648 else 662179871) else (if i < 7 then 4520939551 else 4801957919))
    else
      if i < 12 then
        (if i < 10 then (if i < 9 then 9048690719 else 5308420127) else (if i < 11 then 1266159647 else 9482801183))
      else
        if i < 14 then
          (if i < 13 then 2424680416 else 15856046111)
        else
          (if i < 15 then 13546553375 else (if i < 16 then 11716268047 else 15908474903))
  else
    if i < 25 then
      if i < 21 then
        (if i < 19 then (if i < 18 then 5348786207 else 4217376795) else (if i < 20 then 3506548704 else 12918713824))
      else
        (if i < 23 then (if i < 22 then 10276392672 else 3632711520) else (if i < 24 then 7707168797 else 14034955616))
    else
      if i < 29 then
        (if i < 27 then (if i < 26 then 8062944672 else 12098685664) else (if i < 28 then 15582267328 else 1146076032))
      else
        if i < 31 then
          (if i < 30 then 13055289888 else 2548827150)
        else
          (if i < 32 then 9912037392 else (if i < 33 then 9321013952 else 7200696576))

private def ce34r14Nbrs (i : ℕ) : List ℕ :=
  if i < 17 then
    if i < 8 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            [5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 23]
          else
            [5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 30]
        else
          if i < 3 then
            [5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 23, 30]
          else
            [5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 23, 30]
      else
        if i < 6 then
          if i < 5 then
            [5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 23, 31]
          else
            [0, 1, 2, 3, 4, 12, 19, 20, 21, 22, 24, 25, 26, 29]
        else
          if i < 7 then
            [0, 1, 2, 3, 4, 12, 19, 20, 21, 22, 24, 26, 27, 32]
          else
            [0, 1, 2, 3, 4, 12, 19, 20, 21, 25, 26, 27, 28, 32]
    else
      if i < 12 then
        if i < 10 then
          if i < 9 then
            [0, 1, 2, 3, 4, 12, 19, 20, 22, 24, 25, 27, 28, 33]
          else
            [0, 1, 2, 3, 4, 12, 19, 21, 22, 26, 27, 28, 29, 32]
        else
          if i < 11 then
            [0, 1, 2, 3, 4, 12, 19, 20, 21, 22, 24, 25, 27, 30]
          else
            [0, 1, 2, 3, 4, 12, 19, 20, 21, 24, 26, 28, 29, 33]
      else
        if i < 14 then
          if i < 13 then
            [5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 18, 23, 28, 31]
          else
            [0, 1, 2, 3, 4, 12, 19, 20, 24, 28, 29, 31, 32, 33]
        else
          if i < 15 then
            [0, 1, 2, 3, 4, 20, 21, 22, 24, 25, 26, 29, 32, 33]
          else
            if i < 16 then
              [0, 1, 2, 3, 12, 19, 20, 22, 25, 27, 28, 29, 31, 33]
            else
              [0, 1, 2, 4, 12, 19, 20, 21, 26, 28, 29, 31, 32, 33]
  else
    if i < 25 then
      if i < 21 then
        if i < 19 then
          if i < 18 then
            [0, 1, 2, 3, 4, 20, 22, 23, 25, 26, 27, 28, 29, 32]
          else
            [0, 1, 3, 4, 12, 21, 22, 24, 25, 27, 28, 29, 30, 31]
        else
          if i < 20 then
            [5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 24, 28, 30, 31]
          else
            [5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 25, 32, 33]
      else
        if i < 23 then
          if i < 22 then
            [5, 6, 7, 9, 10, 11, 14, 16, 18, 23, 26, 29, 30, 33]
          else
            [5, 6, 8, 9, 10, 14, 15, 17, 18, 23, 27, 28, 30, 31]
        else
          if i < 24 then
            [0, 2, 3, 4, 12, 17, 21, 22, 24, 25, 27, 30, 31, 32]
          else
            [5, 6, 8, 10, 11, 13, 14, 18, 19, 23, 26, 30, 32, 33]
    else
      if i < 29 then
        if i < 27 then
          if i < 26 then
            [5, 7, 8, 10, 14, 15, 17, 18, 20, 23, 29, 30, 31, 32]
          else
            [5, 6, 7, 9, 11, 14, 16, 17, 21, 24, 28, 30, 31, 33]
        else
          if i < 28 then
            [6, 7, 8, 9, 10, 15, 17, 18, 22, 23, 29, 31, 32, 33]
          else
            [7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 22, 26, 30]
      else
        if i < 31 then
          if i < 30 then
            [5, 9, 11, 13, 14, 15, 16, 17, 18, 21, 25, 27, 32, 33]
          else
            [1, 2, 3, 10, 18, 19, 21, 22, 23, 24, 25, 26, 28, 31]
        else
          if i < 32 then
            [4, 12, 13, 15, 16, 18, 19, 22, 23, 25, 26, 27, 30, 33]
          else
            if i < 33 then
              [6, 7, 9, 13, 14, 16, 17, 20, 23, 24, 25, 27, 29, 33]
            else
              [8, 11, 13, 14, 15, 16, 20, 21, 24, 26, 27, 29, 31, 32]

private def ce34r14Td (i : ℕ) : ℕ :=
  if i < 17 then
    if i < 8 then
      if i < 4 then
        (if i < 2 then (if i < 1 then 1 else 2) else (if i < 3 then 3 else 4))
      else
        (if i < 6 then (if i < 5 then 5 else 6) else (if i < 7 then 7 else 8))
    else
      if i < 12 then
        (if i < 10 then (if i < 9 then 9 else 10) else (if i < 11 then 11 else 12))
      else
        if i < 14 then
          (if i < 13 then 13 else 14)
        else
          (if i < 15 then 15 else (if i < 16 then 16 else 17))
  else
    if i < 25 then
      if i < 21 then
        (if i < 19 then (if i < 18 then 18 else 19) else (if i < 20 then 20 else 21))
      else
        (if i < 23 then (if i < 22 then 22 else 23) else (if i < 24 then 24 else 25))
    else
      if i < 29 then
        (if i < 27 then (if i < 26 then 26 else 27) else (if i < 28 then 28 else 29))
      else
        if i < 31 then
          (if i < 30 then 30 else 33)
        else
          (if i < 32 then 34 else (if i < 33 then 35 else 39))

private def ce34r14Parent (i : ℕ) : ℕ :=
  if i < 17 then
    if i < 8 then
      if i < 4 then
        (if i < 2 then (if i < 1 then 0 else 5) else (if i < 3 then 5 else 5))
      else
        (if i < 6 then (if i < 5 then 5 else 0) else (if i < 7 then 0 else 0))
    else
      if i < 12 then
        (if i < 10 then (if i < 9 then 0 else 0) else (if i < 11 then 0 else 0))
      else
        if i < 14 then
          (if i < 13 then 5 else 0)
        else
          (if i < 15 then 0 else (if i < 16 then 0 else 0))
  else
    if i < 25 then
      if i < 21 then
        (if i < 19 then (if i < 18 then 0 else 0) else (if i < 20 then 5 else 5))
      else
        (if i < 23 then (if i < 22 then 5 else 5) else (if i < 24 then 0 else 5))
    else
      if i < 29 then
        (if i < 27 then (if i < 26 then 5 else 5) else (if i < 28 then 6 else 7))
      else
        if i < 31 then
          (if i < 30 then 5 else 10)
        else
          (if i < 32 then 13 else (if i < 33 then 6 else 8))

private def ce34r14Dist (i : ℕ) : ℕ :=
  if i < 17 then
    if i < 8 then
      if i < 4 then
        (if i < 2 then (if i < 1 then 0 else 2) else (if i < 3 then 2 else 2))
      else
        (if i < 6 then (if i < 5 then 2 else 1) else (if i < 7 then 1 else 1))
    else
      if i < 12 then
        (if i < 10 then (if i < 9 then 1 else 1) else (if i < 11 then 1 else 1))
      else
        if i < 14 then
          (if i < 13 then 2 else 1)
        else
          (if i < 15 then 1 else (if i < 16 then 1 else 1))
  else
    if i < 25 then
      if i < 21 then
        (if i < 19 then (if i < 18 then 1 else 1) else (if i < 20 then 2 else 2))
      else
        (if i < 23 then (if i < 22 then 2 else 2) else (if i < 24 then 1 else 2))
    else
      if i < 29 then
        (if i < 27 then (if i < 26 then 2 else 2) else (if i < 28 then 2 else 2))
      else
        if i < 31 then
          (if i < 30 then 2 else 2)
        else
          (if i < 32 then 2 else (if i < 33 then 2 else 2))

private theorem ce34r14_check :
    checkMaskGraph 34 14 ce34r14Mask ce34r14Nbrs ce34r14Td ce34r14Parent ce34r14Dist = true := rfl

private theorem ce34r14_td_sum : sumFinAux ce34r14Td 34 = 606 := rfl

/-- Connected 14-regular K₃-irregular graph on 34 vertices (|E| = 238, T = 202, T - |E| = -36). -/
def ce34r14Graph : SimpleGraph (Fin 34) where
  Adj u v := Nat.testBit (ce34r14Mask u.val) v.val = true
  symm := (maskSimpleGraph ce34r14Mask ce34r14Nbrs ce34r14Td ce34r14Parent ce34r14Dist ce34r14_check).symm
  loopless := (maskSimpleGraph ce34r14Mask ce34r14Nbrs ce34r14Td ce34r14Parent ce34r14Dist ce34r14_check).loopless

instance ce34r14Graph_decAdj : DecidableRel ce34r14Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (Nat.testBit (ce34r14Mask u.val) v.val = true))

private theorem ce34r14_props :
    ce34r14Graph.Connected ∧
    ce34r14Graph.IsRegularOfDegree 14 ∧
    (∀ v : Fin 34, triangleDegree ce34r14Graph v = ce34r14Td v.val) ∧
    IsK3Irregular ce34r14Graph ∧
    2 * ce34r14Graph.edgeFinset.card = 34 * 14 ∧
    3 * (ce34r14Graph.cliqueFinset 3).card = 606 :=
  maskSimpleGraph_props (by omega : 0 < 34) ce34r14Graph ce34r14Mask ce34r14Nbrs ce34r14Td
    ce34r14Parent ce34r14Dist (fun _ _ => Iff.rfl) ce34r14_check ce34r14_td_sum

theorem ce34r14_connected : ce34r14Graph.Connected := ce34r14_props.1
theorem ce34r14_regular : ce34r14Graph.IsRegularOfDegree 14 := ce34r14_props.2.1
theorem ce34r14_triangleDegree (v : Fin 34) : triangleDegree ce34r14Graph v = ce34r14Td v.val :=
  ce34r14_props.2.2.1 v
theorem ce34r14_k3Irregular : IsK3Irregular ce34r14Graph := ce34r14_props.2.2.2.1
theorem ce34r14_card_edges : ce34r14Graph.edgeFinset.card = 238 := by
  have := ce34r14_props.2.2.2.2.1; omega
theorem ce34r14_card_triangles : (ce34r14Graph.cliqueFinset 3).card = 202 := by
  have := ce34r14_props.2.2.2.2.2; omega

theorem ce34r14_triangles_strict_lt_edges :
    (ce34r14Graph.cliqueFinset 3).card < ce34r14Graph.edgeFinset.card := by
  rw [ce34r14_card_triangles, ce34r14_card_edges]; omega


/-! ### Explicit witness `ce36r15`: n = 36, r = 15, |E| = 270, T(G) = 224 (T - |E| = -46, T/|E| = 0.8296) -/

private def ce36r15Mask (i : ℕ) : ℕ :=
  if i < 18 then
    if i < 9 then
      if i < 4 then
        (if i < 2 then (if i < 1 then 14286736 else 2157576080) else (if i < 3 then 2160721808 else 2161704848))
      else
        if i < 6 then
          (if i < 5 then 1059455087 else 34374008720)
        else
          (if i < 7 then 19332202384 else (if i < 8 then 6159597679 else 13776584815))
    else
      if i < 13 then
        if i < 11 then
          (if i < 10 then 14212661359 else 22934847599)
        else
          (if i < 12 then 48471867503 else 23068803183)
      else
        if i < 15 then
          (if i < 14 then 47683338351 else 49075585103)
        else
          (if i < 16 then 66037612655 else (if i < 17 then 52596965479 else 6985219344))
  else
    if i < 27 then
      if i < 22 then
        if i < 20 then
          (if i < 19 then 62286573456 else 29832118383)
        else
          (if i < 21 then 18243518507 else 52887612304)
      else
        if i < 24 then
          (if i < 23 then 11663442029 else 64122781743)
        else
          (if i < 25 then 60201983888 else (if i < 26 then 7127774864 else 52643846032))
    else
      if i < 31 then
        if i < 29 then
          (if i < 28 then 58025147024 else 50473809168)
        else
          (if i < 30 then 52661305744 else 11620900480)
      else
        if i < 33 then
          (if i < 32 then 44473122894 else 26206207872)
        else
          (if i < 34 then 7814834944 else (if i < 35 then 5062366272 else 3181766688))

private def ce36r15Nbrs (i : ℕ) : List ℕ :=
  if i < 18 then
    if i < 9 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            [4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 22, 23]
          else
            [4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 23, 31]
        else
          if i < 3 then
            [4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 22, 23, 31]
          else
            [4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 22, 23, 31]
      else
        if i < 6 then
          if i < 5 then
            [0, 1, 2, 3, 5, 6, 17, 18, 21, 24, 25, 26, 27, 28, 29]
          else
            [4, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 20, 22, 23, 35]
        else
          if i < 7 then
            [4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 22, 31, 34]
          else
            if i < 8 then
              [0, 1, 2, 3, 5, 6, 18, 21, 24, 25, 26, 27, 29, 30, 32]
            else
              [0, 1, 2, 3, 5, 6, 17, 18, 21, 24, 26, 28, 29, 32, 33]
    else
      if i < 13 then
        if i < 11 then
          if i < 10 then
            [0, 1, 2, 3, 5, 6, 18, 21, 24, 25, 26, 27, 30, 32, 33]
          else
            [0, 1, 2, 3, 5, 6, 17, 18, 24, 25, 26, 28, 30, 32, 34]
        else
          if i < 12 then
            [0, 1, 2, 3, 5, 6, 17, 18, 21, 24, 27, 30, 32, 33, 35]
          else
            [0, 1, 2, 3, 5, 6, 17, 24, 25, 26, 27, 28, 30, 32, 34]
      else
        if i < 15 then
          if i < 14 then
            [0, 1, 2, 3, 5, 6, 17, 18, 21, 25, 27, 28, 32, 33, 35]
          else
            [0, 1, 2, 3, 6, 17, 21, 24, 26, 27, 29, 30, 32, 33, 35]
        else
          if i < 16 then
            [0, 1, 2, 3, 5, 6, 17, 18, 21, 29, 30, 32, 33, 34, 35]
          else
            if i < 17 then
              [0, 1, 2, 5, 6, 17, 18, 24, 25, 26, 27, 28, 29, 34, 35]
            else
              [4, 8, 10, 11, 12, 13, 14, 15, 16, 19, 20, 22, 29, 31, 32]
  else
    if i < 27 then
      if i < 22 then
        if i < 20 then
          if i < 19 then
            [4, 7, 8, 9, 10, 11, 13, 15, 16, 20, 23, 31, 33, 34, 35]
          else
            [0, 1, 2, 3, 5, 6, 17, 21, 25, 28, 29, 30, 31, 33, 34]
        else
          if i < 21 then
            [0, 1, 3, 5, 17, 18, 21, 22, 24, 25, 26, 27, 28, 29, 34]
          else
            [4, 7, 8, 9, 11, 13, 14, 15, 19, 20, 22, 28, 30, 34, 35]
      else
        if i < 24 then
          if i < 23 then
            [0, 2, 3, 5, 6, 17, 20, 21, 24, 25, 26, 28, 29, 31, 33]
          else
            [0, 1, 2, 3, 5, 18, 25, 26, 27, 29, 30, 31, 33, 34, 35]
        else
          if i < 25 then
            [4, 7, 8, 9, 10, 11, 12, 14, 16, 20, 22, 26, 33, 34, 35]
          else
            if i < 26 then
              [4, 7, 9, 10, 12, 13, 16, 19, 20, 22, 23, 27, 29, 31, 32]
            else
              [4, 7, 8, 9, 10, 12, 14, 16, 20, 22, 23, 24, 30, 34, 35]
    else
      if i < 31 then
        if i < 29 then
          if i < 28 then
            [4, 7, 9, 11, 12, 13, 14, 16, 20, 23, 25, 31, 32, 34, 35]
          else
            [4, 8, 10, 12, 13, 16, 19, 20, 21, 22, 30, 31, 32, 33, 35]
        else
          if i < 30 then
            [4, 7, 8, 14, 15, 16, 17, 19, 20, 22, 23, 25, 30, 34, 35]
          else
            [7, 9, 10, 11, 12, 14, 15, 19, 21, 23, 26, 28, 29, 31, 33]
      else
        if i < 33 then
          if i < 32 then
            [1, 2, 3, 6, 17, 18, 19, 22, 23, 25, 27, 28, 30, 33, 35]
          else
            [7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 25, 27, 28, 33, 34]
        else
          if i < 34 then
            [8, 9, 11, 13, 14, 15, 18, 19, 22, 23, 24, 28, 30, 31, 32]
          else
            if i < 35 then
              [6, 10, 12, 15, 16, 18, 19, 20, 21, 23, 24, 26, 27, 29, 32]
            else
              [5, 11, 13, 14, 15, 16, 18, 21, 23, 24, 26, 27, 28, 29, 31]

private def ce36r15Td (i : ℕ) : ℕ :=
  if i < 18 then
    if i < 9 then
      if i < 4 then
        (if i < 2 then (if i < 1 then 1 else 2) else (if i < 3 then 3 else 4))
      else
        if i < 6 then
          (if i < 5 then 5 else 6)
        else
          (if i < 7 then 7 else (if i < 8 then 8 else 9))
    else
      if i < 13 then
        (if i < 11 then (if i < 10 then 10 else 11) else (if i < 12 then 12 else 13))
      else
        if i < 15 then
          (if i < 14 then 14 else 15)
        else
          (if i < 16 then 16 else (if i < 17 then 17 else 18))
  else
    if i < 27 then
      if i < 22 then
        (if i < 20 then (if i < 19 then 19 else 20) else (if i < 21 then 21 else 22))
      else
        if i < 24 then
          (if i < 23 then 23 else 24)
        else
          (if i < 25 then 25 else (if i < 26 then 26 else 27))
    else
      if i < 31 then
        (if i < 29 then (if i < 28 then 28 else 29) else (if i < 30 then 30 else 32))
      else
        if i < 33 then
          (if i < 32 then 33 else 34)
        else
          (if i < 34 then 35 else (if i < 35 then 36 else 37))

private def ce36r15Parent (i : ℕ) : ℕ :=
  if i < 18 then
    if i < 9 then
      if i < 4 then
        (if i < 2 then (if i < 1 then 0 else 4) else (if i < 3 then 4 else 4))
      else
        if i < 6 then
          (if i < 5 then 0 else 4)
        else
          (if i < 7 then 4 else (if i < 8 then 0 else 0))
    else
      if i < 13 then
        (if i < 11 then (if i < 10 then 0 else 0) else (if i < 12 then 0 else 0))
      else
        if i < 15 then
          (if i < 14 then 0 else 0)
        else
          (if i < 16 then 0 else (if i < 17 then 0 else 4))
  else
    if i < 27 then
      if i < 22 then
        (if i < 20 then (if i < 19 then 4 else 0) else (if i < 21 then 0 else 4))
      else
        if i < 24 then
          (if i < 23 then 0 else 0)
        else
          (if i < 25 then 4 else (if i < 26 then 4 else 4))
    else
      if i < 31 then
        (if i < 29 then (if i < 28 then 4 else 4) else (if i < 30 then 4 else 7))
      else
        if i < 33 then
          (if i < 32 then 19 else 7)
        else
          (if i < 34 then 8 else (if i < 35 then 10 else 11))

private def ce36r15Dist (i : ℕ) : ℕ :=
  if i < 18 then
    if i < 9 then
      if i < 4 then
        (if i < 2 then (if i < 1 then 0 else 2) else (if i < 3 then 2 else 2))
      else
        if i < 6 then
          (if i < 5 then 1 else 2)
        else
          (if i < 7 then 2 else (if i < 8 then 1 else 1))
    else
      if i < 13 then
        (if i < 11 then (if i < 10 then 1 else 1) else (if i < 12 then 1 else 1))
      else
        if i < 15 then
          (if i < 14 then 1 else 1)
        else
          (if i < 16 then 1 else (if i < 17 then 1 else 2))
  else
    if i < 27 then
      if i < 22 then
        (if i < 20 then (if i < 19 then 2 else 1) else (if i < 21 then 1 else 2))
      else
        if i < 24 then
          (if i < 23 then 1 else 1)
        else
          (if i < 25 then 2 else (if i < 26 then 2 else 2))
    else
      if i < 31 then
        (if i < 29 then (if i < 28 then 2 else 2) else (if i < 30 then 2 else 2))
      else
        if i < 33 then
          (if i < 32 then 2 else 2)
        else
          (if i < 34 then 2 else (if i < 35 then 2 else 2))

private theorem ce36r15_check :
    checkMaskGraph 36 15 ce36r15Mask ce36r15Nbrs ce36r15Td ce36r15Parent ce36r15Dist = true := rfl

private theorem ce36r15_td_sum : sumFinAux ce36r15Td 36 = 672 := rfl

/-- Connected 15-regular K₃-irregular graph on 36 vertices (|E| = 270, T = 224, T - |E| = -46). -/
def ce36r15Graph : SimpleGraph (Fin 36) where
  Adj u v := Nat.testBit (ce36r15Mask u.val) v.val = true
  symm := (maskSimpleGraph ce36r15Mask ce36r15Nbrs ce36r15Td ce36r15Parent ce36r15Dist ce36r15_check).symm
  loopless := (maskSimpleGraph ce36r15Mask ce36r15Nbrs ce36r15Td ce36r15Parent ce36r15Dist ce36r15_check).loopless

instance ce36r15Graph_decAdj : DecidableRel ce36r15Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (Nat.testBit (ce36r15Mask u.val) v.val = true))

private theorem ce36r15_props :
    ce36r15Graph.Connected ∧
    ce36r15Graph.IsRegularOfDegree 15 ∧
    (∀ v : Fin 36, triangleDegree ce36r15Graph v = ce36r15Td v.val) ∧
    IsK3Irregular ce36r15Graph ∧
    2 * ce36r15Graph.edgeFinset.card = 36 * 15 ∧
    3 * (ce36r15Graph.cliqueFinset 3).card = 672 :=
  maskSimpleGraph_props (by omega : 0 < 36) ce36r15Graph ce36r15Mask ce36r15Nbrs ce36r15Td
    ce36r15Parent ce36r15Dist (fun _ _ => Iff.rfl) ce36r15_check ce36r15_td_sum

theorem ce36r15_connected : ce36r15Graph.Connected := ce36r15_props.1
theorem ce36r15_regular : ce36r15Graph.IsRegularOfDegree 15 := ce36r15_props.2.1
theorem ce36r15_triangleDegree (v : Fin 36) : triangleDegree ce36r15Graph v = ce36r15Td v.val :=
  ce36r15_props.2.2.1 v
theorem ce36r15_k3Irregular : IsK3Irregular ce36r15Graph := ce36r15_props.2.2.2.1
theorem ce36r15_card_edges : ce36r15Graph.edgeFinset.card = 270 := by
  have := ce36r15_props.2.2.2.2.1; omega
theorem ce36r15_card_triangles : (ce36r15Graph.cliqueFinset 3).card = 224 := by
  have := ce36r15_props.2.2.2.2.2; omega

theorem ce36r15_triangles_strict_lt_edges :
    (ce36r15Graph.cliqueFinset 3).card < ce36r15Graph.edgeFinset.card := by
  rw [ce36r15_card_triangles, ce36r15_card_edges]; omega


/-! ### Explicit witness `ce38r16`: n = 38, r = 16, |E| = 304, T(G) = 252 (T - |E| = -52, T/|E| = 0.8289) -/

private def ce38r16Mask (i : ℕ) : ℕ :=
  if i < 19 then
    if i < 9 then
      if i < 4 then
        (if i < 2 then (if i < 1 then 148627280 else 4309376848) else (if i < 3 then 4435205968 else 4442546000))
      else
        if i < 6 then
          (if i < 5 then 19178725551 else 34508365136)
        else
          (if i < 7 then 28825624751 else (if i < 8 then 38794940240 else 81170538671))
    else
      if i < 14 then
        if i < 11 then
          (if i < 10 then 29849034895 else 207083544751)
        else
          (if i < 12 then 216143241391 else (if i < 13 then 90045677615 else 107522215760))
      else
        if i < 16 then
          (if i < 15 then 156449906863 else 234461601967)
        else
          (if i < 17 then 244628848815 else (if i < 18 then 267110326447 else 244814929744))
  else
    if i < 28 then
      if i < 23 then
        if i < 21 then
          (if i < 20 then 243322323119 else 269545119911)
        else
          (if i < 22 then 176644710224 else 119472660655)
      else
        if i < 25 then
          (if i < 24 then 171616247851 else 45144071696)
        else
          (if i < 26 then 176313376592 else (if i < 27 then 116140922192 else 34191990957))
    else
      if i < 33 then
        if i < 30 then
          (if i < 29 then 91415092816 else 174091622224)
        else
          (if i < 31 then 116380490512 else (if i < 32 then 159615914816 else 12329427086))
      else
        if i < 35 then
          (if i < 34 then 160219433792 else 251667862096)
        else
          (if i < 36 then 18916253856 else (if i < 37 then 18595429632 else 28500282368))

private def ce38r16Nbrs (i : ℕ) : List ℕ :=
  if i < 19 then
    if i < 9 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            [4, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 22, 23, 27]
          else
            [4, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 22, 23, 32]
        else
          if i < 3 then
            [4, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 22, 27, 32]
          else
            [4, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 22, 23, 27, 32]
      else
        if i < 6 then
          if i < 5 then
            [0, 1, 2, 3, 5, 7, 13, 18, 21, 24, 25, 26, 28, 29, 30, 34]
          else
            [4, 6, 8, 10, 11, 12, 14, 15, 16, 17, 19, 20, 22, 23, 27, 35]
        else
          if i < 7 then
            [0, 1, 2, 3, 5, 7, 13, 18, 21, 25, 26, 28, 29, 31, 33, 34]
          else
            if i < 8 then
              [4, 6, 8, 9, 10, 11, 14, 15, 16, 17, 19, 20, 22, 27, 32, 35]
            else
              [0, 1, 2, 3, 5, 7, 13, 18, 21, 25, 26, 29, 30, 31, 33, 36]
    else
      if i < 14 then
        if i < 11 then
          if i < 10 then
            [0, 1, 2, 3, 7, 13, 18, 21, 24, 25, 28, 29, 30, 31, 33, 34]
          else
            [0, 1, 2, 3, 5, 7, 13, 18, 21, 24, 25, 26, 28, 29, 36, 37]
        else
          if i < 12 then
            [0, 1, 2, 3, 5, 7, 13, 18, 21, 24, 25, 28, 30, 33, 36, 37]
          else
            if i < 13 then
              [0, 1, 2, 3, 5, 18, 21, 24, 25, 26, 28, 29, 30, 31, 34, 36]
            else
              [4, 6, 8, 9, 10, 11, 14, 15, 17, 20, 22, 23, 27, 32, 35, 36]
      else
        if i < 16 then
          if i < 15 then
            [0, 1, 2, 3, 5, 7, 13, 18, 21, 24, 26, 27, 29, 30, 34, 37]
          else
            [0, 1, 2, 3, 5, 7, 13, 24, 25, 26, 28, 31, 33, 34, 36, 37]
        else
          if i < 17 then
            [0, 1, 2, 3, 5, 7, 18, 24, 26, 28, 29, 30, 31, 35, 36, 37]
          else
            if i < 18 then
              [0, 1, 2, 3, 5, 7, 13, 18, 24, 28, 29, 33, 34, 35, 36, 37]
            else
              [4, 6, 8, 9, 10, 11, 12, 14, 16, 17, 19, 20, 32, 35, 36, 37]
  else
    if i < 28 then
      if i < 23 then
        if i < 21 then
          if i < 20 then
            [0, 1, 2, 3, 5, 7, 18, 21, 24, 25, 26, 29, 31, 35, 36, 37]
          else
            [0, 1, 2, 5, 7, 13, 18, 21, 25, 30, 31, 33, 34, 35, 36, 37]
        else
          if i < 22 then
            [4, 6, 8, 9, 10, 11, 12, 14, 19, 20, 22, 23, 29, 32, 35, 37]
          else
            [0, 1, 2, 3, 5, 7, 13, 21, 24, 28, 30, 31, 32, 33, 35, 36]
      else
        if i < 25 then
          if i < 24 then
            [0, 1, 3, 5, 13, 21, 24, 26, 28, 29, 30, 31, 32, 33, 34, 37]
          else
            [4, 9, 10, 11, 12, 14, 15, 16, 17, 19, 22, 23, 25, 31, 33, 35]
        else
          if i < 26 then
            [4, 6, 8, 9, 10, 11, 12, 15, 19, 20, 24, 26, 27, 32, 35, 37]
          else
            if i < 27 then
              [4, 6, 8, 10, 12, 14, 15, 16, 19, 23, 25, 27, 32, 33, 35, 36]
            else
              [0, 2, 3, 5, 7, 13, 14, 25, 26, 28, 29, 30, 31, 32, 33, 34]
    else
      if i < 33 then
        if i < 30 then
          if i < 29 then
            [4, 6, 9, 10, 11, 12, 15, 16, 17, 22, 23, 27, 30, 32, 34, 36]
          else
            [4, 6, 8, 9, 10, 12, 14, 16, 17, 19, 21, 23, 27, 31, 35, 37]
        else
          if i < 31 then
            [4, 8, 9, 11, 12, 14, 16, 20, 22, 23, 27, 28, 32, 33, 35, 36]
          else
            if i < 32 then
              [6, 8, 9, 12, 15, 16, 19, 20, 22, 23, 24, 27, 29, 32, 34, 37]
            else
              [1, 2, 3, 7, 13, 18, 21, 22, 23, 25, 26, 27, 28, 30, 31, 33]
      else
        if i < 35 then
          if i < 34 then
            [6, 8, 9, 11, 15, 17, 20, 22, 23, 24, 26, 27, 30, 32, 34, 37]
          else
            [4, 6, 9, 12, 14, 15, 17, 20, 23, 27, 28, 31, 33, 35, 36, 37]
        else
          if i < 36 then
            [5, 7, 13, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 29, 30, 34]
          else
            if i < 37 then
              [8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 26, 28, 30, 34]
            else
              [10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 29, 31, 33, 34]

private def ce38r16Td (i : ℕ) : ℕ :=
  if i < 19 then
    if i < 9 then
      if i < 4 then
        (if i < 2 then (if i < 1 then 1 else 2) else (if i < 3 then 3 else 4))
      else
        if i < 6 then
          (if i < 5 then 5 else 6)
        else
          (if i < 7 then 7 else (if i < 8 then 8 else 9))
    else
      if i < 14 then
        if i < 11 then
          (if i < 10 then 10 else 11)
        else
          (if i < 12 then 12 else (if i < 13 then 13 else 14))
      else
        if i < 16 then
          (if i < 15 then 15 else 16)
        else
          (if i < 17 then 17 else (if i < 18 then 18 else 19))
  else
    if i < 28 then
      if i < 23 then
        (if i < 21 then (if i < 20 then 20 else 21) else (if i < 22 then 22 else 23))
      else
        if i < 25 then
          (if i < 24 then 24 else 25)
        else
          (if i < 26 then 26 else (if i < 27 then 27 else 28))
    else
      if i < 33 then
        if i < 30 then
          (if i < 29 then 29 else 30)
        else
          (if i < 31 then 31 else (if i < 32 then 32 else 33))
      else
        if i < 35 then
          (if i < 34 then 36 else 37)
        else
          (if i < 36 then 39 else (if i < 37 then 40 else 43))

private def ce38r16Parent (i : ℕ) : ℕ :=
  if i < 19 then
    if i < 9 then
      if i < 4 then
        (if i < 2 then (if i < 1 then 0 else 4) else (if i < 3 then 4 else 4))
      else
        if i < 6 then
          (if i < 5 then 0 else 4)
        else
          (if i < 7 then 0 else (if i < 8 then 4 else 0))
    else
      if i < 14 then
        if i < 11 then
          (if i < 10 then 0 else 0)
        else
          (if i < 12 then 0 else (if i < 13 then 0 else 4))
      else
        if i < 16 then
          (if i < 15 then 0 else 0)
        else
          (if i < 17 then 0 else (if i < 18 then 0 else 4))
  else
    if i < 28 then
      if i < 23 then
        (if i < 21 then (if i < 20 then 0 else 0) else (if i < 22 then 4 else 0))
      else
        if i < 25 then
          (if i < 24 then 0 else 4)
        else
          (if i < 26 then 4 else (if i < 27 then 4 else 0))
    else
      if i < 33 then
        if i < 30 then
          (if i < 29 then 4 else 4)
        else
          (if i < 31 then 4 else (if i < 32 then 6 else 22))
      else
        if i < 35 then
          (if i < 34 then 6 else 4)
        else
          (if i < 36 then 16 else (if i < 37 then 8 else 10))

private def ce38r16Dist (i : ℕ) : ℕ :=
  if i < 19 then
    if i < 9 then
      if i < 4 then
        (if i < 2 then (if i < 1 then 0 else 2) else (if i < 3 then 2 else 2))
      else
        if i < 6 then
          (if i < 5 then 1 else 2)
        else
          (if i < 7 then 1 else (if i < 8 then 2 else 1))
    else
      if i < 14 then
        if i < 11 then
          (if i < 10 then 1 else 1)
        else
          (if i < 12 then 1 else (if i < 13 then 1 else 2))
      else
        if i < 16 then
          (if i < 15 then 1 else 1)
        else
          (if i < 17 then 1 else (if i < 18 then 1 else 2))
  else
    if i < 28 then
      if i < 23 then
        (if i < 21 then (if i < 20 then 1 else 1) else (if i < 22 then 2 else 1))
      else
        if i < 25 then
          (if i < 24 then 1 else 2)
        else
          (if i < 26 then 2 else (if i < 27 then 2 else 1))
    else
      if i < 33 then
        if i < 30 then
          (if i < 29 then 2 else 2)
        else
          (if i < 31 then 2 else (if i < 32 then 2 else 2))
      else
        if i < 35 then
          (if i < 34 then 2 else 2)
        else
          (if i < 36 then 2 else (if i < 37 then 2 else 2))

private theorem ce38r16_check :
    checkMaskGraph 38 16 ce38r16Mask ce38r16Nbrs ce38r16Td ce38r16Parent ce38r16Dist = true := rfl

private theorem ce38r16_td_sum : sumFinAux ce38r16Td 38 = 756 := rfl

/-- Connected 16-regular K₃-irregular graph on 38 vertices (|E| = 304, T = 252, T - |E| = -52). -/
def ce38r16Graph : SimpleGraph (Fin 38) where
  Adj u v := Nat.testBit (ce38r16Mask u.val) v.val = true
  symm := (maskSimpleGraph ce38r16Mask ce38r16Nbrs ce38r16Td ce38r16Parent ce38r16Dist ce38r16_check).symm
  loopless := (maskSimpleGraph ce38r16Mask ce38r16Nbrs ce38r16Td ce38r16Parent ce38r16Dist ce38r16_check).loopless

instance ce38r16Graph_decAdj : DecidableRel ce38r16Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (Nat.testBit (ce38r16Mask u.val) v.val = true))

private theorem ce38r16_props :
    ce38r16Graph.Connected ∧
    ce38r16Graph.IsRegularOfDegree 16 ∧
    (∀ v : Fin 38, triangleDegree ce38r16Graph v = ce38r16Td v.val) ∧
    IsK3Irregular ce38r16Graph ∧
    2 * ce38r16Graph.edgeFinset.card = 38 * 16 ∧
    3 * (ce38r16Graph.cliqueFinset 3).card = 756 :=
  maskSimpleGraph_props (by omega : 0 < 38) ce38r16Graph ce38r16Mask ce38r16Nbrs ce38r16Td
    ce38r16Parent ce38r16Dist (fun _ _ => Iff.rfl) ce38r16_check ce38r16_td_sum

theorem ce38r16_connected : ce38r16Graph.Connected := ce38r16_props.1
theorem ce38r16_regular : ce38r16Graph.IsRegularOfDegree 16 := ce38r16_props.2.1
theorem ce38r16_triangleDegree (v : Fin 38) : triangleDegree ce38r16Graph v = ce38r16Td v.val :=
  ce38r16_props.2.2.1 v
theorem ce38r16_k3Irregular : IsK3Irregular ce38r16Graph := ce38r16_props.2.2.2.1
theorem ce38r16_card_edges : ce38r16Graph.edgeFinset.card = 304 := by
  have := ce38r16_props.2.2.2.2.1; omega
theorem ce38r16_card_triangles : (ce38r16Graph.cliqueFinset 3).card = 252 := by
  have := ce38r16_props.2.2.2.2.2; omega

theorem ce38r16_triangles_strict_lt_edges :
    (ce38r16Graph.cliqueFinset 3).card < ce38r16Graph.edgeFinset.card := by
  rw [ce38r16_card_triangles, ce38r16_card_edges]; omega


/-! ### Explicit witness `ce40r17`: n = 40, r = 17, |E| = 340, T(G) = 287 (T - |E| = -53, T/|E| = 0.8441) -/

private def ce40r17Mask (i : ℕ) : ℕ :=
  if i < 20 then
    if i < 10 then
      if i < 5 then
        if i < 2 then
          (if i < 1 then 9200594912 else 34970398688)
        else
          (if i < 3 then 43493224416 else (if i < 4 then 43560325088 else 146635354080))
      else
        if i < 7 then
          (if i < 6 then 25142366239 else 25150754847)
        else
          (if i < 8 then 76430315551 else (if i < 9 then 348355432479 else 347281559583))
    else
      if i < 15 then
        if i < 12 then
          (if i < 11 then 299902828575 else 574747185183)
        else
          (if i < 13 then 696391166944 else (if i < 14 then 574881402903 else 915014291487))
      else
        if i < 17 then
          (if i < 16 then 845496324127 else 224866734111)
        else
          (if i < 18 then 798866402784 else (if i < 19 then 505891917855 else 790882250720))
  else
    if i < 30 then
      if i < 25 then
        if i < 22 then
          (if i < 21 then 724310257632 else 1033401143327)
        else
          (if i < 23 then 1038502854671 else (if i < 24 then 726460051360 else 567277907904))
      else
        if i < 27 then
          (if i < 26 then 455944030176 else 1066655027227)
        else
          (if i < 28 then 586370376672 else (if i < 29 then 490249236320 else 683211755551))
    else
      if i < 35 then
        if i < 32 then
          (if i < 31 then 339374092000 else 455408398048)
        else
          (if i < 33 then 250731589088 else (if i < 34 then 953247993885 else 525613788256))
      else
        if i < 37 then
          (if i < 36 then 308945747982 else 168383431552)
        else
          (if i < 38 then 92727611408 else (if i < 39 then 613482284800 else 284239263744))

private def ce40r17Nbrs (i : ℕ) : List ℕ :=
  if i < 20 then
    if i < 10 then
      if i < 5 then
        if i < 2 then
          if i < 1 then
            [5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 21, 22, 26, 29, 33]
          else
            [5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 21, 22, 26, 29, 35]
        else
          if i < 3 then
            [5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 21, 22, 29, 33, 35]
          else
            if i < 4 then
              [5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 18, 21, 22, 26, 29, 33, 35]
            else
              [5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 21, 26, 29, 33, 37]
      else
        if i < 7 then
          if i < 6 then
            [0, 1, 2, 3, 4, 12, 17, 19, 20, 23, 25, 27, 28, 30, 31, 32, 34]
          else
            [0, 1, 2, 3, 4, 12, 17, 19, 20, 24, 25, 27, 28, 30, 31, 32, 34]
        else
          if i < 8 then
            [0, 1, 2, 3, 4, 12, 17, 19, 20, 23, 24, 25, 27, 30, 31, 32, 36]
          else
            if i < 9 then
              [0, 1, 2, 3, 4, 12, 17, 19, 20, 23, 24, 25, 27, 28, 32, 36, 38]
            else
              [0, 1, 2, 3, 4, 12, 19, 20, 23, 24, 25, 27, 28, 30, 31, 36, 38]
    else
      if i < 15 then
        if i < 12 then
          if i < 11 then
            [0, 1, 2, 3, 4, 17, 19, 20, 23, 24, 25, 28, 30, 31, 32, 34, 38]
          else
            [0, 1, 2, 3, 4, 12, 17, 19, 20, 23, 24, 28, 30, 31, 32, 34, 39]
        else
          if i < 13 then
            [5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 18, 21, 26, 29, 33, 37, 39]
          else
            if i < 14 then
              [0, 1, 2, 4, 12, 17, 19, 20, 23, 24, 27, 28, 30, 31, 32, 34, 39]
            else
              [0, 1, 2, 3, 4, 12, 17, 19, 20, 24, 25, 27, 32, 34, 36, 38, 39]
      else
        if i < 17 then
          if i < 16 then
            [0, 1, 2, 3, 4, 12, 17, 23, 24, 25, 27, 28, 30, 31, 34, 38, 39]
          else
            [0, 1, 2, 3, 4, 12, 17, 19, 20, 24, 25, 27, 28, 30, 34, 36, 37]
        else
          if i < 18 then
            [5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 18, 21, 33, 35, 36, 37, 39]
          else
            if i < 19 then
              [0, 1, 2, 3, 4, 12, 17, 23, 24, 27, 30, 31, 32, 34, 36, 37, 38]
            else
              [5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 22, 26, 29, 35, 36, 37, 39]
  else
    if i < 30 then
      if i < 25 then
        if i < 22 then
          if i < 21 then
            [5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 22, 26, 29, 31, 35, 37, 39]
          else
            [0, 1, 2, 3, 4, 12, 17, 23, 24, 25, 27, 28, 31, 36, 37, 38, 39]
        else
          if i < 23 then
            [0, 1, 2, 3, 19, 20, 23, 24, 25, 27, 30, 31, 32, 36, 37, 38, 39]
          else
            if i < 24 then
              [5, 7, 8, 9, 10, 11, 13, 15, 18, 21, 22, 26, 29, 32, 35, 37, 39]
            else
              [6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 21, 22, 26, 28, 34, 39]
      else
        if i < 27 then
          if i < 26 then
            [5, 6, 7, 8, 9, 10, 14, 15, 16, 21, 22, 27, 29, 33, 35, 37, 38]
          else
            [0, 1, 3, 4, 12, 19, 20, 23, 24, 27, 28, 30, 35, 36, 37, 38, 39]
        else
          if i < 28 then
            [5, 6, 7, 8, 9, 13, 14, 15, 16, 18, 21, 22, 25, 26, 31, 35, 39]
          else
            if i < 29 then
              [5, 6, 8, 9, 10, 11, 13, 15, 16, 21, 24, 26, 29, 33, 36, 37, 38]
            else
              [0, 1, 2, 3, 4, 12, 19, 20, 23, 25, 28, 32, 33, 34, 35, 36, 39]
    else
      if i < 35 then
        if i < 32 then
          if i < 31 then
            [5, 6, 7, 9, 10, 11, 13, 15, 16, 18, 22, 26, 32, 33, 34, 35, 38]
          else
            [5, 6, 7, 9, 10, 11, 13, 15, 18, 20, 21, 22, 27, 33, 35, 37, 38]
        else
          if i < 33 then
            [5, 6, 7, 8, 10, 11, 13, 14, 18, 22, 23, 29, 30, 33, 35, 36, 37]
          else
            if i < 34 then
              [0, 2, 3, 4, 12, 17, 25, 28, 29, 30, 31, 32, 34, 35, 36, 38, 39]
            else
              [5, 6, 10, 11, 13, 14, 15, 16, 18, 24, 29, 30, 33, 35, 36, 37, 38]
      else
        if i < 37 then
          if i < 36 then
            [1, 2, 3, 17, 19, 20, 23, 25, 26, 27, 29, 30, 31, 32, 33, 34, 38]
          else
            [7, 8, 9, 14, 16, 17, 18, 19, 21, 22, 26, 28, 29, 32, 33, 34, 37]
        else
          if i < 38 then
            [4, 12, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 31, 32, 34, 36]
          else
            if i < 39 then
              [8, 9, 10, 14, 15, 18, 21, 22, 25, 26, 28, 30, 31, 33, 34, 35, 39]
            else
              [11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 26, 27, 29, 33, 38]

private def ce40r17Td (i : ℕ) : ℕ :=
  if i < 20 then
    if i < 10 then
      if i < 5 then
        if i < 2 then
          (if i < 1 then 1 else 2)
        else
          (if i < 3 then 3 else (if i < 4 then 4 else 5))
      else
        if i < 7 then
          (if i < 6 then 6 else 7)
        else
          (if i < 8 then 8 else (if i < 9 then 9 else 10))
    else
      if i < 15 then
        if i < 12 then
          (if i < 11 then 11 else 12)
        else
          (if i < 13 then 13 else (if i < 14 then 14 else 15))
      else
        if i < 17 then
          (if i < 16 then 16 else 17)
        else
          (if i < 18 then 18 else (if i < 19 then 19 else 20))
  else
    if i < 30 then
      if i < 25 then
        if i < 22 then
          (if i < 21 then 21 else 22)
        else
          (if i < 23 then 23 else (if i < 24 then 24 else 25))
      else
        if i < 27 then
          (if i < 26 then 26 else 27)
        else
          (if i < 28 then 28 else (if i < 29 then 29 else 30))
    else
      if i < 35 then
        if i < 32 then
          (if i < 31 then 31 else 32)
        else
          (if i < 33 then 34 else (if i < 34 then 35 else 36))
      else
        if i < 37 then
          (if i < 36 then 37 else 45)
        else
          (if i < 38 then 46 else (if i < 39 then 47 else 53))

private def ce40r17Parent (i : ℕ) : ℕ :=
  if i < 20 then
    if i < 10 then
      if i < 5 then
        if i < 2 then
          (if i < 1 then 0 else 5)
        else
          (if i < 3 then 5 else (if i < 4 then 5 else 5))
      else
        if i < 7 then
          (if i < 6 then 0 else 0)
        else
          (if i < 8 then 0 else (if i < 9 then 0 else 0))
    else
      if i < 15 then
        if i < 12 then
          (if i < 11 then 0 else 0)
        else
          (if i < 13 then 5 else (if i < 14 then 0 else 0))
      else
        if i < 17 then
          (if i < 16 then 0 else 0)
        else
          (if i < 18 then 5 else (if i < 19 then 0 else 5))
  else
    if i < 30 then
      if i < 25 then
        if i < 22 then
          (if i < 21 then 5 else 0)
        else
          (if i < 23 then 0 else (if i < 24 then 5 else 6))
      else
        if i < 27 then
          (if i < 26 then 5 else 0)
        else
          (if i < 28 then 5 else (if i < 29 then 5 else 0))
    else
      if i < 35 then
        if i < 32 then
          (if i < 31 then 5 else 5)
        else
          (if i < 33 then 5 else (if i < 34 then 0 else 5))
      else
        if i < 37 then
          (if i < 36 then 26 else 7)
        else
          (if i < 38 then 16 else (if i < 39 then 8 else 11))

private def ce40r17Dist (i : ℕ) : ℕ :=
  if i < 20 then
    if i < 10 then
      if i < 5 then
        if i < 2 then
          (if i < 1 then 0 else 2)
        else
          (if i < 3 then 2 else (if i < 4 then 2 else 2))
      else
        if i < 7 then
          (if i < 6 then 1 else 1)
        else
          (if i < 8 then 1 else (if i < 9 then 1 else 1))
    else
      if i < 15 then
        if i < 12 then
          (if i < 11 then 1 else 1)
        else
          (if i < 13 then 2 else (if i < 14 then 1 else 1))
      else
        if i < 17 then
          (if i < 16 then 1 else 1)
        else
          (if i < 18 then 2 else (if i < 19 then 1 else 2))
  else
    if i < 30 then
      if i < 25 then
        if i < 22 then
          (if i < 21 then 2 else 1)
        else
          (if i < 23 then 1 else (if i < 24 then 2 else 2))
      else
        if i < 27 then
          (if i < 26 then 2 else 1)
        else
          (if i < 28 then 2 else (if i < 29 then 2 else 1))
    else
      if i < 35 then
        if i < 32 then
          (if i < 31 then 2 else 2)
        else
          (if i < 33 then 2 else (if i < 34 then 1 else 2))
      else
        if i < 37 then
          (if i < 36 then 2 else 2)
        else
          (if i < 38 then 2 else (if i < 39 then 2 else 2))

private theorem ce40r17_check :
    checkMaskGraph 40 17 ce40r17Mask ce40r17Nbrs ce40r17Td ce40r17Parent ce40r17Dist = true := rfl

private theorem ce40r17_td_sum : sumFinAux ce40r17Td 40 = 861 := rfl

/-- Connected 17-regular K₃-irregular graph on 40 vertices (|E| = 340, T = 287, T - |E| = -53). -/
def ce40r17Graph : SimpleGraph (Fin 40) where
  Adj u v := Nat.testBit (ce40r17Mask u.val) v.val = true
  symm := (maskSimpleGraph ce40r17Mask ce40r17Nbrs ce40r17Td ce40r17Parent ce40r17Dist ce40r17_check).symm
  loopless := (maskSimpleGraph ce40r17Mask ce40r17Nbrs ce40r17Td ce40r17Parent ce40r17Dist ce40r17_check).loopless

instance ce40r17Graph_decAdj : DecidableRel ce40r17Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (Nat.testBit (ce40r17Mask u.val) v.val = true))

private theorem ce40r17_props :
    ce40r17Graph.Connected ∧
    ce40r17Graph.IsRegularOfDegree 17 ∧
    (∀ v : Fin 40, triangleDegree ce40r17Graph v = ce40r17Td v.val) ∧
    IsK3Irregular ce40r17Graph ∧
    2 * ce40r17Graph.edgeFinset.card = 40 * 17 ∧
    3 * (ce40r17Graph.cliqueFinset 3).card = 861 :=
  maskSimpleGraph_props (by omega : 0 < 40) ce40r17Graph ce40r17Mask ce40r17Nbrs ce40r17Td
    ce40r17Parent ce40r17Dist (fun _ _ => Iff.rfl) ce40r17_check ce40r17_td_sum

theorem ce40r17_connected : ce40r17Graph.Connected := ce40r17_props.1
theorem ce40r17_regular : ce40r17Graph.IsRegularOfDegree 17 := ce40r17_props.2.1
theorem ce40r17_triangleDegree (v : Fin 40) : triangleDegree ce40r17Graph v = ce40r17Td v.val :=
  ce40r17_props.2.2.1 v
theorem ce40r17_k3Irregular : IsK3Irregular ce40r17Graph := ce40r17_props.2.2.2.1
theorem ce40r17_card_edges : ce40r17Graph.edgeFinset.card = 340 := by
  have := ce40r17_props.2.2.2.2.1; omega
theorem ce40r17_card_triangles : (ce40r17Graph.cliqueFinset 3).card = 287 := by
  have := ce40r17_props.2.2.2.2.2; omega

theorem ce40r17_triangles_strict_lt_edges :
    (ce40r17Graph.cliqueFinset 3).card < ce40r17Graph.edgeFinset.card := by
  rw [ce40r17_card_triangles, ce40r17_card_edges]; omega


/-! ### Explicit witness `ce42r18`: n = 42, r = 18, |E| = 378, T(G) = 318 (T - |E| = -60, T/|E| = 0.8413) -/

private def ce42r18Mask (i : ℕ) : ℕ :=
  if i < 21 then
    if i < 10 then
      if i < 5 then
        if i < 2 then
          (if i < 1 then 18270353296 else 9680418704)
        else
          (if i < 3 then 26858190736 else (if i < 4 then 26860222352 else 110578665583))
      else
        if i < 7 then
          (if i < 6 then 2207629932432 else 2225874106256)
        else
          (if i < 8 then 1210023184495 else (if i < 9 then 247749183599 else 660267370607))
    else
      if i < 15 then
        if i < 12 then
          (if i < 11 then 1345314654319 else 568025642896)
        else
          (if i < 13 then 1519059503215 else (if i < 14 then 2064755230831 else 1071963474031))
      else
        if i < 18 then
          (if i < 16 then 2286012430224 else (if i < 17 then 2069066975335 else 3409079961711))
        else
          (if i < 19 then 4295218989167 else (if i < 20 then 2171357626479 else 4330249816111))
  else
    if i < 31 then
      if i < 26 then
        if i < 23 then
          (if i < 22 then 2072841848939 else 1046193670255)
        else
          (if i < 24 then 4096073435183 else (if i < 25 then 3445649979280 else 97718720400))
      else
        if i < 28 then
          (if i < 27 then 3329681748240 else 3186868828048)
        else
          (if i < 29 then 2809998304912 else (if i < 30 then 4150021797776 else 3144838842447))
    else
      if i < 36 then
        if i < 33 then
          (if i < 32 then 2894856942480 else 3169766299536)
        else
          (if i < 34 then 127764791406 else (if i < 35 then 2106647939149 else 3737973049232))
      else
        if i < 39 then
          (if i < 37 then 3583124359056 else (if i < 38 then 58149664000 else 3424841986048))
        else
          (if i < 40 then 25652193792 else (if i < 41 then 395770279040 else 386506588256))

private def ce42r18Nbrs (i : ℕ) : List ℕ :=
  if i < 21 then
    if i < 10 then
      if i < 5 then
        if i < 2 then
          if i < 1 then
            [4, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 30, 34]
          else
            [4, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 30, 33]
        else
          if i < 3 then
            [4, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 30, 33, 34]
          else
            if i < 4 then
              [4, 7, 8, 9, 10, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 30, 33, 34]
            else
              [0, 1, 2, 3, 5, 6, 11, 15, 24, 25, 26, 27, 28, 29, 31, 32, 35, 36]
      else
        if i < 7 then
          if i < 6 then
            [4, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 33, 41]
          else
            [4, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 21, 22, 30, 33, 34, 41]
        else
          if i < 8 then
            [0, 1, 2, 3, 5, 6, 11, 15, 24, 25, 27, 28, 29, 31, 32, 35, 36, 40]
          else
            if i < 9 then
              [0, 1, 2, 3, 5, 6, 11, 15, 24, 25, 26, 27, 29, 31, 32, 35, 36, 37]
            else
              [0, 1, 2, 3, 5, 6, 11, 15, 24, 25, 27, 28, 29, 31, 32, 35, 36, 39]
    else
      if i < 15 then
        if i < 12 then
          if i < 11 then
            [0, 1, 2, 3, 5, 6, 11, 15, 24, 25, 27, 28, 29, 32, 35, 36, 37, 40]
          else
            [4, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 30, 34, 39]
        else
          if i < 13 then
            [0, 1, 2, 3, 5, 6, 11, 15, 24, 25, 26, 27, 29, 31, 32, 37, 38, 40]
          else
            if i < 14 then
              [0, 1, 2, 3, 5, 6, 11, 15, 24, 26, 27, 28, 29, 31, 37, 38, 39, 40]
            else
              [0, 1, 2, 3, 5, 6, 11, 15, 25, 26, 28, 31, 32, 35, 36, 37, 38, 39]
      else
        if i < 18 then
          if i < 16 then
            [4, 7, 8, 9, 10, 12, 13, 14, 16, 18, 20, 21, 22, 23, 30, 34, 36, 41]
          else
            if i < 17 then
              [0, 1, 2, 5, 6, 11, 15, 25, 26, 27, 28, 29, 31, 32, 37, 38, 39, 40]
            else
              [0, 1, 2, 3, 5, 6, 11, 24, 26, 27, 28, 29, 31, 32, 35, 36, 40, 41]
        else
          if i < 19 then
            [0, 1, 2, 3, 5, 6, 11, 15, 24, 25, 26, 27, 35, 37, 38, 39, 40, 41]
          else
            if i < 20 then
              [0, 1, 2, 3, 5, 6, 24, 25, 26, 27, 31, 32, 35, 36, 37, 38, 39, 40]
            else
              [0, 1, 2, 3, 5, 11, 15, 24, 25, 26, 28, 29, 36, 37, 38, 39, 40, 41]
  else
    if i < 31 then
      if i < 26 then
        if i < 23 then
          if i < 22 then
            [0, 1, 3, 5, 6, 11, 15, 24, 25, 26, 27, 28, 31, 33, 37, 38, 39, 40]
          else
            [0, 1, 2, 3, 5, 6, 11, 15, 25, 26, 28, 31, 32, 33, 36, 37, 38, 39]
        else
          if i < 24 then
            [0, 1, 2, 3, 5, 11, 15, 24, 28, 29, 31, 32, 35, 36, 37, 39, 40, 41]
          else
            if i < 25 then
              [4, 7, 8, 9, 10, 12, 13, 17, 18, 19, 20, 21, 23, 30, 33, 37, 40, 41]
            else
              [4, 7, 8, 9, 10, 12, 14, 16, 18, 19, 20, 21, 22, 30, 31, 33, 34, 36]
      else
        if i < 28 then
          if i < 27 then
            [4, 8, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 30, 32, 33, 34, 40, 41]
          else
            [4, 7, 8, 9, 10, 12, 13, 16, 17, 18, 19, 21, 33, 34, 37, 38, 39, 41]
        else
          if i < 29 then
            [4, 7, 9, 10, 13, 14, 16, 17, 20, 21, 22, 23, 30, 33, 34, 35, 39, 41]
          else
            if i < 30 then
              [4, 7, 8, 9, 10, 12, 13, 16, 17, 20, 23, 30, 33, 34, 38, 39, 40, 41]
            else
              [0, 1, 2, 3, 6, 11, 15, 24, 25, 26, 28, 29, 34, 35, 36, 38, 39, 41]
    else
      if i < 36 then
        if i < 33 then
          if i < 32 then
            [4, 7, 8, 9, 12, 13, 14, 16, 17, 19, 21, 22, 23, 25, 33, 37, 39, 41]
          else
            [4, 7, 8, 9, 10, 12, 14, 16, 17, 19, 22, 23, 26, 33, 37, 38, 39, 41]
        else
          if i < 34 then
            [1, 2, 3, 5, 6, 21, 22, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 36]
          else
            if i < 35 then
              [0, 2, 3, 6, 11, 15, 25, 26, 27, 28, 29, 30, 33, 35, 37, 38, 39, 40]
            else
              [4, 7, 8, 9, 10, 14, 17, 18, 19, 23, 28, 30, 33, 34, 37, 38, 40, 41]
      else
        if i < 39 then
          if i < 37 then
            [4, 7, 8, 9, 10, 14, 15, 17, 19, 20, 22, 23, 25, 30, 33, 38, 40, 41]
          else
            if i < 38 then
              [8, 10, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 27, 31, 32, 34, 35]
            else
              [12, 13, 14, 16, 18, 19, 20, 21, 22, 27, 29, 30, 32, 34, 35, 36, 40, 41]
        else
          if i < 40 then
            [9, 11, 13, 14, 16, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32, 34]
          else
            if i < 41 then
              [7, 10, 12, 13, 16, 17, 18, 19, 20, 21, 23, 24, 26, 29, 34, 35, 36, 38]
            else
              [5, 6, 15, 17, 18, 20, 23, 24, 26, 27, 28, 29, 30, 31, 32, 35, 36, 38]

private def ce42r18Td (i : ℕ) : ℕ :=
  if i < 21 then
    if i < 10 then
      if i < 5 then
        if i < 2 then
          (if i < 1 then 1 else 2)
        else
          (if i < 3 then 3 else (if i < 4 then 4 else 5))
      else
        if i < 7 then
          (if i < 6 then 6 else 7)
        else
          (if i < 8 then 8 else (if i < 9 then 9 else 10))
    else
      if i < 15 then
        if i < 12 then
          (if i < 11 then 11 else 12)
        else
          (if i < 13 then 13 else (if i < 14 then 14 else 15))
      else
        if i < 18 then
          (if i < 16 then 16 else (if i < 17 then 17 else 18))
        else
          (if i < 19 then 19 else (if i < 20 then 20 else 21))
  else
    if i < 31 then
      if i < 26 then
        if i < 23 then
          (if i < 22 then 22 else 23)
        else
          (if i < 24 then 24 else (if i < 25 then 25 else 26))
      else
        if i < 28 then
          (if i < 27 then 27 else 28)
        else
          (if i < 29 then 29 else (if i < 30 then 30 else 31))
    else
      if i < 36 then
        if i < 33 then
          (if i < 32 then 32 else 33)
        else
          (if i < 34 then 34 else (if i < 35 then 36 else 38))
      else
        if i < 39 then
          (if i < 37 then 40 else (if i < 38 then 42 else 48))
        else
          (if i < 40 then 50 else (if i < 41 then 52 else 53))

private def ce42r18Parent (i : ℕ) : ℕ :=
  if i < 21 then
    if i < 10 then
      if i < 5 then
        if i < 2 then
          (if i < 1 then 0 else 4)
        else
          (if i < 3 then 4 else (if i < 4 then 4 else 0))
      else
        if i < 7 then
          (if i < 6 then 4 else 4)
        else
          (if i < 8 then 0 else (if i < 9 then 0 else 0))
    else
      if i < 15 then
        if i < 12 then
          (if i < 11 then 0 else 4)
        else
          (if i < 13 then 0 else (if i < 14 then 0 else 0))
      else
        if i < 18 then
          (if i < 16 then 4 else (if i < 17 then 0 else 0))
        else
          (if i < 19 then 0 else (if i < 20 then 0 else 0))
  else
    if i < 31 then
      if i < 26 then
        if i < 23 then
          (if i < 22 then 0 else 0)
        else
          (if i < 24 then 0 else (if i < 25 then 4 else 4))
      else
        if i < 28 then
          (if i < 27 then 4 else 4)
        else
          (if i < 29 then 4 else (if i < 30 then 4 else 0))
    else
      if i < 36 then
        if i < 33 then
          (if i < 32 then 4 else 4)
        else
          (if i < 34 then 21 else (if i < 35 then 0 else 4))
      else
        if i < 39 then
          (if i < 37 then 4 else (if i < 38 then 8 else 12))
        else
          (if i < 40 then 9 else (if i < 41 then 7 else 17))

private def ce42r18Dist (i : ℕ) : ℕ :=
  if i < 21 then
    if i < 10 then
      if i < 5 then
        if i < 2 then
          (if i < 1 then 0 else 2)
        else
          (if i < 3 then 2 else (if i < 4 then 2 else 1))
      else
        if i < 7 then
          (if i < 6 then 2 else 2)
        else
          (if i < 8 then 1 else (if i < 9 then 1 else 1))
    else
      if i < 15 then
        if i < 12 then
          (if i < 11 then 1 else 2)
        else
          (if i < 13 then 1 else (if i < 14 then 1 else 1))
      else
        if i < 18 then
          (if i < 16 then 2 else (if i < 17 then 1 else 1))
        else
          (if i < 19 then 1 else (if i < 20 then 1 else 1))
  else
    if i < 31 then
      if i < 26 then
        if i < 23 then
          (if i < 22 then 1 else 1)
        else
          (if i < 24 then 1 else (if i < 25 then 2 else 2))
      else
        if i < 28 then
          (if i < 27 then 2 else 2)
        else
          (if i < 29 then 2 else (if i < 30 then 2 else 1))
    else
      if i < 36 then
        if i < 33 then
          (if i < 32 then 2 else 2)
        else
          (if i < 34 then 2 else (if i < 35 then 1 else 2))
      else
        if i < 39 then
          (if i < 37 then 2 else (if i < 38 then 2 else 2))
        else
          (if i < 40 then 2 else (if i < 41 then 2 else 2))

private theorem ce42r18_check :
    checkMaskGraph 42 18 ce42r18Mask ce42r18Nbrs ce42r18Td ce42r18Parent ce42r18Dist = true := rfl

private theorem ce42r18_td_sum : sumFinAux ce42r18Td 42 = 954 := rfl

/-- Connected 18-regular K₃-irregular graph on 42 vertices (|E| = 378, T = 318, T - |E| = -60). -/
def ce42r18Graph : SimpleGraph (Fin 42) where
  Adj u v := Nat.testBit (ce42r18Mask u.val) v.val = true
  symm := (maskSimpleGraph ce42r18Mask ce42r18Nbrs ce42r18Td ce42r18Parent ce42r18Dist ce42r18_check).symm
  loopless := (maskSimpleGraph ce42r18Mask ce42r18Nbrs ce42r18Td ce42r18Parent ce42r18Dist ce42r18_check).loopless

instance ce42r18Graph_decAdj : DecidableRel ce42r18Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (Nat.testBit (ce42r18Mask u.val) v.val = true))

private theorem ce42r18_props :
    ce42r18Graph.Connected ∧
    ce42r18Graph.IsRegularOfDegree 18 ∧
    (∀ v : Fin 42, triangleDegree ce42r18Graph v = ce42r18Td v.val) ∧
    IsK3Irregular ce42r18Graph ∧
    2 * ce42r18Graph.edgeFinset.card = 42 * 18 ∧
    3 * (ce42r18Graph.cliqueFinset 3).card = 954 :=
  maskSimpleGraph_props (by omega : 0 < 42) ce42r18Graph ce42r18Mask ce42r18Nbrs ce42r18Td
    ce42r18Parent ce42r18Dist (fun _ _ => Iff.rfl) ce42r18_check ce42r18_td_sum

theorem ce42r18_connected : ce42r18Graph.Connected := ce42r18_props.1
theorem ce42r18_regular : ce42r18Graph.IsRegularOfDegree 18 := ce42r18_props.2.1
theorem ce42r18_triangleDegree (v : Fin 42) : triangleDegree ce42r18Graph v = ce42r18Td v.val :=
  ce42r18_props.2.2.1 v
theorem ce42r18_k3Irregular : IsK3Irregular ce42r18Graph := ce42r18_props.2.2.2.1
theorem ce42r18_card_edges : ce42r18Graph.edgeFinset.card = 378 := by
  have := ce42r18_props.2.2.2.2.1; omega
theorem ce42r18_card_triangles : (ce42r18Graph.cliqueFinset 3).card = 318 := by
  have := ce42r18_props.2.2.2.2.2; omega

theorem ce42r18_triangles_strict_lt_edges :
    (ce42r18Graph.cliqueFinset 3).card < ce42r18Graph.edgeFinset.card := by
  rw [ce42r18_card_triangles, ce42r18_card_edges]; omega


/-! ### Explicit witness `ce44r19`: n = 44, r = 19, |E| = 418, T(G) = 355 (T - |E| = -63, T/|E| = 0.8493) -/

private def ce44r19Mask (i : ℕ) : ℕ :=
  if i < 22 then
    if i < 11 then
      if i < 5 then
        if i < 2 then
          (if i < 1 then 8705277632 else 1099626970816)
        else
          (if i < 3 then 1108216774336 else (if i < 4 then 1108216872640 else 2207724338880))
      else
        if i < 8 then
          (if i < 6 then 2207728516800 else (if i < 7 then 540782100799 else 1073358045503))
        else
          (if i < 9 then 11003786952384 else (if i < 10 then 5213303865663 else 5179613118783))
    else
      if i < 16 then
        if i < 13 then
          (if i < 12 then 4939078172991 else 5402936738111)
        else
          (if i < 14 then 9646381203775 else (if i < 15 then 9062265651487 else 9334996074807))
      else
        if i < 19 then
          (if i < 17 then 9879920050495 else (if i < 18 then 2120524759355 else 7120537780543))
        else
          (if i < 20 then 6241545879871 else (if i < 21 then 7477422719039 else 16492722647744))
  else
    if i < 33 then
      if i < 27 then
        if i < 24 then
          (if i < 23 then 7652425859375 else 5320812265791)
        else
          (if i < 25 then 9921485596352 else (if i < 26 then 16425987080255 else 16208149610815))
      else
        if i < 30 then
          (if i < 28 then 6605976108224 else (if i < 29 then 12103400029696 else 7842650062016))
        else
          (if i < 31 then 10449765924544 else (if i < 32 then 15676711796416 else 16493820444352))
    else
      if i < 38 then
        if i < 35 then
          (if i < 34 then 6445563117885 else 3341582855744)
        else
          (if i < 36 then 12670222719680 else (if i < 37 then 12790526234304 else 1443751780032))
      else
        if i < 41 then
          (if i < 39 then 14441875224768 else (if i < 40 then 11107974198912 else 11542475702286))
        else
          (if i < 42 then 1777016766768 else (if i < 43 then 9086791589376 else 6433175363840))

private def ce44r19Nbrs (i : ℕ) : List ℕ :=
  if i < 22 then
    if i < 11 then
      if i < 5 then
        if i < 2 then
          if i < 1 then
            [6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 33]
          else
            [6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 40]
        else
          if i < 3 then
            [6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 25, 26, 33, 40]
          else
            if i < 4 then
              [6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 25, 26, 33, 40]
            else
              [6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 25, 26, 33, 41]
      else
        if i < 8 then
          if i < 6 then
            [6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 33, 41]
          else
            if i < 7 then
              [0, 1, 2, 3, 4, 5, 8, 21, 24, 27, 29, 30, 31, 32, 34, 35, 36, 37, 38]
            else
              [0, 1, 2, 3, 4, 5, 8, 21, 24, 27, 29, 30, 31, 32, 35, 36, 37, 38, 39]
        else
          if i < 9 then
            [6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 26, 33, 41, 43]
          else
            if i < 10 then
              [0, 1, 2, 3, 4, 5, 8, 21, 24, 28, 30, 31, 32, 34, 35, 36, 37, 39, 42]
            else
              [0, 1, 2, 3, 4, 5, 8, 24, 27, 28, 29, 30, 31, 32, 34, 36, 37, 39, 42]
    else
      if i < 16 then
        if i < 13 then
          if i < 12 then
            [0, 1, 2, 3, 4, 5, 8, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 42]
          else
            [0, 1, 2, 3, 4, 5, 8, 21, 27, 28, 29, 30, 31, 32, 35, 37, 38, 39, 42]
        else
          if i < 14 then
            [0, 1, 2, 3, 4, 5, 8, 21, 24, 27, 28, 29, 30, 31, 32, 34, 38, 39, 43]
          else
            if i < 15 then
              [0, 1, 2, 3, 4, 8, 21, 24, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 43]
            else
              [0, 1, 2, 4, 5, 8, 21, 24, 27, 28, 29, 30, 32, 34, 35, 36, 37, 38, 43]
      else
        if i < 19 then
          if i < 17 then
            [0, 1, 2, 3, 4, 5, 8, 21, 24, 27, 28, 30, 34, 35, 36, 37, 38, 39, 43]
          else
            if i < 18 then
              [0, 1, 3, 4, 5, 8, 21, 24, 27, 28, 29, 31, 32, 34, 35, 37, 38, 39, 40]
            else
              [0, 1, 2, 3, 4, 5, 8, 21, 24, 29, 30, 31, 32, 35, 36, 37, 38, 41, 42]
        else
          if i < 20 then
            [0, 1, 2, 3, 4, 5, 8, 21, 24, 27, 28, 29, 32, 34, 35, 37, 39, 40, 42]
          else
            if i < 21 then
              [0, 1, 2, 3, 4, 5, 21, 24, 27, 28, 29, 30, 31, 34, 35, 38, 39, 41, 42]
            else
              [6, 7, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 40, 41, 42, 43]
  else
    if i < 33 then
      if i < 27 then
        if i < 24 then
          if i < 23 then
            [0, 1, 2, 3, 5, 8, 21, 27, 28, 29, 31, 32, 34, 36, 37, 38, 39, 41, 42]
          else
            [0, 1, 2, 3, 4, 5, 8, 21, 24, 27, 28, 30, 31, 33, 34, 36, 38, 39, 42]
        else
          if i < 25 then
            [6, 7, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 23, 25, 26, 33, 34, 40, 43]
          else
            if i < 26 then
              [0, 1, 2, 3, 4, 5, 21, 24, 27, 28, 29, 30, 36, 37, 38, 39, 41, 42, 43]
            else
              [0, 1, 2, 3, 4, 5, 8, 24, 30, 31, 32, 34, 35, 36, 37, 39, 41, 42, 43]
      else
        if i < 30 then
          if i < 28 then
            [6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 25, 28, 33, 41, 42]
          else
            if i < 29 then
              [9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 25, 27, 33, 40, 41, 43]
            else
              [6, 7, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 25, 33, 37, 40, 41, 42]
        else
          if i < 31 then
            [6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 23, 25, 26, 32, 39, 40, 43]
          else
            if i < 32 then
              [6, 7, 9, 10, 11, 12, 13, 14, 17, 18, 20, 22, 23, 26, 33, 38, 41, 42, 43]
            else
              [6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 22, 26, 30, 40, 41, 42, 43]
    else
      if i < 38 then
        if i < 35 then
          if i < 34 then
            [0, 2, 3, 4, 5, 8, 23, 24, 27, 28, 29, 31, 34, 35, 36, 38, 39, 40, 42]
          else
            [6, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 26, 33, 35, 40, 41]
        else
          if i < 36 then
            [6, 7, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 26, 33, 34, 39, 40, 41, 43]
          else
            if i < 37 then
              [6, 7, 9, 10, 11, 14, 15, 16, 18, 22, 23, 25, 26, 33, 37, 39, 40, 41, 43]
            else
              [6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 22, 25, 26, 29, 36, 38, 40]
      else
        if i < 41 then
          if i < 39 then
            [6, 7, 11, 12, 13, 15, 16, 17, 18, 20, 22, 23, 25, 31, 33, 37, 40, 42, 43]
          else
            if i < 40 then
              [7, 9, 10, 12, 13, 16, 17, 19, 20, 22, 23, 25, 26, 30, 33, 35, 36, 41, 43]
            else
              [1, 2, 3, 17, 19, 21, 24, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 41, 43]
        else
          if i < 42 then
            [4, 5, 8, 18, 20, 21, 22, 25, 26, 27, 28, 29, 31, 32, 34, 35, 36, 39, 40]
          else
            if i < 43 then
              [9, 10, 11, 12, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 31, 32, 33, 38, 43]
            else
              [8, 13, 14, 15, 16, 21, 24, 25, 26, 28, 30, 31, 32, 35, 36, 38, 39, 40, 42]

private def ce44r19Td (i : ℕ) : ℕ :=
  if i < 22 then
    if i < 11 then
      if i < 5 then
        if i < 2 then
          (if i < 1 then 1 else 2)
        else
          (if i < 3 then 3 else (if i < 4 then 4 else 5))
      else
        if i < 8 then
          (if i < 6 then 6 else (if i < 7 then 7 else 8))
        else
          (if i < 9 then 9 else (if i < 10 then 10 else 11))
    else
      if i < 16 then
        if i < 13 then
          (if i < 12 then 12 else 13)
        else
          (if i < 14 then 14 else (if i < 15 then 15 else 16))
      else
        if i < 19 then
          (if i < 17 then 17 else (if i < 18 then 18 else 19))
        else
          (if i < 20 then 20 else (if i < 21 then 21 else 22))
  else
    if i < 33 then
      if i < 27 then
        if i < 24 then
          (if i < 23 then 23 else 24)
        else
          (if i < 25 then 25 else (if i < 26 then 26 else 27))
      else
        if i < 30 then
          (if i < 28 then 28 else (if i < 29 then 29 else 30))
        else
          (if i < 31 then 31 else (if i < 32 then 32 else 33))
    else
      if i < 38 then
        if i < 35 then
          (if i < 34 then 34 else 35)
        else
          (if i < 36 then 36 else (if i < 37 then 37 else 39))
      else
        if i < 41 then
          (if i < 39 then 41 else (if i < 40 then 42 else 52))
        else
          (if i < 42 then 58 else (if i < 43 then 60 else 70))

private def ce44r19Parent (i : ℕ) : ℕ :=
  if i < 22 then
    if i < 11 then
      if i < 5 then
        if i < 2 then
          (if i < 1 then 0 else 6)
        else
          (if i < 3 then 6 else (if i < 4 then 6 else 6))
      else
        if i < 8 then
          (if i < 6 then 6 else (if i < 7 then 0 else 0))
        else
          (if i < 9 then 6 else (if i < 10 then 0 else 0))
    else
      if i < 16 then
        if i < 13 then
          (if i < 12 then 0 else 0)
        else
          (if i < 14 then 0 else (if i < 15 then 0 else 0))
      else
        if i < 19 then
          (if i < 17 then 0 else (if i < 18 then 0 else 0))
        else
          (if i < 20 then 0 else (if i < 21 then 0 else 6))
  else
    if i < 33 then
      if i < 27 then
        if i < 24 then
          (if i < 23 then 0 else 0)
        else
          (if i < 25 then 6 else (if i < 26 then 0 else 0))
      else
        if i < 30 then
          (if i < 28 then 6 else (if i < 29 then 9 else 6))
        else
          (if i < 31 then 6 else (if i < 32 then 6 else 6))
    else
      if i < 38 then
        if i < 35 then
          (if i < 34 then 0 else 6)
        else
          (if i < 36 then 6 else (if i < 37 then 6 else 6))
      else
        if i < 41 then
          (if i < 39 then 6 else (if i < 40 then 7 else 17))
        else
          (if i < 42 then 18 else (if i < 43 then 9 else 13))

private def ce44r19Dist (i : ℕ) : ℕ :=
  if i < 22 then
    if i < 11 then
      if i < 5 then
        if i < 2 then
          (if i < 1 then 0 else 2)
        else
          (if i < 3 then 2 else (if i < 4 then 2 else 2))
      else
        if i < 8 then
          (if i < 6 then 2 else (if i < 7 then 1 else 1))
        else
          (if i < 9 then 2 else (if i < 10 then 1 else 1))
    else
      if i < 16 then
        if i < 13 then
          (if i < 12 then 1 else 1)
        else
          (if i < 14 then 1 else (if i < 15 then 1 else 1))
      else
        if i < 19 then
          (if i < 17 then 1 else (if i < 18 then 1 else 1))
        else
          (if i < 20 then 1 else (if i < 21 then 1 else 2))
  else
    if i < 33 then
      if i < 27 then
        if i < 24 then
          (if i < 23 then 1 else 1)
        else
          (if i < 25 then 2 else (if i < 26 then 1 else 1))
      else
        if i < 30 then
          (if i < 28 then 2 else (if i < 29 then 2 else 2))
        else
          (if i < 31 then 2 else (if i < 32 then 2 else 2))
    else
      if i < 38 then
        if i < 35 then
          (if i < 34 then 1 else 2)
        else
          (if i < 36 then 2 else (if i < 37 then 2 else 2))
      else
        if i < 41 then
          (if i < 39 then 2 else (if i < 40 then 2 else 2))
        else
          (if i < 42 then 2 else (if i < 43 then 2 else 2))

private theorem ce44r19_check :
    checkMaskGraph 44 19 ce44r19Mask ce44r19Nbrs ce44r19Td ce44r19Parent ce44r19Dist = true := rfl

private theorem ce44r19_td_sum : sumFinAux ce44r19Td 44 = 1065 := rfl

/-- Connected 19-regular K₃-irregular graph on 44 vertices (|E| = 418, T = 355, T - |E| = -63). -/
def ce44r19Graph : SimpleGraph (Fin 44) where
  Adj u v := Nat.testBit (ce44r19Mask u.val) v.val = true
  symm := (maskSimpleGraph ce44r19Mask ce44r19Nbrs ce44r19Td ce44r19Parent ce44r19Dist ce44r19_check).symm
  loopless := (maskSimpleGraph ce44r19Mask ce44r19Nbrs ce44r19Td ce44r19Parent ce44r19Dist ce44r19_check).loopless

instance ce44r19Graph_decAdj : DecidableRel ce44r19Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (Nat.testBit (ce44r19Mask u.val) v.val = true))

private theorem ce44r19_props :
    ce44r19Graph.Connected ∧
    ce44r19Graph.IsRegularOfDegree 19 ∧
    (∀ v : Fin 44, triangleDegree ce44r19Graph v = ce44r19Td v.val) ∧
    IsK3Irregular ce44r19Graph ∧
    2 * ce44r19Graph.edgeFinset.card = 44 * 19 ∧
    3 * (ce44r19Graph.cliqueFinset 3).card = 1065 :=
  maskSimpleGraph_props (by omega : 0 < 44) ce44r19Graph ce44r19Mask ce44r19Nbrs ce44r19Td
    ce44r19Parent ce44r19Dist (fun _ _ => Iff.rfl) ce44r19_check ce44r19_td_sum

theorem ce44r19_connected : ce44r19Graph.Connected := ce44r19_props.1
theorem ce44r19_regular : ce44r19Graph.IsRegularOfDegree 19 := ce44r19_props.2.1
theorem ce44r19_triangleDegree (v : Fin 44) : triangleDegree ce44r19Graph v = ce44r19Td v.val :=
  ce44r19_props.2.2.1 v
theorem ce44r19_k3Irregular : IsK3Irregular ce44r19Graph := ce44r19_props.2.2.2.1
theorem ce44r19_card_edges : ce44r19Graph.edgeFinset.card = 418 := by
  have := ce44r19_props.2.2.2.2.1; omega
theorem ce44r19_card_triangles : (ce44r19Graph.cliqueFinset 3).card = 355 := by
  have := ce44r19_props.2.2.2.2.2; omega

theorem ce44r19_triangles_strict_lt_edges :
    (ce44r19Graph.cliqueFinset 3).card < ce44r19Graph.edgeFinset.card := by
  rw [ce44r19_card_triangles, ce44r19_card_edges]; omega


/-! ### Explicit witness `ce44r20`: n = 44, r = 20, |E| = 440, T(G) = 391 (T - |E| = -49, T/|E| = 0.8886) -/

private def ce44r20Mask (i : ℕ) : ℕ :=
  if i < 22 then
    if i < 11 then
      if i < 5 then
        if i < 2 then
          (if i < 1 then 209525372896 else 1171598047200)
        else
          (if i < 3 then 1240317523936 else (if i < 4 then 1306889517024 else 1309036738528))
      else
        if i < 8 then
          (if i < 6 then 889986254879 else (if i < 7 then 2814131603487 else 3084714543135))
        else
          (if i < 9 then 5270852896799 else (if i < 10 then 6937266653215 else 7465581185055))
    else
      if i < 16 then
        if i < 13 then
          (if i < 12 then 10104987416544 else 7486502373407)
        else
          (if i < 14 then 11610207848479 else (if i < 15 then 15458448214047 else 2407474886624))
      else
        if i < 19 then
          (if i < 17 then 16240165816351 else (if i < 18 then 16273955129375 else 14084121593871))
        else
          (if i < 20 then 16248251385887 else (if i < 21 then 1307425863648 else 6971592837151))
  else
    if i < 33 then
      if i < 27 then
        if i < 24 then
          (if i < 23 then 10516372879328 else 8577709277215)
        else
          (if i < 25 then 9005886818272 else (if i < 26 then 10377860380128 else 10139487516640))
      else
        if i < 30 then
          (if i < 28 then 15578774405151 else (if i < 29 then 5636224940000 else 10105130412000))
        else
          (if i < 31 then 14212970579999 else (if i < 32 then 17382357633047 else 12647750660960))
    else
      if i < 38 then
        if i < 35 then
          (if i < 34 then 16701117462496 else 14984078652128)
        else
          (if i < 36 then 4882514212832 else (if i < 37 then 12962872985627 else 3910552029213))
      else
        if i < 41 then
          (if i < 39 then 12200973375392 else (if i < 40 then 4628914583008 else 4912214706206))
        else
          (if i < 42 then 496214210240 else (if i < 43 then 1713032353536 else 377677113344))

private def ce44r20Nbrs (i : ℕ) : List ℕ :=
  if i < 22 then
    if i < 11 then
      if i < 5 then
        if i < 2 then
          if i < 1 then
            [5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 21, 23, 27, 30, 31, 36, 37]
          else
            [5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 21, 23, 27, 30, 31, 36, 40]
        else
          if i < 3 then
            [5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 21, 23, 27, 30, 31, 37, 40]
          else
            if i < 4 then
              [5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 21, 23, 27, 30, 36, 37, 40]
            else
              [5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 19, 21, 23, 27, 30, 31, 36, 37, 40]
      else
        if i < 8 then
          if i < 6 then
            [0, 1, 2, 3, 4, 11, 15, 20, 22, 24, 25, 26, 28, 29, 32, 33, 34, 35, 38, 39]
          else
            if i < 7 then
              [0, 1, 2, 3, 4, 11, 15, 20, 22, 24, 25, 26, 28, 29, 32, 33, 34, 35, 39, 41]
            else
              [0, 1, 2, 3, 4, 11, 15, 20, 22, 24, 25, 26, 28, 29, 33, 34, 35, 38, 39, 41]
        else
          if i < 9 then
            [0, 1, 2, 3, 4, 11, 15, 20, 22, 24, 25, 26, 28, 29, 32, 33, 35, 38, 39, 42]
          else
            if i < 10 then
              [0, 1, 2, 3, 4, 11, 15, 20, 22, 24, 26, 28, 29, 32, 33, 34, 35, 38, 41, 42]
            else
              [0, 1, 2, 3, 4, 11, 15, 20, 22, 24, 25, 26, 28, 29, 33, 35, 38, 39, 41, 42]
    else
      if i < 16 then
        if i < 13 then
          if i < 12 then
            [5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 21, 30, 31, 36, 37, 40, 43]
          else
            [0, 1, 2, 3, 4, 11, 15, 20, 22, 25, 26, 28, 32, 33, 34, 35, 38, 39, 41, 42]
        else
          if i < 14 then
            [0, 1, 2, 3, 4, 11, 15, 20, 22, 25, 26, 28, 29, 32, 33, 34, 35, 39, 41, 43]
          else
            if i < 15 then
              [0, 1, 2, 3, 4, 11, 15, 20, 22, 24, 25, 28, 29, 32, 33, 34, 35, 41, 42, 43]
            else
              [5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 21, 23, 27, 31, 36, 37, 41]
      else
        if i < 19 then
          if i < 17 then
            [0, 1, 2, 3, 4, 11, 15, 20, 22, 24, 26, 28, 29, 32, 34, 38, 39, 41, 42, 43]
          else
            if i < 18 then
              [0, 1, 2, 3, 4, 11, 15, 20, 22, 24, 25, 28, 32, 34, 35, 38, 39, 41, 42, 43]
            else
              [0, 1, 2, 3, 11, 15, 20, 24, 25, 26, 28, 29, 32, 33, 34, 35, 38, 39, 42, 43]
        else
          if i < 20 then
            [0, 1, 2, 3, 4, 11, 15, 22, 24, 25, 26, 28, 32, 33, 34, 38, 39, 41, 42, 43]
          else
            if i < 21 then
              [5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 21, 23, 27, 29, 30, 36, 37, 40]
            else
              [0, 1, 2, 3, 4, 11, 15, 20, 22, 24, 25, 28, 29, 32, 33, 34, 36, 38, 41, 42]
  else
    if i < 33 then
      if i < 27 then
        if i < 24 then
          if i < 23 then
            [5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 19, 21, 23, 27, 31, 36, 39, 40, 43]
          else
            [0, 1, 2, 3, 4, 15, 20, 22, 24, 25, 26, 29, 32, 34, 35, 38, 39, 40, 41, 42]
        else
          if i < 25 then
            [5, 6, 7, 8, 9, 10, 14, 16, 17, 18, 19, 21, 23, 27, 28, 30, 31, 36, 37, 43]
          else
            if i < 26 then
              [5, 6, 7, 8, 10, 12, 13, 14, 17, 18, 19, 21, 23, 27, 30, 36, 37, 38, 40, 43]
            else
              [5, 6, 7, 8, 9, 10, 12, 13, 16, 18, 19, 23, 27, 30, 31, 35, 36, 37, 40, 43]
      else
        if i < 30 then
          if i < 28 then
            [0, 1, 2, 3, 4, 15, 20, 22, 24, 25, 26, 28, 29, 32, 33, 35, 37, 41, 42, 43]
          else
            if i < 29 then
              [5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 21, 24, 27, 30, 37, 40, 42]
            else
              [5, 6, 7, 8, 9, 10, 13, 14, 16, 18, 20, 21, 23, 27, 30, 31, 36, 37, 40, 43]
        else
          if i < 31 then
            [0, 1, 2, 3, 4, 11, 20, 24, 25, 26, 28, 29, 32, 34, 35, 37, 38, 39, 42, 43]
          else
            if i < 32 then
              [0, 1, 2, 4, 11, 15, 22, 24, 26, 29, 32, 33, 34, 35, 38, 39, 40, 41, 42, 43]
            else
              [5, 6, 8, 9, 12, 13, 14, 16, 17, 18, 19, 21, 23, 27, 30, 31, 39, 40, 41, 43]
    else
      if i < 38 then
        if i < 35 then
          if i < 34 then
            [5, 6, 7, 8, 9, 10, 12, 13, 14, 18, 19, 21, 27, 31, 36, 37, 40, 41, 42, 43]
          else
            [5, 6, 7, 9, 12, 13, 14, 16, 17, 18, 19, 21, 23, 30, 31, 37, 39, 40, 42, 43]
        else
          if i < 36 then
            [5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 23, 26, 27, 30, 31, 36, 37, 38, 42]
          else
            if i < 37 then
              [0, 1, 3, 4, 11, 15, 20, 21, 22, 24, 25, 26, 29, 33, 35, 38, 39, 40, 41, 43]
            else
              [0, 2, 3, 4, 11, 15, 20, 24, 25, 26, 27, 28, 29, 30, 33, 34, 35, 39, 40, 41]
      else
        if i < 41 then
          if i < 39 then
            [5, 7, 8, 9, 10, 12, 16, 17, 18, 19, 21, 23, 25, 30, 31, 35, 36, 40, 41, 43]
          else
            if i < 40 then
              [5, 6, 7, 8, 10, 12, 13, 16, 17, 18, 19, 22, 23, 30, 31, 32, 34, 36, 37, 42]
            else
              [1, 2, 3, 4, 11, 20, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 36, 37, 38, 42]
        else
          if i < 42 then
            [6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 19, 21, 23, 27, 31, 32, 33, 36, 37, 38]
          else
            if i < 43 then
              [8, 9, 10, 12, 14, 16, 17, 18, 19, 21, 23, 27, 28, 30, 31, 33, 34, 35, 39, 40]
            else
              [11, 13, 14, 16, 17, 18, 19, 22, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 38]

private def ce44r20Td (i : ℕ) : ℕ :=
  if i < 22 then
    if i < 11 then
      if i < 5 then
        if i < 2 then
          (if i < 1 then 3 else 4)
        else
          (if i < 3 then 5 else (if i < 4 then 6 else 7))
      else
        if i < 8 then
          (if i < 6 then 8 else (if i < 7 then 9 else 10))
        else
          (if i < 9 then 11 else (if i < 10 then 12 else 13))
    else
      if i < 16 then
        if i < 13 then
          (if i < 12 then 14 else 15)
        else
          (if i < 14 then 16 else (if i < 15 then 17 else 18))
      else
        if i < 19 then
          (if i < 17 then 19 else (if i < 18 then 20 else 21))
        else
          (if i < 20 then 22 else (if i < 21 then 23 else 24))
  else
    if i < 33 then
      if i < 27 then
        if i < 24 then
          (if i < 23 then 25 else 26)
        else
          (if i < 25 then 27 else (if i < 26 then 28 else 29))
      else
        if i < 30 then
          (if i < 28 then 30 else (if i < 29 then 31 else 32))
        else
          (if i < 31 then 33 else (if i < 32 then 34 else 35))
    else
      if i < 38 then
        if i < 35 then
          (if i < 34 then 36 else 38)
        else
          (if i < 36 then 40 else (if i < 37 then 41 else 45))
      else
        if i < 41 then
          (if i < 39 then 48 else (if i < 40 then 50 else 52))
        else
          (if i < 42 then 54 else (if i < 43 then 60 else 82))

private def ce44r20Parent (i : ℕ) : ℕ :=
  if i < 22 then
    if i < 11 then
      if i < 5 then
        if i < 2 then
          (if i < 1 then 0 else 5)
        else
          (if i < 3 then 5 else (if i < 4 then 5 else 5))
      else
        if i < 8 then
          (if i < 6 then 0 else (if i < 7 then 0 else 0))
        else
          (if i < 9 then 0 else (if i < 10 then 0 else 0))
    else
      if i < 16 then
        if i < 13 then
          (if i < 12 then 5 else 0)
        else
          (if i < 14 then 0 else (if i < 15 then 0 else 5))
      else
        if i < 19 then
          (if i < 17 then 0 else (if i < 18 then 0 else 0))
        else
          (if i < 20 then 0 else (if i < 21 then 5 else 0))
  else
    if i < 33 then
      if i < 27 then
        if i < 24 then
          (if i < 23 then 5 else 0)
        else
          (if i < 25 then 5 else (if i < 26 then 5 else 5))
      else
        if i < 30 then
          (if i < 28 then 0 else (if i < 29 then 5 else 5))
        else
          (if i < 31 then 0 else (if i < 32 then 0 else 5))
    else
      if i < 38 then
        if i < 35 then
          (if i < 34 then 5 else 5)
        else
          (if i < 36 then 5 else (if i < 37 then 0 else 0))
      else
        if i < 41 then
          (if i < 39 then 5 else (if i < 40 then 5 else 23))
        else
          (if i < 42 then 6 else (if i < 43 then 8 else 13))

private def ce44r20Dist (i : ℕ) : ℕ :=
  if i < 22 then
    if i < 11 then
      if i < 5 then
        if i < 2 then
          (if i < 1 then 0 else 2)
        else
          (if i < 3 then 2 else (if i < 4 then 2 else 2))
      else
        if i < 8 then
          (if i < 6 then 1 else (if i < 7 then 1 else 1))
        else
          (if i < 9 then 1 else (if i < 10 then 1 else 1))
    else
      if i < 16 then
        if i < 13 then
          (if i < 12 then 2 else 1)
        else
          (if i < 14 then 1 else (if i < 15 then 1 else 2))
      else
        if i < 19 then
          (if i < 17 then 1 else (if i < 18 then 1 else 1))
        else
          (if i < 20 then 1 else (if i < 21 then 2 else 1))
  else
    if i < 33 then
      if i < 27 then
        if i < 24 then
          (if i < 23 then 2 else 1)
        else
          (if i < 25 then 2 else (if i < 26 then 2 else 2))
      else
        if i < 30 then
          (if i < 28 then 1 else (if i < 29 then 2 else 2))
        else
          (if i < 31 then 1 else (if i < 32 then 1 else 2))
    else
      if i < 38 then
        if i < 35 then
          (if i < 34 then 2 else 2)
        else
          (if i < 36 then 2 else (if i < 37 then 1 else 1))
      else
        if i < 41 then
          (if i < 39 then 2 else (if i < 40 then 2 else 2))
        else
          (if i < 42 then 2 else (if i < 43 then 2 else 2))

private theorem ce44r20_check :
    checkMaskGraph 44 20 ce44r20Mask ce44r20Nbrs ce44r20Td ce44r20Parent ce44r20Dist = true := rfl

private theorem ce44r20_td_sum : sumFinAux ce44r20Td 44 = 1173 := rfl

/-- Connected 20-regular K₃-irregular graph on 44 vertices (|E| = 440, T = 391, T - |E| = -49). -/
def ce44r20Graph : SimpleGraph (Fin 44) where
  Adj u v := Nat.testBit (ce44r20Mask u.val) v.val = true
  symm := (maskSimpleGraph ce44r20Mask ce44r20Nbrs ce44r20Td ce44r20Parent ce44r20Dist ce44r20_check).symm
  loopless := (maskSimpleGraph ce44r20Mask ce44r20Nbrs ce44r20Td ce44r20Parent ce44r20Dist ce44r20_check).loopless

instance ce44r20Graph_decAdj : DecidableRel ce44r20Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (Nat.testBit (ce44r20Mask u.val) v.val = true))

private theorem ce44r20_props :
    ce44r20Graph.Connected ∧
    ce44r20Graph.IsRegularOfDegree 20 ∧
    (∀ v : Fin 44, triangleDegree ce44r20Graph v = ce44r20Td v.val) ∧
    IsK3Irregular ce44r20Graph ∧
    2 * ce44r20Graph.edgeFinset.card = 44 * 20 ∧
    3 * (ce44r20Graph.cliqueFinset 3).card = 1173 :=
  maskSimpleGraph_props (by omega : 0 < 44) ce44r20Graph ce44r20Mask ce44r20Nbrs ce44r20Td
    ce44r20Parent ce44r20Dist (fun _ _ => Iff.rfl) ce44r20_check ce44r20_td_sum

theorem ce44r20_connected : ce44r20Graph.Connected := ce44r20_props.1
theorem ce44r20_regular : ce44r20Graph.IsRegularOfDegree 20 := ce44r20_props.2.1
theorem ce44r20_triangleDegree (v : Fin 44) : triangleDegree ce44r20Graph v = ce44r20Td v.val :=
  ce44r20_props.2.2.1 v
theorem ce44r20_k3Irregular : IsK3Irregular ce44r20Graph := ce44r20_props.2.2.2.1
theorem ce44r20_card_edges : ce44r20Graph.edgeFinset.card = 440 := by
  have := ce44r20_props.2.2.2.2.1; omega
theorem ce44r20_card_triangles : (ce44r20Graph.cliqueFinset 3).card = 391 := by
  have := ce44r20_props.2.2.2.2.2; omega

theorem ce44r20_triangles_strict_lt_edges :
    (ce44r20Graph.cliqueFinset 3).card < ce44r20Graph.edgeFinset.card := by
  rw [ce44r20_card_triangles, ce44r20_card_edges]; omega


/-! ### Explicit witness `ce46r20`: n = 46, r = 20, |E| = 460, T(G) = 390 (T - |E| = -70, T/|E| = 0.8478) -/

private def ce46r20Mask (i : ℕ) : ℕ :=
  if i < 23 then
    if i < 11 then
      if i < 5 then
        if i < 2 then
          (if i < 1 then 79688097728 else 285846527936)
        else
          (if i < 3 then 354498895808 else (if i < 4 then 2278577135552 else 2544990937024))
      else
        if i < 8 then
          (if i < 6 then 2551424999360 else (if i < 7 then 9541038645311 else 10640013402175))
        else
          (if i < 9 then 6208144023615 else (if i < 10 then 6242235326527 else 37011649470527))
    else
      if i < 17 then
        if i < 14 then
          (if i < 12 then 22734104436799 else (if i < 13 then 49106276327487 else 20074774126528))
        else
          (if i < 15 then 63275372388415 else (if i < 16 then 66543844073535 else 59017182847039))
      else
        if i < 20 then
          (if i < 18 then 67676340232255 else (if i < 19 then 67793646002239 else 6951631282112))
        else
          (if i < 21 then 2585667293120 else (if i < 22 then 3103332474816 else 67264322740287))
  else
    if i < 34 then
      if i < 28 then
        if i < 25 then
          (if i < 24 then 15106777292847 else 34275721748511)
        else
          (if i < 26 then 21236679827392 else (if i < 27 then 63120755662907 else 34795445289015))
      else
        if i < 31 then
          (if i < 29 then 42133860179392 else (if i < 30 then 3661682368320 else 20695526725568))
        else
          (if i < 32 then 69464152866847 else (if i < 33 then 56360855379904 else 60908277080111))
    else
      if i < 40 then
        if i < 37 then
          (if i < 35 then 44335500610496 else (if i < 36 then 24466379202240 else 59117854523453))
        else
          (if i < 38 then 62133375410112 else (if i < 39 then 9480976212022 else 2681278554048))
      else
        if i < 43 then
          (if i < 41 then 35268925540224 else (if i < 42 then 44581680324664 else 44094714780416))
        else
          (if i < 44 then 59805503246528 else (if i < 45 then 9052973688832 else 16731385353216))

private def ce46r20Nbrs (i : ℕ) : List ℕ :=
  if i < 23 then
    if i < 11 then
      if i < 5 then
        if i < 2 then
          if i < 1 then
            [6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 22, 23, 24, 26, 27, 31, 33, 36]
          else
            [6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 22, 23, 24, 26, 27, 31, 33, 38]
        else
          if i < 3 then
            [6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 22, 23, 24, 27, 31, 33, 36, 38]
          else
            if i < 4 then
              [6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 22, 23, 24, 26, 31, 33, 36, 41]
            else
              [6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 22, 24, 26, 27, 31, 36, 38, 41]
      else
        if i < 8 then
          if i < 6 then
            [6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 22, 23, 26, 27, 33, 36, 38, 41]
          else
            if i < 7 then
              [0, 1, 2, 3, 4, 5, 13, 19, 20, 21, 25, 28, 29, 30, 32, 34, 35, 37, 39, 43]
            else
              [0, 1, 2, 3, 4, 5, 13, 19, 20, 21, 25, 28, 30, 32, 34, 35, 37, 39, 40, 43]
        else
          if i < 9 then
            [0, 1, 2, 3, 4, 5, 13, 19, 20, 21, 25, 28, 29, 30, 32, 34, 37, 39, 40, 42]
          else
            if i < 10 then
              [0, 1, 2, 3, 4, 5, 13, 19, 20, 21, 25, 29, 30, 32, 34, 35, 37, 39, 40, 42]
            else
              [0, 1, 2, 3, 4, 5, 13, 19, 20, 21, 25, 28, 29, 30, 32, 35, 37, 39, 40, 45]
    else
      if i < 17 then
        if i < 14 then
          if i < 12 then
            [0, 1, 2, 3, 4, 5, 13, 19, 20, 21, 25, 28, 29, 32, 34, 35, 37, 39, 42, 44]
          else
            if i < 13 then
              [0, 1, 2, 3, 4, 5, 13, 19, 21, 25, 28, 29, 30, 32, 35, 37, 39, 42, 43, 45]
            else
              [6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 22, 23, 24, 26, 33, 38, 41, 44]
        else
          if i < 15 then
            [0, 1, 2, 3, 4, 5, 13, 19, 20, 25, 28, 29, 30, 34, 35, 39, 40, 43, 44, 45]
          else
            if i < 16 then
              [0, 1, 2, 3, 4, 5, 13, 20, 21, 25, 28, 29, 30, 32, 34, 39, 42, 43, 44, 45]
            else
              [0, 1, 2, 3, 4, 5, 13, 19, 20, 21, 25, 32, 34, 35, 37, 39, 40, 42, 44, 45]
      else
        if i < 20 then
          if i < 18 then
            [0, 1, 2, 3, 4, 5, 13, 19, 20, 21, 29, 32, 34, 35, 39, 40, 42, 43, 44, 45]
          else
            if i < 19 then
              [0, 1, 2, 3, 4, 5, 13, 20, 21, 28, 29, 30, 35, 37, 39, 40, 42, 43, 44, 45]
            else
              [6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 23, 24, 26, 27, 31, 33, 36, 38, 41, 42]
        else
          if i < 21 then
            [6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 22, 23, 24, 26, 33, 35, 36, 38, 41]
          else
            if i < 22 then
              [6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 24, 26, 27, 31, 33, 36, 38, 39, 41]
            else
              [0, 1, 2, 3, 4, 5, 13, 20, 25, 28, 29, 32, 34, 35, 37, 40, 42, 43, 44, 45]
  else
    if i < 34 then
      if i < 28 then
        if i < 25 then
          if i < 24 then
            [0, 1, 2, 3, 5, 13, 19, 20, 25, 28, 30, 32, 34, 35, 36, 37, 39, 40, 42, 43]
          else
            [0, 1, 2, 3, 4, 13, 19, 20, 21, 28, 29, 30, 34, 35, 37, 40, 41, 42, 43, 44]
        else
          if i < 26 then
            [6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 22, 23, 26, 27, 31, 36, 38, 40, 41, 44]
          else
            if i < 27 then
              [0, 1, 3, 4, 5, 13, 19, 20, 21, 25, 28, 29, 30, 35, 37, 38, 40, 43, 44, 45]
            else
              [0, 1, 2, 4, 5, 19, 21, 25, 28, 29, 30, 32, 34, 37, 39, 40, 41, 42, 43, 44]
      else
        if i < 31 then
          if i < 29 then
            [6, 7, 8, 10, 11, 12, 14, 15, 18, 22, 23, 24, 26, 27, 33, 36, 38, 41, 42, 45]
          else
            if i < 30 then
              [6, 8, 9, 10, 11, 12, 14, 15, 17, 18, 22, 24, 26, 27, 31, 34, 36, 38, 40, 41]
            else
              [6, 7, 8, 9, 10, 12, 14, 15, 18, 23, 24, 26, 27, 31, 33, 36, 38, 39, 41, 44]
        else
          if i < 32 then
            [0, 1, 2, 3, 4, 19, 21, 25, 29, 30, 32, 34, 35, 37, 40, 41, 42, 43, 44, 45]
          else
            if i < 33 then
              [6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 22, 23, 27, 31, 33, 38, 40, 41, 44, 45]
            else
              [0, 1, 2, 3, 5, 13, 19, 20, 21, 28, 30, 32, 34, 37, 38, 40, 41, 42, 44, 45]
    else
      if i < 40 then
        if i < 37 then
          if i < 35 then
            [6, 7, 8, 9, 11, 14, 15, 16, 17, 22, 23, 24, 27, 29, 31, 33, 36, 38, 43, 45]
          else
            if i < 36 then
              [6, 7, 9, 10, 11, 12, 14, 16, 17, 18, 20, 22, 23, 24, 26, 31, 38, 41, 42, 44]
            else
              [0, 2, 3, 4, 5, 19, 20, 21, 23, 25, 28, 29, 30, 34, 38, 39, 40, 42, 44, 45]
        else
          if i < 38 then
            [6, 7, 8, 9, 10, 11, 12, 16, 18, 22, 23, 24, 26, 27, 31, 33, 39, 43, 44, 45]
          else
            if i < 39 then
              [1, 2, 4, 5, 13, 19, 20, 21, 25, 26, 28, 29, 30, 32, 33, 34, 35, 36, 39, 43]
            else
              [6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 21, 23, 27, 30, 36, 37, 38, 41]
      else
        if i < 43 then
          if i < 41 then
            [7, 8, 9, 10, 14, 16, 17, 18, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33, 36, 45]
          else
            if i < 42 then
              [3, 4, 5, 13, 19, 20, 21, 24, 25, 27, 28, 29, 30, 31, 32, 33, 35, 39, 43, 45]
            else
              [8, 9, 11, 12, 15, 16, 17, 18, 19, 22, 23, 24, 27, 28, 31, 33, 35, 36, 43, 45]
        else
          if i < 44 then
            [6, 7, 12, 14, 15, 17, 18, 22, 23, 24, 26, 27, 31, 34, 37, 38, 41, 42, 44, 45]
          else
            if i < 45 then
              [11, 13, 14, 15, 16, 17, 18, 22, 24, 25, 26, 27, 30, 31, 32, 33, 35, 36, 37, 43]
            else
              [10, 12, 14, 15, 16, 17, 18, 22, 26, 28, 31, 32, 33, 34, 36, 37, 40, 41, 42, 43]

private def ce46r20Td (i : ℕ) : ℕ :=
  if i < 23 then
    if i < 11 then
      if i < 5 then
        if i < 2 then
          (if i < 1 then 1 else 2)
        else
          (if i < 3 then 3 else (if i < 4 then 4 else 5))
      else
        if i < 8 then
          (if i < 6 then 6 else (if i < 7 then 7 else 8))
        else
          (if i < 9 then 9 else (if i < 10 then 10 else 11))
    else
      if i < 17 then
        if i < 14 then
          (if i < 12 then 12 else (if i < 13 then 13 else 14))
        else
          (if i < 15 then 15 else (if i < 16 then 16 else 17))
      else
        if i < 20 then
          (if i < 18 then 18 else (if i < 19 then 19 else 20))
        else
          (if i < 21 then 21 else (if i < 22 then 22 else 23))
  else
    if i < 34 then
      if i < 28 then
        if i < 25 then
          (if i < 24 then 24 else 25)
        else
          (if i < 26 then 26 else (if i < 27 then 27 else 28))
      else
        if i < 31 then
          (if i < 29 then 29 else (if i < 30 then 30 else 31))
        else
          (if i < 32 then 32 else (if i < 33 then 33 else 34))
    else
      if i < 40 then
        if i < 37 then
          (if i < 35 then 36 else (if i < 36 then 37 else 38))
        else
          (if i < 38 then 40 else (if i < 39 then 41 else 43))
      else
        if i < 43 then
          (if i < 41 then 47 else (if i < 42 then 49 else 54))
        else
          (if i < 44 then 56 else (if i < 45 then 64 else 70))

private def ce46r20Parent (i : ℕ) : ℕ :=
  if i < 23 then
    if i < 11 then
      if i < 5 then
        if i < 2 then
          (if i < 1 then 0 else 6)
        else
          (if i < 3 then 6 else (if i < 4 then 6 else 6))
      else
        if i < 8 then
          (if i < 6 then 6 else (if i < 7 then 0 else 0))
        else
          (if i < 9 then 0 else (if i < 10 then 0 else 0))
    else
      if i < 17 then
        if i < 14 then
          (if i < 12 then 0 else (if i < 13 then 0 else 6))
        else
          (if i < 15 then 0 else (if i < 16 then 0 else 0))
      else
        if i < 20 then
          (if i < 18 then 0 else (if i < 19 then 0 else 6))
        else
          (if i < 21 then 6 else (if i < 22 then 6 else 0))
  else
    if i < 34 then
      if i < 28 then
        if i < 25 then
          (if i < 24 then 0 else 0)
        else
          (if i < 26 then 6 else (if i < 27 then 0 else 0))
      else
        if i < 31 then
          (if i < 29 then 6 else (if i < 30 then 6 else 6))
        else
          (if i < 32 then 0 else (if i < 33 then 6 else 0))
    else
      if i < 40 then
        if i < 37 then
          (if i < 35 then 6 else (if i < 36 then 6 else 0))
        else
          (if i < 38 then 6 else (if i < 39 then 26 else 6))
      else
        if i < 43 then
          (if i < 41 then 7 else (if i < 42 then 24 else 8))
        else
          (if i < 44 then 6 else (if i < 45 then 11 else 10))

private def ce46r20Dist (i : ℕ) : ℕ :=
  if i < 23 then
    if i < 11 then
      if i < 5 then
        if i < 2 then
          (if i < 1 then 0 else 2)
        else
          (if i < 3 then 2 else (if i < 4 then 2 else 2))
      else
        if i < 8 then
          (if i < 6 then 2 else (if i < 7 then 1 else 1))
        else
          (if i < 9 then 1 else (if i < 10 then 1 else 1))
    else
      if i < 17 then
        if i < 14 then
          (if i < 12 then 1 else (if i < 13 then 1 else 2))
        else
          (if i < 15 then 1 else (if i < 16 then 1 else 1))
      else
        if i < 20 then
          (if i < 18 then 1 else (if i < 19 then 1 else 2))
        else
          (if i < 21 then 2 else (if i < 22 then 2 else 1))
  else
    if i < 34 then
      if i < 28 then
        if i < 25 then
          (if i < 24 then 1 else 1)
        else
          (if i < 26 then 2 else (if i < 27 then 1 else 1))
      else
        if i < 31 then
          (if i < 29 then 2 else (if i < 30 then 2 else 2))
        else
          (if i < 32 then 1 else (if i < 33 then 2 else 1))
    else
      if i < 40 then
        if i < 37 then
          (if i < 35 then 2 else (if i < 36 then 2 else 1))
        else
          (if i < 38 then 2 else (if i < 39 then 2 else 2))
      else
        if i < 43 then
          (if i < 41 then 2 else (if i < 42 then 2 else 2))
        else
          (if i < 44 then 2 else (if i < 45 then 2 else 2))

private theorem ce46r20_check :
    checkMaskGraph 46 20 ce46r20Mask ce46r20Nbrs ce46r20Td ce46r20Parent ce46r20Dist = true := rfl

private theorem ce46r20_td_sum : sumFinAux ce46r20Td 46 = 1170 := rfl

/-- Connected 20-regular K₃-irregular graph on 46 vertices (|E| = 460, T = 390, T - |E| = -70). -/
def ce46r20Graph : SimpleGraph (Fin 46) where
  Adj u v := Nat.testBit (ce46r20Mask u.val) v.val = true
  symm := (maskSimpleGraph ce46r20Mask ce46r20Nbrs ce46r20Td ce46r20Parent ce46r20Dist ce46r20_check).symm
  loopless := (maskSimpleGraph ce46r20Mask ce46r20Nbrs ce46r20Td ce46r20Parent ce46r20Dist ce46r20_check).loopless

instance ce46r20Graph_decAdj : DecidableRel ce46r20Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (Nat.testBit (ce46r20Mask u.val) v.val = true))

private theorem ce46r20_props :
    ce46r20Graph.Connected ∧
    ce46r20Graph.IsRegularOfDegree 20 ∧
    (∀ v : Fin 46, triangleDegree ce46r20Graph v = ce46r20Td v.val) ∧
    IsK3Irregular ce46r20Graph ∧
    2 * ce46r20Graph.edgeFinset.card = 46 * 20 ∧
    3 * (ce46r20Graph.cliqueFinset 3).card = 1170 :=
  maskSimpleGraph_props (by omega : 0 < 46) ce46r20Graph ce46r20Mask ce46r20Nbrs ce46r20Td
    ce46r20Parent ce46r20Dist (fun _ _ => Iff.rfl) ce46r20_check ce46r20_td_sum

theorem ce46r20_connected : ce46r20Graph.Connected := ce46r20_props.1
theorem ce46r20_regular : ce46r20Graph.IsRegularOfDegree 20 := ce46r20_props.2.1
theorem ce46r20_triangleDegree (v : Fin 46) : triangleDegree ce46r20Graph v = ce46r20Td v.val :=
  ce46r20_props.2.2.1 v
theorem ce46r20_k3Irregular : IsK3Irregular ce46r20Graph := ce46r20_props.2.2.2.1
theorem ce46r20_card_edges : ce46r20Graph.edgeFinset.card = 460 := by
  have := ce46r20_props.2.2.2.2.1; omega
theorem ce46r20_card_triangles : (ce46r20Graph.cliqueFinset 3).card = 390 := by
  have := ce46r20_props.2.2.2.2.2; omega

theorem ce46r20_triangles_strict_lt_edges :
    (ce46r20Graph.cliqueFinset 3).card < ce46r20Graph.edgeFinset.card := by
  rw [ce46r20_card_triangles, ce46r20_card_edges]; omega


/-! ### Explicit witness `ce48r20`: n = 48, r = 20, |E| = 480, T(G) = 412 (T - |E| = -68, T/|E| = 0.8583) -/

private def ce48r20Mask (i : ℕ) : ℕ :=
  if i < 24 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          (if i < 1 then 147840086936 else (if i < 2 then 156430021528 else 165019947928))
        else
          (if i < 4 then 3683270741095 else (if i < 5 then 7806439345255 else 8823665636248))
      else
        if i < 9 then
          (if i < 7 then 8959502365592 else (if i < 8 then 8351900191847 else 22924657118311))
        else
          (if i < 10 then 20725432536167 else (if i < 11 then 44128305185688 else 44144797201304))
    else
      if i < 18 then
        if i < 15 then
          (if i < 13 then 74567410993255 else (if i < 14 then 26154539632739 else 176086844486552))
        else
          (if i < 16 then 164690790141031 else (if i < 17 then 105718116299672 else 184874242978712))
      else
        if i < 21 then
          (if i < 19 then 233961968831591 else (if i < 20 then 114514198836120 else 219666438048871))
        else
          (if i < 22 then 236195620064359 else (if i < 23 then 102089493662823 else 180154618039367))
  else
    if i < 36 then
      if i < 30 then
        if i < 27 then
          (if i < 25 then 237226411836519 else (if i < 26 then 269999160364135 else 114925468136088))
        else
          (if i < 28 then 100983607215207 else (if i < 29 then 187072324350360 else 269726429955111))
      else
        if i < 33 then
          (if i < 31 then 138029512215591 else (if i < 32 then 224327784215448 else 61874405421848))
        else
          (if i < 34 then 174090124610661 else (if i < 35 then 38738793810022 else 273247041266584))
    else
      if i < 42 then
        if i < 39 then
          (if i < 37 then 132655079232408 else (if i < 38 then 273589685931079 else 54027097518856))
        else
          (if i < 40 then 140979347960704 else (if i < 41 then 242186420531352 else 277103130981016))
      else
        if i < 45 then
          (if i < 43 then 188028894355856 else (if i < 44 then 7953680305248 else 3828617618176))
        else
          (if i < 46 then 7135929519104 else (if i < 47 then 144280559357952 else 78798485110784))

private def ce48r20Nbrs (i : ℕ) : List ℕ :=
  if i < 24 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            [3, 4, 7, 8, 9, 12, 13, 15, 18, 20, 21, 22, 23, 24, 25, 27, 29, 30, 33, 37]
          else
            if i < 2 then
              [3, 4, 7, 8, 9, 12, 13, 15, 18, 20, 21, 22, 23, 24, 25, 27, 29, 30, 34, 37]
            else
              [3, 4, 7, 8, 9, 12, 15, 18, 20, 21, 22, 23, 24, 25, 27, 29, 30, 33, 34, 37]
        else
          if i < 4 then
            [0, 1, 2, 5, 6, 10, 11, 14, 16, 17, 19, 26, 28, 31, 32, 35, 36, 38, 40, 41]
          else
            if i < 5 then
              [0, 1, 2, 5, 6, 10, 11, 14, 16, 17, 19, 26, 28, 31, 32, 35, 36, 40, 41, 42]
            else
              [3, 4, 7, 8, 9, 12, 13, 15, 18, 20, 21, 22, 24, 25, 27, 29, 30, 33, 34, 43]
      else
        if i < 9 then
          if i < 7 then
            [3, 4, 7, 8, 9, 12, 13, 15, 18, 20, 21, 22, 23, 24, 25, 27, 33, 34, 37, 43]
          else
            if i < 8 then
              [0, 1, 2, 5, 6, 10, 11, 14, 16, 17, 19, 26, 28, 31, 35, 36, 39, 40, 41, 42]
            else
              [0, 1, 2, 5, 6, 10, 11, 14, 16, 17, 19, 28, 31, 32, 35, 36, 38, 39, 42, 44]
        else
          if i < 10 then
            [0, 1, 2, 5, 6, 10, 11, 14, 16, 17, 19, 26, 31, 32, 35, 36, 38, 39, 41, 44]
          else
            if i < 11 then
              [3, 4, 7, 8, 9, 15, 18, 20, 21, 22, 23, 24, 25, 27, 29, 30, 33, 37, 43, 45]
            else
              [3, 4, 7, 8, 9, 12, 13, 15, 18, 20, 21, 22, 23, 25, 30, 33, 34, 37, 43, 45]
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            [0, 1, 2, 5, 6, 11, 14, 16, 17, 19, 26, 28, 31, 32, 36, 38, 39, 40, 41, 46]
          else
            if i < 14 then
              [0, 1, 5, 6, 11, 14, 16, 17, 19, 26, 28, 31, 32, 35, 38, 39, 40, 41, 42, 44]
            else
              [3, 4, 7, 8, 9, 12, 13, 15, 20, 22, 23, 24, 27, 29, 30, 33, 34, 37, 45, 47]
        else
          if i < 16 then
            [0, 1, 2, 5, 6, 10, 11, 14, 16, 17, 19, 28, 32, 35, 38, 39, 40, 42, 44, 47]
          else
            if i < 17 then
              [3, 4, 7, 8, 9, 12, 13, 15, 18, 22, 23, 25, 27, 29, 30, 33, 34, 37, 45, 46]
            else
              [3, 4, 7, 8, 9, 12, 13, 15, 18, 20, 23, 24, 25, 29, 30, 34, 37, 43, 45, 47]
      else
        if i < 21 then
          if i < 19 then
            [0, 1, 2, 5, 6, 10, 11, 16, 17, 19, 26, 31, 32, 35, 38, 39, 42, 44, 46, 47]
          else
            if i < 20 then
              [3, 4, 7, 8, 9, 12, 13, 15, 18, 21, 25, 27, 29, 30, 33, 34, 37, 43, 45, 46]
            else
              [0, 1, 2, 5, 6, 10, 11, 14, 17, 26, 28, 32, 35, 38, 39, 40, 41, 42, 46, 47]
        else
          if i < 22 then
            [0, 1, 2, 5, 6, 10, 11, 19, 26, 28, 31, 32, 36, 38, 39, 41, 42, 44, 46, 47]
          else
            if i < 23 then
              [0, 1, 2, 5, 6, 10, 11, 14, 16, 28, 31, 32, 35, 36, 38, 39, 42, 43, 44, 46]
            else
              [0, 1, 2, 6, 10, 11, 14, 16, 17, 26, 31, 32, 35, 36, 38, 39, 40, 41, 45, 47]
  else
    if i < 36 then
      if i < 30 then
        if i < 27 then
          if i < 25 then
            [0, 1, 2, 5, 6, 10, 14, 17, 26, 28, 31, 32, 38, 39, 40, 41, 42, 44, 46, 47]
          else
            if i < 26 then
              [0, 1, 2, 5, 6, 10, 11, 16, 17, 19, 26, 28, 36, 39, 40, 42, 44, 45, 46, 47]
            else
              [3, 4, 7, 9, 12, 13, 18, 20, 21, 23, 24, 25, 27, 29, 33, 34, 39, 43, 45, 46]
        else
          if i < 28 then
            [0, 1, 2, 5, 6, 10, 14, 16, 19, 26, 28, 35, 36, 38, 39, 40, 41, 43, 44, 46]
          else
            if i < 29 then
              [3, 4, 7, 8, 12, 13, 15, 20, 21, 22, 24, 25, 27, 29, 34, 37, 41, 43, 45, 47]
            else
              [0, 1, 2, 5, 10, 14, 16, 17, 19, 26, 28, 31, 36, 38, 40, 42, 44, 45, 46, 47]
      else
        if i < 33 then
          if i < 31 then
            [0, 1, 2, 5, 10, 11, 14, 16, 17, 19, 31, 32, 35, 39, 40, 42, 43, 44, 45, 46]
          else
            if i < 32 then
              [3, 4, 7, 8, 9, 12, 13, 18, 21, 22, 23, 24, 29, 30, 33, 34, 42, 43, 46, 47]
            else
              [3, 4, 8, 9, 12, 13, 15, 18, 20, 21, 22, 23, 24, 30, 33, 34, 38, 43, 44, 45]
        else
          if i < 34 then
            [0, 2, 5, 6, 10, 11, 14, 16, 19, 26, 31, 32, 34, 36, 38, 41, 42, 43, 44, 47]
          else
            if i < 35 then
              [1, 2, 5, 6, 11, 14, 16, 17, 19, 26, 28, 31, 32, 33, 35, 36, 37, 40, 41, 45]
            else
              [3, 4, 7, 8, 9, 13, 15, 18, 20, 22, 23, 27, 30, 34, 39, 43, 44, 45, 46, 47]
    else
      if i < 42 then
        if i < 39 then
          if i < 37 then
            [3, 4, 7, 8, 9, 12, 21, 22, 23, 25, 27, 29, 33, 34, 37, 39, 43, 44, 45, 46]
          else
            if i < 38 then
              [0, 1, 2, 6, 10, 11, 14, 16, 17, 19, 28, 34, 36, 38, 39, 43, 44, 45, 46, 47]
            else
              [3, 8, 9, 12, 13, 15, 18, 20, 21, 22, 23, 24, 27, 29, 32, 33, 37, 40, 44, 45]
        else
          if i < 40 then
            [7, 8, 9, 12, 13, 15, 18, 20, 21, 22, 23, 24, 25, 26, 27, 30, 35, 36, 37, 47]
          else
            if i < 41 then
              [3, 4, 7, 12, 13, 15, 20, 23, 24, 25, 27, 29, 30, 34, 38, 42, 43, 44, 46, 47]
            else
              [3, 4, 7, 9, 12, 13, 20, 21, 23, 24, 27, 28, 33, 34, 42, 43, 44, 45, 46, 47]
      else
        if i < 45 then
          if i < 43 then
            [4, 7, 8, 13, 15, 18, 20, 21, 22, 24, 25, 29, 30, 31, 33, 40, 41, 43, 45, 47]
          else
            if i < 44 then
              [5, 6, 10, 11, 17, 19, 22, 26, 27, 28, 30, 31, 32, 33, 35, 36, 37, 40, 41, 42]
            else
              [8, 9, 13, 15, 18, 21, 22, 24, 25, 27, 29, 30, 32, 33, 35, 36, 37, 38, 40, 41]
        else
          if i < 46 then
            [10, 11, 14, 16, 17, 19, 23, 25, 26, 28, 29, 30, 32, 34, 35, 36, 37, 38, 41, 42]
          else
            if i < 47 then
              [12, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 35, 36, 37, 40, 41, 47]
            else
              [14, 15, 17, 18, 20, 21, 23, 24, 25, 28, 29, 31, 33, 35, 37, 39, 40, 41, 42, 46]

private def ce48r20Td (i : ℕ) : ℕ :=
  if i < 24 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          (if i < 1 then 0 else (if i < 2 then 1 else 2))
        else
          (if i < 4 then 3 else (if i < 5 then 4 else 5))
      else
        if i < 9 then
          (if i < 7 then 6 else (if i < 8 then 7 else 8))
        else
          (if i < 10 then 9 else (if i < 11 then 10 else 11))
    else
      if i < 18 then
        if i < 15 then
          (if i < 13 then 12 else (if i < 14 then 13 else 14))
        else
          (if i < 16 then 15 else (if i < 17 then 16 else 17))
      else
        if i < 21 then
          (if i < 19 then 18 else (if i < 20 then 19 else 20))
        else
          (if i < 22 then 21 else (if i < 23 then 22 else 23))
  else
    if i < 36 then
      if i < 30 then
        if i < 27 then
          (if i < 25 then 24 else (if i < 26 then 25 else 26))
        else
          (if i < 28 then 27 else (if i < 29 then 28 else 29))
      else
        if i < 33 then
          (if i < 31 then 30 else (if i < 32 then 31 else 32))
        else
          (if i < 34 then 34 else (if i < 35 then 35 else 36))
    else
      if i < 42 then
        if i < 39 then
          (if i < 37 then 37 else (if i < 38 then 38 else 40))
        else
          (if i < 40 then 41 else (if i < 41 then 44 else 45))
      else
        if i < 45 then
          (if i < 43 then 48 else (if i < 44 then 52 else 54))
        else
          (if i < 46 then 63 else (if i < 47 then 66 else 75))

private def ce48r20Parent (i : ℕ) : ℕ :=
  if i < 24 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          (if i < 1 then 0 else (if i < 2 then 3 else 3))
        else
          (if i < 4 then 0 else (if i < 5 then 0 else 3))
      else
        if i < 9 then
          (if i < 7 then 3 else (if i < 8 then 0 else 0))
        else
          (if i < 10 then 0 else (if i < 11 then 3 else 3))
    else
      if i < 18 then
        if i < 15 then
          (if i < 13 then 0 else (if i < 14 then 0 else 3))
        else
          (if i < 16 then 0 else (if i < 17 then 3 else 3))
      else
        if i < 21 then
          (if i < 19 then 0 else (if i < 20 then 3 else 0))
        else
          (if i < 22 then 0 else (if i < 23 then 0 else 0))
  else
    if i < 36 then
      if i < 30 then
        if i < 27 then
          (if i < 25 then 0 else (if i < 26 then 0 else 3))
        else
          (if i < 28 then 0 else (if i < 29 then 3 else 0))
      else
        if i < 33 then
          (if i < 31 then 0 else (if i < 32 then 3 else 3))
        else
          (if i < 34 then 0 else (if i < 35 then 33 else 3))
    else
      if i < 42 then
        if i < 39 then
          (if i < 37 then 3 else (if i < 38 then 0 else 3))
        else
          (if i < 40 then 7 else (if i < 41 then 3 else 3))
      else
        if i < 45 then
          (if i < 43 then 4 else (if i < 44 then 22 else 8))
        else
          (if i < 46 then 23 else (if i < 47 then 12 else 15))

private def ce48r20Dist (i : ℕ) : ℕ :=
  if i < 24 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          (if i < 1 then 0 else (if i < 2 then 2 else 2))
        else
          (if i < 4 then 1 else (if i < 5 then 1 else 2))
      else
        if i < 9 then
          (if i < 7 then 2 else (if i < 8 then 1 else 1))
        else
          (if i < 10 then 1 else (if i < 11 then 2 else 2))
    else
      if i < 18 then
        if i < 15 then
          (if i < 13 then 1 else (if i < 14 then 1 else 2))
        else
          (if i < 16 then 1 else (if i < 17 then 2 else 2))
      else
        if i < 21 then
          (if i < 19 then 1 else (if i < 20 then 2 else 1))
        else
          (if i < 22 then 1 else (if i < 23 then 1 else 1))
  else
    if i < 36 then
      if i < 30 then
        if i < 27 then
          (if i < 25 then 1 else (if i < 26 then 1 else 2))
        else
          (if i < 28 then 1 else (if i < 29 then 2 else 1))
      else
        if i < 33 then
          (if i < 31 then 1 else (if i < 32 then 2 else 2))
        else
          (if i < 34 then 1 else (if i < 35 then 2 else 2))
    else
      if i < 42 then
        if i < 39 then
          (if i < 37 then 2 else (if i < 38 then 1 else 2))
        else
          (if i < 40 then 2 else (if i < 41 then 2 else 2))
      else
        if i < 45 then
          (if i < 43 then 2 else (if i < 44 then 2 else 2))
        else
          (if i < 46 then 2 else (if i < 47 then 2 else 2))

private theorem ce48r20_check :
    checkMaskGraph 48 20 ce48r20Mask ce48r20Nbrs ce48r20Td ce48r20Parent ce48r20Dist = true := rfl

private theorem ce48r20_td_sum : sumFinAux ce48r20Td 48 = 1236 := rfl

/-- Connected 20-regular K₃-irregular graph on 48 vertices (|E| = 480, T = 412, T - |E| = -68). -/
def ce48r20Graph : SimpleGraph (Fin 48) where
  Adj u v := Nat.testBit (ce48r20Mask u.val) v.val = true
  symm := (maskSimpleGraph ce48r20Mask ce48r20Nbrs ce48r20Td ce48r20Parent ce48r20Dist ce48r20_check).symm
  loopless := (maskSimpleGraph ce48r20Mask ce48r20Nbrs ce48r20Td ce48r20Parent ce48r20Dist ce48r20_check).loopless

instance ce48r20Graph_decAdj : DecidableRel ce48r20Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (Nat.testBit (ce48r20Mask u.val) v.val = true))

private theorem ce48r20_props :
    ce48r20Graph.Connected ∧
    ce48r20Graph.IsRegularOfDegree 20 ∧
    (∀ v : Fin 48, triangleDegree ce48r20Graph v = ce48r20Td v.val) ∧
    IsK3Irregular ce48r20Graph ∧
    2 * ce48r20Graph.edgeFinset.card = 48 * 20 ∧
    3 * (ce48r20Graph.cliqueFinset 3).card = 1236 :=
  maskSimpleGraph_props (by omega : 0 < 48) ce48r20Graph ce48r20Mask ce48r20Nbrs ce48r20Td
    ce48r20Parent ce48r20Dist (fun _ _ => Iff.rfl) ce48r20_check ce48r20_td_sum

theorem ce48r20_connected : ce48r20Graph.Connected := ce48r20_props.1
theorem ce48r20_regular : ce48r20Graph.IsRegularOfDegree 20 := ce48r20_props.2.1
theorem ce48r20_triangleDegree (v : Fin 48) : triangleDegree ce48r20Graph v = ce48r20Td v.val :=
  ce48r20_props.2.2.1 v
theorem ce48r20_k3Irregular : IsK3Irregular ce48r20Graph := ce48r20_props.2.2.2.1
theorem ce48r20_card_edges : ce48r20Graph.edgeFinset.card = 480 := by
  have := ce48r20_props.2.2.2.2.1; omega
theorem ce48r20_card_triangles : (ce48r20Graph.cliqueFinset 3).card = 412 := by
  have := ce48r20_props.2.2.2.2.2; omega

/-- Vertex `0` of `ce48r20Graph` is triangle-free (`triangleDegree = 0`). -/
theorem ce48r20_has_triangle_free_vertex :
    ∃ v : Fin 48, triangleDegree ce48r20Graph v = 0 :=
  ⟨⟨0, by omega⟩, by rw [ce48r20_triangleDegree]; rfl⟩

theorem ce48r20_triangles_strict_lt_edges :
    (ce48r20Graph.cliqueFinset 3).card < ce48r20Graph.edgeFinset.card := by
  rw [ce48r20_card_triangles, ce48r20_card_edges]; omega


/-! ### Explicit witness `ce50r22`: n = 50, r = 22, |E| = 550, T(G) = 498 (T - |E| = -52, T/|E| = 0.9055) -/

private def ce50r22Mask (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          (if i < 1 then 46630043520 else (if i < 2 then 17604456349568 else 281513016819584))
        else
          (if i < 4 then 281487247015808 else (if i < 5 then 299105068646272 else 299079432011648))
      else
        if i < 9 then
          (if i < 7 then 299113787555712 else (if i < 8 then 86814788550783 else 83516253667455))
        else
          (if i < 10 then 87914291789951 else (if i < 11 then 184121567608959 else 250624841220223))
    else
      if i < 18 then
        if i < 15 then
          (if i < 13 then 191267856318591 else (if i < 14 then 263556450877567 else 261632842268799))
        else
          (if i < 16 then 615112945827967 else (if i < 17 then 720666062094463 else 17913425543040))
      else
        if i < 21 then
          (if i < 19 then 813523252936831 else (if i < 20 then 820184682201215 else 756279930912799))
        else
          if i < 23 then
            (if i < 22 then 299115923242880 else 826579947225151)
          else
            (if i < 24 then 299180360596864 else 500780914311295)
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          (if i < 26 then 962434066153599 else (if i < 27 then 567394495233920 else 544074119643247))
        else
          (if i < 29 then 615474796691583 else (if i < 30 then 582786719010688 else 788028060729471))
      else
        if i < 34 then
          (if i < 32 then 834413965475967 else (if i < 33 then 862063714213760 else 1104945376002155))
        else
          (if i < 35 then 440942202746752 else (if i < 36 then 703365933826133 else 615770729611136))
    else
      if i < 43 then
        if i < 40 then
          (if i < 38 then 863437694304128 else (if i < 39 then 140886123995008 else 899447091133312))
        else
          (if i < 41 then 369625210420992 else (if i < 42 then 862604374683520 else 448647406941824))
      else
        if i < 46 then
          (if i < 44 then 690537767760768 else (if i < 45 then 474703955361906 else 378896014703616))
        else
          if i < 48 then
            (if i < 47 then 1030288755682176 else 937087932922880)
          else
            (if i < 49 then 272296826634364 else 222908641017856)

private def ce50r22Nbrs (i : ℕ) : List ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 24, 25, 27, 28, 30, 31, 33, 35]
          else
            if i < 2 then
              [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 24, 25, 27, 28, 30, 31, 33, 44]
            else
              [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 24, 25, 27, 28, 30, 31, 35, 48]
        else
          if i < 4 then
            [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 24, 25, 27, 28, 30, 31, 33, 48]
          else
            if i < 5 then
              [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 24, 25, 28, 30, 31, 35, 44, 48]
            else
              [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 24, 25, 27, 28, 30, 31, 33, 44, 48]
      else
        if i < 9 then
          if i < 7 then
            [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 24, 25, 27, 28, 30, 31, 33, 35, 44, 48]
          else
            if i < 8 then
              [0, 1, 2, 3, 4, 5, 6, 17, 21, 23, 26, 29, 32, 34, 36, 37, 38, 39, 41, 42, 43, 46]
            else
              [0, 1, 2, 3, 4, 5, 6, 17, 21, 23, 26, 29, 32, 34, 36, 37, 38, 39, 40, 41, 43, 46]
        else
          if i < 10 then
            [0, 1, 2, 3, 4, 5, 6, 17, 21, 26, 29, 32, 34, 36, 37, 38, 39, 40, 41, 42, 43, 46]
          else
            if i < 11 then
              [0, 1, 2, 3, 4, 5, 6, 17, 21, 23, 26, 29, 32, 34, 36, 37, 38, 40, 41, 42, 45, 47]
            else
              [0, 1, 2, 3, 4, 5, 6, 17, 21, 23, 26, 29, 32, 36, 37, 38, 39, 40, 41, 45, 46, 47]
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            [0, 1, 2, 3, 4, 5, 6, 17, 21, 23, 26, 32, 34, 36, 37, 38, 39, 40, 42, 43, 45, 47]
          else
            if i < 14 then
              [0, 1, 2, 3, 4, 5, 6, 17, 21, 23, 26, 34, 36, 37, 39, 40, 41, 42, 43, 45, 46, 47]
            else
              [0, 1, 2, 3, 4, 5, 6, 21, 23, 26, 29, 34, 36, 37, 38, 39, 40, 42, 43, 45, 46, 47]
        else
          if i < 16 then
            [0, 1, 2, 3, 4, 5, 6, 17, 21, 23, 26, 29, 32, 36, 37, 38, 40, 41, 42, 43, 45, 49]
          else
            if i < 17 then
              [0, 1, 2, 3, 4, 5, 6, 17, 21, 23, 26, 29, 32, 36, 37, 38, 40, 41, 42, 43, 47, 49]
            else
              [7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 22, 24, 25, 27, 30, 31, 33, 35, 38, 44]
      else
        if i < 21 then
          if i < 19 then
            [0, 1, 2, 3, 4, 5, 6, 17, 23, 26, 29, 32, 34, 37, 38, 39, 40, 41, 45, 46, 47, 49]
          else
            if i < 20 then
              [0, 1, 2, 3, 4, 5, 6, 17, 21, 23, 29, 34, 36, 37, 38, 39, 40, 43, 45, 46, 47, 49]
            else
              [0, 1, 2, 3, 4, 17, 21, 23, 26, 29, 32, 34, 36, 38, 39, 40, 41, 42, 43, 45, 47, 49]
        else
          if i < 23 then
            if i < 22 then
              [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 22, 25, 27, 28, 30, 32, 33, 35, 44, 48]
            else
              [0, 1, 2, 3, 4, 5, 17, 21, 26, 29, 32, 34, 38, 39, 40, 41, 42, 43, 45, 46, 47, 49]
          else
            if i < 24 then
              [7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 24, 25, 27, 28, 30, 33, 35, 36, 44, 48]
            else
              [0, 1, 2, 3, 4, 5, 6, 17, 23, 26, 29, 32, 34, 36, 37, 38, 40, 41, 42, 46, 47, 48]
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            [0, 1, 2, 3, 4, 5, 6, 17, 21, 23, 26, 29, 34, 36, 38, 40, 41, 43, 45, 46, 48, 49]
          else
            if i < 27 then
              [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 25, 28, 30, 31, 33, 35, 42, 49]
            else
              [0, 1, 2, 3, 5, 6, 17, 21, 23, 29, 32, 34, 36, 38, 39, 41, 42, 43, 45, 46, 47, 48]
        else
          if i < 29 then
            [0, 1, 2, 3, 4, 5, 6, 21, 23, 26, 29, 30, 32, 34, 38, 39, 40, 41, 42, 43, 45, 49]
          else
            if i < 30 then
              [7, 8, 9, 10, 11, 14, 15, 16, 18, 19, 20, 22, 24, 25, 27, 28, 31, 33, 35, 41, 44, 49]
            else
              [0, 1, 2, 3, 4, 5, 6, 17, 21, 23, 26, 28, 32, 34, 36, 37, 39, 42, 43, 46, 47, 49]
      else
        if i < 34 then
          if i < 32 then
            [0, 1, 2, 3, 4, 5, 6, 17, 26, 29, 32, 34, 37, 38, 39, 41, 42, 44, 45, 46, 47, 49]
          else
            if i < 33 then
              [7, 8, 9, 10, 11, 12, 15, 16, 18, 20, 21, 22, 24, 27, 28, 30, 31, 33, 35, 44, 48, 49]
            else
              [0, 1, 3, 5, 6, 17, 21, 23, 26, 29, 32, 36, 37, 38, 39, 42, 43, 45, 46, 47, 48, 49]
        else
          if i < 35 then
            [7, 8, 9, 10, 12, 13, 14, 18, 19, 20, 22, 24, 25, 27, 28, 30, 31, 35, 40, 44, 47, 48]
          else
            if i < 36 then
              [0, 2, 4, 6, 17, 21, 23, 26, 29, 32, 34, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 49]
            else
              [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 23, 24, 25, 27, 30, 33, 35, 44, 45, 49]
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 24, 30, 31, 33, 35, 38, 40, 44, 48, 49]
          else
            if i < 39 then
              [7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 27, 28, 31, 33, 37, 47]
            else
              [7, 8, 9, 11, 12, 13, 14, 18, 19, 20, 22, 27, 28, 30, 31, 33, 35, 41, 44, 45, 48, 49]
        else
          if i < 41 then
            [8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 24, 25, 28, 34, 35, 37, 44, 46, 48]
          else
            if i < 42 then
              [7, 8, 9, 10, 11, 13, 15, 16, 18, 20, 22, 24, 25, 27, 28, 29, 31, 35, 39, 44, 48, 49]
            else
              [7, 9, 10, 12, 13, 14, 15, 16, 20, 22, 24, 26, 27, 28, 30, 31, 33, 35, 43, 44, 47, 48]
      else
        if i < 46 then
          if i < 44 then
            [7, 8, 9, 12, 13, 14, 15, 16, 19, 20, 22, 25, 27, 28, 30, 33, 35, 42, 44, 45, 46, 49]
          else
            if i < 45 then
              [1, 4, 5, 6, 17, 21, 23, 29, 31, 32, 34, 35, 36, 37, 39, 40, 41, 42, 43, 45, 47, 48]
            else
              [10, 11, 12, 13, 14, 15, 18, 19, 20, 22, 25, 27, 28, 31, 33, 35, 36, 39, 43, 44, 46, 48]
        else
          if i < 48 then
            if i < 47 then
              [7, 8, 9, 11, 13, 14, 18, 19, 22, 24, 25, 27, 30, 31, 33, 35, 40, 43, 45, 47, 48, 49]
            else
              [10, 11, 12, 13, 14, 16, 18, 19, 20, 22, 24, 27, 30, 31, 33, 34, 38, 42, 44, 46, 48, 49]
          else
            if i < 49 then
              [2, 3, 4, 5, 6, 21, 23, 24, 25, 27, 32, 33, 34, 37, 39, 40, 41, 42, 44, 45, 46, 47]
            else
              [15, 16, 18, 19, 20, 22, 25, 26, 28, 29, 30, 31, 32, 33, 35, 36, 37, 39, 41, 43, 46, 47]

private def ce50r22Td (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          (if i < 1 then 1 else (if i < 2 then 2 else 4))
        else
          (if i < 4 then 5 else (if i < 5 then 6 else 7))
      else
        if i < 9 then
          (if i < 7 then 8 else (if i < 8 then 9 else 10))
        else
          (if i < 10 then 11 else (if i < 11 then 12 else 13))
    else
      if i < 18 then
        if i < 15 then
          (if i < 13 then 14 else (if i < 14 then 15 else 16))
        else
          (if i < 16 then 17 else (if i < 17 then 18 else 19))
      else
        if i < 21 then
          (if i < 19 then 20 else (if i < 20 then 21 else 22))
        else
          (if i < 23 then (if i < 22 then 23 else 24) else (if i < 24 then 25 else 26))
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          (if i < 26 then 27 else (if i < 27 then 28 else 29))
        else
          (if i < 29 then 30 else (if i < 30 then 31 else 32))
      else
        if i < 34 then
          (if i < 32 then 33 else (if i < 33 then 34 else 35))
        else
          (if i < 35 then 37 else (if i < 36 then 39 else 40))
    else
      if i < 43 then
        if i < 40 then
          (if i < 38 then 42 else (if i < 39 then 44 else 45))
        else
          (if i < 41 then 47 else (if i < 42 then 48 else 52))
      else
        if i < 46 then
          (if i < 44 then 54 else (if i < 45 then 56 else 60))
        else
          (if i < 48 then (if i < 47 then 63 else 67) else (if i < 49 then 76 else 97))

private def ce50r22Parent (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          (if i < 1 then 0 else (if i < 2 then 7 else 7))
        else
          (if i < 4 then 7 else (if i < 5 then 7 else 7))
      else
        if i < 9 then
          (if i < 7 then 7 else (if i < 8 then 0 else 0))
        else
          (if i < 10 then 0 else (if i < 11 then 0 else 0))
    else
      if i < 18 then
        if i < 15 then
          (if i < 13 then 0 else (if i < 14 then 0 else 0))
        else
          (if i < 16 then 0 else (if i < 17 then 0 else 7))
      else
        if i < 21 then
          (if i < 19 then 0 else (if i < 20 then 0 else 0))
        else
          (if i < 23 then (if i < 22 then 7 else 0) else (if i < 24 then 7 else 0))
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          (if i < 26 then 0 else (if i < 27 then 7 else 0))
        else
          (if i < 29 then 0 else (if i < 30 then 7 else 0))
      else
        if i < 34 then
          (if i < 32 then 0 else (if i < 33 then 7 else 0))
        else
          (if i < 35 then 7 else (if i < 36 then 0 else 7))
    else
      if i < 43 then
        if i < 40 then
          (if i < 38 then 7 else (if i < 39 then 7 else 7))
        else
          (if i < 41 then 8 else (if i < 42 then 7 else 7))
      else
        if i < 46 then
          (if i < 44 then 7 else (if i < 45 then 31 else 10))
        else
          (if i < 48 then (if i < 47 then 7 else 10) else (if i < 49 then 24 else 15))

private def ce50r22Dist (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          (if i < 1 then 0 else (if i < 2 then 2 else 2))
        else
          (if i < 4 then 2 else (if i < 5 then 2 else 2))
      else
        if i < 9 then
          (if i < 7 then 2 else (if i < 8 then 1 else 1))
        else
          (if i < 10 then 1 else (if i < 11 then 1 else 1))
    else
      if i < 18 then
        if i < 15 then
          (if i < 13 then 1 else (if i < 14 then 1 else 1))
        else
          (if i < 16 then 1 else (if i < 17 then 1 else 2))
      else
        if i < 21 then
          (if i < 19 then 1 else (if i < 20 then 1 else 1))
        else
          (if i < 23 then (if i < 22 then 2 else 1) else (if i < 24 then 2 else 1))
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          (if i < 26 then 1 else (if i < 27 then 2 else 1))
        else
          (if i < 29 then 1 else (if i < 30 then 2 else 1))
      else
        if i < 34 then
          (if i < 32 then 1 else (if i < 33 then 2 else 1))
        else
          (if i < 35 then 2 else (if i < 36 then 1 else 2))
    else
      if i < 43 then
        if i < 40 then
          (if i < 38 then 2 else (if i < 39 then 2 else 2))
        else
          (if i < 41 then 2 else (if i < 42 then 2 else 2))
      else
        if i < 46 then
          (if i < 44 then 2 else (if i < 45 then 2 else 2))
        else
          (if i < 48 then (if i < 47 then 2 else 2) else (if i < 49 then 2 else 2))

private theorem ce50r22_check :
    checkMaskGraph 50 22 ce50r22Mask ce50r22Nbrs ce50r22Td ce50r22Parent ce50r22Dist = true := rfl

private theorem ce50r22_td_sum : sumFinAux ce50r22Td 50 = 1494 := rfl

/-- Connected 22-regular K₃-irregular graph on 50 vertices (|E| = 550, T = 498, T - |E| = -52). -/
def ce50r22Graph : SimpleGraph (Fin 50) where
  Adj u v := Nat.testBit (ce50r22Mask u.val) v.val = true
  symm := (maskSimpleGraph ce50r22Mask ce50r22Nbrs ce50r22Td ce50r22Parent ce50r22Dist ce50r22_check).symm
  loopless := (maskSimpleGraph ce50r22Mask ce50r22Nbrs ce50r22Td ce50r22Parent ce50r22Dist ce50r22_check).loopless

instance ce50r22Graph_decAdj : DecidableRel ce50r22Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (Nat.testBit (ce50r22Mask u.val) v.val = true))

private theorem ce50r22_props :
    ce50r22Graph.Connected ∧
    ce50r22Graph.IsRegularOfDegree 22 ∧
    (∀ v : Fin 50, triangleDegree ce50r22Graph v = ce50r22Td v.val) ∧
    IsK3Irregular ce50r22Graph ∧
    2 * ce50r22Graph.edgeFinset.card = 50 * 22 ∧
    3 * (ce50r22Graph.cliqueFinset 3).card = 1494 :=
  maskSimpleGraph_props (by omega : 0 < 50) ce50r22Graph ce50r22Mask ce50r22Nbrs ce50r22Td
    ce50r22Parent ce50r22Dist (fun _ _ => Iff.rfl) ce50r22_check ce50r22_td_sum

theorem ce50r22_connected : ce50r22Graph.Connected := ce50r22_props.1
theorem ce50r22_regular : ce50r22Graph.IsRegularOfDegree 22 := ce50r22_props.2.1
theorem ce50r22_triangleDegree (v : Fin 50) : triangleDegree ce50r22Graph v = ce50r22Td v.val :=
  ce50r22_props.2.2.1 v
theorem ce50r22_k3Irregular : IsK3Irregular ce50r22Graph := ce50r22_props.2.2.2.1
theorem ce50r22_card_edges : ce50r22Graph.edgeFinset.card = 550 := by
  have := ce50r22_props.2.2.2.2.1; omega
theorem ce50r22_card_triangles : (ce50r22Graph.cliqueFinset 3).card = 498 := by
  have := ce50r22_props.2.2.2.2.2; omega

theorem ce50r22_triangles_strict_lt_edges :
    (ce50r22Graph.cliqueFinset 3).card < ce50r22Graph.edgeFinset.card := by
  rw [ce50r22_card_triangles, ce50r22_card_edges]; omega

/-! ### Main Packaged Theorems -/

/-- Shorthand stating that there exists a connected `r`-regular `K₃`-irregular graph on `Fin n`
with exactly `E` edges and `T` triangles. -/
def HasConnectedWitness (n r E T : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    G.Connected ∧ G.IsRegularOfDegree r ∧ IsK3Irregular G ∧
    G.edgeFinset.card = E ∧ (G.cliqueFinset 3).card = T

/-- **Counterexample at `(n, r) = (24, 9)` (Question 2 of `arXiv:2507.18776v2`, Section 8):**
There exists a connected `9`-regular `K₃`-irregular graph on `24` vertices with `108` edges,
`100` triangles (`100 < 108`), and consecutive `K₃`-degrees `1, 2, …, 24`. -/
theorem counterexample_24_9 :
    ∃ (G : SimpleGraph (Fin 24)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree 9 ∧ IsK3Irregular G ∧
      G.edgeFinset.card = 108 ∧ (G.cliqueFinset 3).card = 100 ∧
      (G.cliqueFinset 3).card < G.edgeFinset.card ∧
      (∀ v : Fin 24, triangleDegree G v = v.val + 1) :=
  ⟨ce24r9Graph, ce24r9Graph_decAdj, ce24r9_connected, ce24r9_regular, ce24r9_k3Irregular,
   ce24r9_card_edges, ce24r9_card_triangles, ce24r9_triangles_strict_lt_edges,
   ce24r9_triangleDegree_eq_add⟩

/-- Negative answer to Question 2 (`∀ nontrivial connected regular K₃-irregular G, T(G) > |E(G)|`),
explicitly restricted to nontrivial graphs (`2 ≤ n`). -/
theorem not_always_triangles_gt_edges :
    ¬ (∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        2 ≤ n → G.Connected → G.IsRegularOfDegree r → IsK3Irregular G →
        G.edgeFinset.card < (G.cliqueFinset 3).card) := by
  intro hall
  have h := hall 24 9 ce24r9Graph (by omega) ce24r9_connected ce24r9_regular ce24r9_k3Irregular
  have hlt := ce24r9_triangles_strict_lt_edges
  omega

/-- Negative answer even to the weaker inequality `T(G) ≥ |E(G)|` on nontrivial graphs (`2 ≤ n`). -/
theorem not_always_triangles_ge_edges :
    ¬ (∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        2 ≤ n → G.Connected → G.IsRegularOfDegree r → IsK3Irregular G →
        G.edgeFinset.card ≤ (G.cliqueFinset 3).card) := by
  intro hall
  have h := hall 24 9 ce24r9Graph (by omega) ce24r9_connected ce24r9_regular ce24r9_k3Irregular
  have hlt := ce24r9_triangles_strict_lt_edges
  omega

/-- **Strict counterexamples across all 13 regularities `r ∈ {9, 10, …, 20} ∪ {22}`:**
For every `r` in this set, there exists a nontrivial connected `r`-regular `K₃`-irregular graph
with strictly fewer triangles than edges (`T(G) < |E(G)|`). -/
theorem strict_counterexamples_regularities_9_to_20_and_22 :
    ∀ r ∈ ({9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22} : Finset ℕ),
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        2 ≤ n ∧ G.Connected ∧ G.IsRegularOfDegree r ∧ IsK3Irregular G ∧
        (G.cliqueFinset 3).card < G.edgeFinset.card := by
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨24, ce24r9Graph, ce24r9Graph_decAdj, by omega, ce24r9_connected, ce24r9_regular, ce24r9_k3Irregular, ce24r9_triangles_strict_lt_edges⟩
  · exact ⟨24, ce24r10Graph, ce24r10Graph_decAdj, by omega, ce24r10_connected, ce24r10_regular, ce24r10_k3Irregular, ce24r10_triangles_strict_lt_edges⟩
  · exact ⟨28, ce28r11Graph, ce28r11Graph_decAdj, by omega, ce28r11_connected, ce28r11_regular, ce28r11_k3Irregular, ce28r11_triangles_strict_lt_edges⟩
  · exact ⟨28, ce28r12Graph, ce28r12Graph_decAdj, by omega, ce28r12_connected, ce28r12_regular, ce28r12_k3Irregular, ce28r12_triangles_strict_lt_edges⟩
  · exact ⟨32, ce32r13Graph, ce32r13Graph_decAdj, by omega, ce32r13_connected, ce32r13_regular, ce32r13_k3Irregular, ce32r13_triangles_strict_lt_edges⟩
  · exact ⟨34, ce34r14Graph, ce34r14Graph_decAdj, by omega, ce34r14_connected, ce34r14_regular, ce34r14_k3Irregular, ce34r14_triangles_strict_lt_edges⟩
  · exact ⟨36, ce36r15Graph, ce36r15Graph_decAdj, by omega, ce36r15_connected, ce36r15_regular, ce36r15_k3Irregular, ce36r15_triangles_strict_lt_edges⟩
  · exact ⟨38, ce38r16Graph, ce38r16Graph_decAdj, by omega, ce38r16_connected, ce38r16_regular, ce38r16_k3Irregular, ce38r16_triangles_strict_lt_edges⟩
  · exact ⟨40, ce40r17Graph, ce40r17Graph_decAdj, by omega, ce40r17_connected, ce40r17_regular, ce40r17_k3Irregular, ce40r17_triangles_strict_lt_edges⟩
  · exact ⟨42, ce42r18Graph, ce42r18Graph_decAdj, by omega, ce42r18_connected, ce42r18_regular, ce42r18_k3Irregular, ce42r18_triangles_strict_lt_edges⟩
  · exact ⟨44, ce44r19Graph, ce44r19Graph_decAdj, by omega, ce44r19_connected, ce44r19_regular, ce44r19_k3Irregular, ce44r19_triangles_strict_lt_edges⟩
  · exact ⟨46, ce46r20Graph, ce46r20Graph_decAdj, by omega, ce46r20_connected, ce46r20_regular, ce46r20_k3Irregular, ce46r20_triangles_strict_lt_edges⟩
  · exact ⟨50, ce50r22Graph, ce50r22Graph_decAdj, by omega, ce50r22_connected, ce50r22_regular, ce50r22_k3Irregular, ce50r22_triangles_strict_lt_edges⟩

/-- **All 19 connected regular `K₃`-irregular witnesses of Table 2** with exact `(n, r, |E|, T)`. -/
theorem all_nineteen_witnesses :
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
    HasConnectedWitness 38 16 304 252 ∧
    HasConnectedWitness 40 17 340 287 ∧
    HasConnectedWitness 42 18 378 318 ∧
    HasConnectedWitness 44 19 418 355 ∧
    HasConnectedWitness 44 20 440 391 ∧
    HasConnectedWitness 46 20 460 390 ∧
    HasConnectedWitness 48 20 480 412 ∧
    HasConnectedWitness 50 22 550 498 :=
  ⟨⟨n22r9Graph, n22r9Graph_decAdj, n22r9_connected, n22r9_regular, n22r9_k3Irregular, n22r9_card_edges, n22r9_card_triangles⟩,
   ⟨⟨ce24r9Graph, ce24r9Graph_decAdj, ce24r9_connected, ce24r9_regular, ce24r9_k3Irregular, ce24r9_card_edges, ce24r9_card_triangles⟩,
   ⟨⟨n23r10Graph, n23r10Graph_decAdj, n23r10_connected, n23r10_regular, n23r10_k3Irregular, n23r10_card_edges, n23r10_card_triangles⟩,
   ⟨⟨ce24r10Graph, ce24r10Graph_decAdj, ce24r10_connected, ce24r10_regular, ce24r10_k3Irregular, ce24r10_card_edges, ce24r10_card_triangles⟩,
   ⟨⟨ce26r10Graph, ce26r10Graph_decAdj, ce26r10_connected, ce26r10_regular, ce26r10_k3Irregular, ce26r10_card_edges, ce26r10_card_triangles⟩,
   ⟨⟨ce28r11Graph, ce28r11Graph_decAdj, ce28r11_connected, ce28r11_regular, ce28r11_k3Irregular, ce28r11_card_edges, ce28r11_card_triangles⟩,
   ⟨⟨ce28r12Graph, ce28r12Graph_decAdj, ce28r12_connected, ce28r12_regular, ce28r12_k3Irregular, ce28r12_card_edges, ce28r12_card_triangles⟩,
   ⟨⟨ce32r13Graph, ce32r13Graph_decAdj, ce32r13_connected, ce32r13_regular, ce32r13_k3Irregular, ce32r13_card_edges, ce32r13_card_triangles⟩,
   ⟨⟨ce32r14Graph, ce32r14Graph_decAdj, ce32r14_connected, ce32r14_regular, ce32r14_k3Irregular, ce32r14_card_edges, ce32r14_card_triangles⟩,
   ⟨⟨ce34r14Graph, ce34r14Graph_decAdj, ce34r14_connected, ce34r14_regular, ce34r14_k3Irregular, ce34r14_card_edges, ce34r14_card_triangles⟩,
   ⟨⟨ce36r15Graph, ce36r15Graph_decAdj, ce36r15_connected, ce36r15_regular, ce36r15_k3Irregular, ce36r15_card_edges, ce36r15_card_triangles⟩,
   ⟨⟨ce38r16Graph, ce38r16Graph_decAdj, ce38r16_connected, ce38r16_regular, ce38r16_k3Irregular, ce38r16_card_edges, ce38r16_card_triangles⟩,
   ⟨⟨ce40r17Graph, ce40r17Graph_decAdj, ce40r17_connected, ce40r17_regular, ce40r17_k3Irregular, ce40r17_card_edges, ce40r17_card_triangles⟩,
   ⟨⟨ce42r18Graph, ce42r18Graph_decAdj, ce42r18_connected, ce42r18_regular, ce42r18_k3Irregular, ce42r18_card_edges, ce42r18_card_triangles⟩,
   ⟨⟨ce44r19Graph, ce44r19Graph_decAdj, ce44r19_connected, ce44r19_regular, ce44r19_k3Irregular, ce44r19_card_edges, ce44r19_card_triangles⟩,
   ⟨⟨ce44r20Graph, ce44r20Graph_decAdj, ce44r20_connected, ce44r20_regular, ce44r20_k3Irregular, ce44r20_card_edges, ce44r20_card_triangles⟩,
   ⟨⟨ce46r20Graph, ce46r20Graph_decAdj, ce46r20_connected, ce46r20_regular, ce46r20_k3Irregular, ce46r20_card_edges, ce46r20_card_triangles⟩,
   ⟨⟨ce48r20Graph, ce48r20Graph_decAdj, ce48r20_connected, ce48r20_regular, ce48r20_k3Irregular, ce48r20_card_edges, ce48r20_card_triangles⟩,
   ⟨ce50r22Graph, ce50r22Graph_decAdj, ce50r22_connected, ce50r22_regular, ce50r22_k3Irregular, ce50r22_card_edges, ce50r22_card_triangles⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **Resolution of the `n = 22, r = 9` case of `arXiv:2609.37978v3`, Section 5:**
There exists a single connected `9`-regular `K₃`-irregular graph `G` on `22` vertices
(`|E| = T = 99`, `K₃`-degrees `v + 3`) whose complement `Gᶜ` is a connected `12`-regular
`K₃`-irregular graph (`|E| = 132, T = 253`, `K₃`-degrees `45 - v`). -/
theorem exists_22_9_with_12_regular_complement :
    ∃ (G : SimpleGraph (Fin 22)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree 9 ∧ IsK3Irregular G ∧
      G.edgeFinset.card = 99 ∧ (G.cliqueFinset 3).card = 99 ∧
      (∀ v : Fin 22, triangleDegree G v = v.val + 3) ∧
      Gᶜ.Connected ∧ Gᶜ.IsRegularOfDegree 12 ∧ IsK3Irregular Gᶜ ∧
      Gᶜ.edgeFinset.card = 132 ∧ (Gᶜ.cliqueFinset 3).card = 253 ∧
      (∀ v : Fin 22, triangleDegree Gᶜ v = 45 - v.val) :=
  ⟨n22r9Graph, n22r9Graph_decAdj,
   n22r9_connected, n22r9_regular, n22r9_k3Irregular,
   n22r9_card_edges, n22r9_card_triangles, n22r9_triangleDegree_eq_add,
   n22r9_compl_connected, n22r9_compl_regular, n22r9_compl_k3Irregular,
   n22r9_compl_card_edges, n22r9_compl_card_triangles, n22r9_compl_triangleDegree_eq_sub⟩

theorem ce38r16_ratio_lt_83_pct :
    100 * (ce38r16Graph.cliqueFinset 3).card < 83 * ce38r16Graph.edgeFinset.card := by
  have h1 := ce38r16_card_triangles; have h2 := ce38r16_card_edges; omega

theorem ce46r20_deficit_eq_70 :
    (ce46r20Graph.cliqueFinset 3).card + 70 = ce46r20Graph.edgeFinset.card := by
  have h1 := ce46r20_card_triangles; have h2 := ce46r20_card_edges; omega

/-- **Highlighted small-regularity properties:**
- `(24, 10)`: `|E| = 120, T = 108` (`T/|E| = 9/10`), consecutive `K₃`-degrees `v + 2`;
- `(23, 10)`: `|E| = T = 115`, consecutive `K₃`-degrees `v + 4`;
- `(38, 16)`: `|E| = 304, T = 252` (`T/|E| = 63/76 < 0.83`);
- `(46, 20)`: `|E| = 460, T = 390` (`T - |E| = -70`);
- `(48, 20)`: `|E| = 480, T = 412`, containing a triangle-free vertex (`t(v) = 0`). -/
theorem exists_highlighted_witnesses :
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
      G.edgeFinset.card = 304 ∧ (G.cliqueFinset 3).card = 252 ∧
      100 * (G.cliqueFinset 3).card < 83 * G.edgeFinset.card) ∧
    (∃ (G : SimpleGraph (Fin 46)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree 20 ∧ IsK3Irregular G ∧
      G.edgeFinset.card = 460 ∧ (G.cliqueFinset 3).card = 390 ∧
      (G.cliqueFinset 3).card + 70 = G.edgeFinset.card) ∧
    (∃ (G : SimpleGraph (Fin 48)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree 20 ∧ IsK3Irregular G ∧
      G.edgeFinset.card = 480 ∧ (G.cliqueFinset 3).card = 412 ∧
      ∃ v : Fin 48, triangleDegree G v = 0) :=
  ⟨⟨ce24r10Graph, ce24r10Graph_decAdj, ce24r10_connected, ce24r10_regular, ce24r10_k3Irregular,
    ce24r10_card_edges, ce24r10_card_triangles, ce24r10_triangleDegree_eq_add⟩,
   ⟨n23r10Graph, n23r10Graph_decAdj, n23r10_connected, n23r10_regular, n23r10_k3Irregular,
    n23r10_card_edges, n23r10_card_triangles, n23r10_triangleDegree_eq_add⟩,
   ⟨ce38r16Graph, ce38r16Graph_decAdj, ce38r16_connected, ce38r16_regular, ce38r16_k3Irregular,
    ce38r16_card_edges, ce38r16_card_triangles, ce38r16_ratio_lt_83_pct⟩,
   ⟨ce46r20Graph, ce46r20Graph_decAdj, ce46r20_connected, ce46r20_regular, ce46r20_k3Irregular,
    ce46r20_card_edges, ce46r20_card_triangles, ce46r20_deficit_eq_70⟩,
   ⟨ce48r20Graph, ce48r20Graph_decAdj, ce48r20_connected, ce48r20_regular, ce48r20_k3Irregular,
    ce48r20_card_edges, ce48r20_card_triangles, ce48r20_has_triangle_free_vertex⟩⟩

#print axioms counterexample_24_9
#print axioms not_always_triangles_gt_edges
#print axioms not_always_triangles_ge_edges
#print axioms strict_counterexamples_regularities_9_to_20_and_22
#print axioms all_nineteen_witnesses
#print axioms exists_22_9_with_12_regular_complement
#print axioms exists_highlighted_witnesses

end RegularK3Irregular
