import Mathlib

/-!
# Formal Refutation of Hak–Kozerenko–Serdiuk Open Problem 2 and Resolution of `(n = 22, r = 9)`

This file formally verifies — with zero `sorry`, zero `native_decide`, and only the standard
Lean axioms `[propext, Classical.choice, Quot.sound]` — five explicit connected regular
`K₃`-irregular graphs (plus the `12`-regular complement of the `22`-vertex graph):

1. **`n22r9Graph`** (`n = 22, r = 9, |E| = 99, T = 99`, `K₃`-degrees `3, …, 24`):
   Resolves the open question for `(n = 22, r = 9)` in Hak–Kozerenko–Serdiuk (arXiv:2609.37978,
   Section 5), lowering the minimum known order of a `9`-regular `K₃`-irregular graph from `24`
   to `22`, and yielding equality `T(G) = |E(G)|`. Its complement `n22r9Graphᶜ` is a connected
   `12`-regular `K₃`-irregular graph on `22` vertices (`|E| = 132, T = 253`).
2. **`ce24r9Graph`** (`n = 24, r = 9, |E| = 108, T = 100`, `T - |E| = -8`, `T/|E| = 25/27`,
   `K₃`-degrees `1, …, 24`): Strongly refutes Open Problem 2 of Hak–Kozerenko–Serdiuk
   (arXiv:2507.18776, Section 7, Question 2) at the exact minimum regularity `r = 9` and
   original order `n = 24`.
3. **`ce24r10Graph`** (`n = 24, r = 10, |E| = 120, T = 108`, `T - |E| = -12`, `T/|E| = 9/10`,
   `K₃`-degrees `2, …, 25`).
4. **`ce38r16Graph`** (`n = 38, r = 16, |E| = 304, T = 252`, `T - |E| = -52`, `T/|E| = 63/76 < 0.83`).
5. **`ce46r20Graph`** (`n = 46, r = 20, |E| = 460, T = 390`, `T - |E| = -70`, `T/|E| = 39/46`).

Companion files:
- `GeneralTheorems.lean`: formal proofs of `3 * T(G) ≥ 2 * |E(G)|`, `2 * r ≤ n ≤ 3 * r + 1`,
  complement invariance, and automatic connectivity when `T(G) ≤ |E(G)|`.
- `InfiniteFamily.lean`: formal proof of an explicit closed-form infinite family of connected
  regular `K₃`-irregular graphs with `36 * T(G) < 35 * |E(G)|`.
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

/-- Connected 9-regular K₃-irregular graph on 22 vertices (|E|=99, T=99, K₃-degrees 3..24). -/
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

/-- Connected 9-regular K₃-irregular graph on 24 vertices (|E|=108, T=100, K₃-degrees 1..24). -/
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

/-- Connected 10-regular K₃-irregular graph on 24 vertices (|E|=120, T=108, K₃-degrees 2..25). -/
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

/-- Connected 16-regular K₃-irregular graph on 38 vertices (|E|=304, T=252, T/|E|=63/76). -/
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

/-- Connected 20-regular K₃-irregular graph on 46 vertices (|E|=460, T=390, T-|E|=-70). -/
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

/-! ### Main Packaged Theorems -/

/-- **Main Theorem 1 (Strong refutation of Hak–Kozerenko–Serdiuk Open Problem 2):**
There exists a connected `9`-regular `K₃`-irregular graph on `24` vertices with `108` edges
and strictly fewer triangles (`100 < 108`). -/
theorem refutation_hak_open_problem_2 :
    ∃ (n r : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree r ∧ IsK3Irregular G ∧
      (G.cliqueFinset 3).card < G.edgeFinset.card :=
  ⟨24, 9, ce24r9Graph, ce24r9Graph_decAdj, ce24r9_connected, ce24r9_regular,
   ce24r9_k3Irregular, ce24r9_triangles_strict_lt_edges⟩

/-- Negation of Question 2 (`∀ regular K₃-irregular G, T(G) > |E(G)|`). -/
theorem not_always_triangles_gt_edges :
    ¬ (∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected → G.IsRegularOfDegree r → IsK3Irregular G →
        G.edgeFinset.card < (G.cliqueFinset 3).card) := by
  intro hall
  have h := hall 24 9 ce24r9Graph ce24r9_connected ce24r9_regular ce24r9_k3Irregular
  have hlt := ce24r9_triangles_strict_lt_edges
  omega

/-- Negation of even the weaker inequality `T(G) ≥ |E(G)|`. -/
theorem not_always_triangles_ge_edges :
    ¬ (∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected → G.IsRegularOfDegree r → IsK3Irregular G →
        G.edgeFinset.card ≤ (G.cliqueFinset 3).card) := by
  intro hall
  have h := hall 24 9 ce24r9Graph ce24r9_connected ce24r9_regular ce24r9_k3Irregular
  have hlt := ce24r9_triangles_strict_lt_edges
  omega

/-- **Main Theorem 2 (Resolution of the `n = 22, r = 9` open problem of arXiv:2609.37978):**
There exists a connected `9`-regular `K₃`-irregular graph on `22` vertices (`|E| = T = 99`),
and its complement is a connected `12`-regular `K₃`-irregular graph on `22` vertices
(`|E| = 132, T = 253`). -/
theorem exists_22_9_and_22_12_regular_k3Irregular :
    (∃ (G : SimpleGraph (Fin 22)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree 9 ∧ IsK3Irregular G ∧
      G.edgeFinset.card = 99 ∧ (G.cliqueFinset 3).card = 99) ∧
    (∃ (H : SimpleGraph (Fin 22)) (_ : DecidableRel H.Adj),
      H.Connected ∧ H.IsRegularOfDegree 12 ∧ IsK3Irregular H ∧
      H.edgeFinset.card = 132 ∧ (H.cliqueFinset 3).card = 253) :=
  ⟨⟨n22r9Graph, n22r9Graph_decAdj, n22r9_connected, n22r9_regular, n22r9_k3Irregular,
    n22r9_card_edges, n22r9_card_triangles⟩,
   ⟨n22r9Graphᶜ, inferInstance, n22r9_compl_connected, n22r9_compl_regular, n22r9_compl_k3Irregular,
    n22r9_compl_card_edges, n22r9_compl_card_triangles⟩⟩

/-- **Main Theorem 3 (Lowest ratio `T/|E| = 63/76 < 0.83` and largest gap `T - |E| = -70`):** -/
theorem ce38r16_ratio_lt_83_pct :
    100 * (ce38r16Graph.cliqueFinset 3).card < 83 * ce38r16Graph.edgeFinset.card := by
  have h1 := ce38r16_card_triangles; have h2 := ce38r16_card_edges; omega

theorem ce46r20_deficit_eq_70 :
    (ce46r20Graph.cliqueFinset 3).card + 70 = ce46r20Graph.edgeFinset.card := by
  have h1 := ce46r20_card_triangles; have h2 := ce46r20_card_edges; omega

theorem exists_low_ratio_and_large_deficit :
    (∃ (G : SimpleGraph (Fin 38)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree 16 ∧ IsK3Irregular G ∧
      G.edgeFinset.card = 304 ∧ (G.cliqueFinset 3).card = 252 ∧
      100 * (G.cliqueFinset 3).card < 83 * G.edgeFinset.card) ∧
    (∃ (H : SimpleGraph (Fin 46)) (_ : DecidableRel H.Adj),
      H.Connected ∧ H.IsRegularOfDegree 20 ∧ IsK3Irregular H ∧
      H.edgeFinset.card = 460 ∧ (H.cliqueFinset 3).card = 390 ∧
      (H.cliqueFinset 3).card + 70 = H.edgeFinset.card) :=
  ⟨⟨ce38r16Graph, ce38r16Graph_decAdj, ce38r16_connected, ce38r16_regular, ce38r16_k3Irregular,
    ce38r16_card_edges, ce38r16_card_triangles, ce38r16_ratio_lt_83_pct⟩,
   ⟨ce46r20Graph, ce46r20Graph_decAdj, ce46r20_connected, ce46r20_regular, ce46r20_k3Irregular,
    ce46r20_card_edges, ce46r20_card_triangles, ce46r20_deficit_eq_70⟩⟩

#print axioms refutation_hak_open_problem_2
#print axioms not_always_triangles_gt_edges
#print axioms not_always_triangles_ge_edges
#print axioms exists_22_9_and_22_12_regular_k3Irregular
#print axioms exists_low_ratio_and_large_deficit
#print axioms ce24r10_triangles_strict_lt_edges

end RegularK3Irregular
