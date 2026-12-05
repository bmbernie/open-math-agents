import DenseEnumeration
import TemplateBadEdges

/-! Adjacency profiles around an induced pentagon. -/

namespace Erdos23Enumeration

open Finset

def cycleAdjacent (i j : Fin 5) : Prop := i + 1 = j ∨ j + 1 = i

instance (i j : Fin 5) : Decidable (cycleAdjacent i j) := by
  unfold cycleAdjacent
  infer_instance

private theorem profile_of_two_neighbors : ∀ profile : Fin 5 → Bool,
    (∀ i j, profile i = true → profile j = true → ¬ cycleAdjacent i j) →
    2 ≤ (univ.filter fun i => profile i = true).card →
    ∃ a, ∀ i, profile i = true ↔ cycleAdjacent a i := by
  decide +kernel

private theorem classes_adjacent_of_disjoint : ∀ a b : Fin 5,
    (∀ i, ¬ (cycleAdjacent a i ∧ cycleAdjacent b i)) → cycleAdjacent a b := by
  decide +kernel

/-- A vertex with two neighbors on the pentagon belongs to a unique pentagon class. -/
theorem pentagonMap_after_shortProfiles {n : ℕ} {A : AdjMatrix n}
    (hs : Symmetric A) (ht : TriangleFree A) (root : Fin 5 ↪ Fin n)
    (he : ∀ i j, A (root i) (root j) = true ↔ cycleAdjacent i j) :
    let short := univ.filter fun x => (univ.filter fun i => A (root i) x = true).card < 2
    ∃ color : Fin n → Fin 5, ∀ x y, x ∉ short → y ∉ short → A x y = true →
      cycleAdjacent (color x) (color y) := by
  classical
  intro short
  have good (x : Fin n) (hx : x ∉ short) :
      ∃ a, ∀ i, A (root i) x = true ↔ cycleAdjacent a i := by
    apply profile_of_two_neighbors
    · intro i j hix hjx hij
      have noEdge := ht (root i) x (root j) hix (by rwa [hs x])
      exact Bool.false_ne_true (noEdge.symm.trans ((he i j).2 hij))
    · exact Nat.le_of_not_gt fun few => hx (mem_filter.mpr ⟨mem_univ x, few⟩)
  let color (x : Fin n) := if hx : x ∉ short then Classical.choose (good x hx) else 0
  have label (x : Fin n) (hx : x ∉ short) (i : Fin 5) :
      A (root i) x = true ↔ cycleAdjacent (color x) i := by
    simpa only [color, dif_pos hx] using Classical.choose_spec (good x hx) i
  refine ⟨color, fun x y hx hy edge => classes_adjacent_of_disjoint _ _ ?_⟩
  intro i hi
  exact Bool.false_ne_true ((ht (root i) x y ((label x hx i).2 hi.1) edge).symm.trans
    ((label y hy i).2 hi.2))

def PentagonProfileBound {n : ℕ} (A : AdjMatrix n) : Prop :=
  ∀ root : Fin 5 ↪ Fin n,
    (∀ i j, A (root i) (root j) = true ↔ cycleAdjacent i j) →
    2 ≤ (univ.filter fun x => (univ.filter fun i => A (root i) x = true).card < 2).card

def NoPentagonDeletion {n : ℕ} (A : AdjMatrix n) : Prop :=
  ¬ ∃ (z : Fin n) (color : Fin n → Fin 5),
    ∀ x y, x ≠ z → y ≠ z → A x y = true → cycleAdjacent (color x) (color y)

theorem cycleMap_after_deletion {n : ℕ} (hn : 0 < n) {A : AdjMatrix n}
    (hs : Symmetric A) (ht : TriangleFree A) (miss : ¬ PentagonProfileBound A) :
    ∃ (z : Fin n) (color : Fin n → Fin 5),
      ∀ x y, x ≠ z → y ≠ z → A x y = true → cycleAdjacent (color x) (color y) := by
  classical
  unfold PentagonProfileBound at miss
  push Not at miss
  obtain ⟨e, he, hfew⟩ := miss
  let exceptional : Finset (Fin n) := univ.filter fun x =>
    (univ.filter fun i => A (e i) x = true).card < 2
  have hsize : exceptional.card ≤ 1 := Nat.le_of_lt_succ hfew
  obtain ⟨z, hz⟩ : ∃ z : Fin n, ∀ x ∈ exceptional, x = z := by
    by_cases h : exceptional.Nonempty
    · obtain ⟨z, hz⟩ := h
      exact ⟨z, fun x hx => card_le_one.mp hsize x hx z hz⟩
    · exact ⟨⟨0, hn⟩, fun x hx => (h ⟨x, hx⟩).elim⟩
  have good (x : Fin n) (hx : x ≠ z) :
      ∃ a, ∀ i, A (e i) x = true ↔ cycleAdjacent a i := by
    apply profile_of_two_neighbors
    · intro i j hix hjx hij
      have hf := ht (e i) x (e j) hix (by rwa [hs x])
      exact Bool.false_ne_true (hf.symm.trans ((he i j).2 hij))
    · by_contra! hcount
      exact hx (hz x (mem_filter.2 ⟨mem_univ _, hcount⟩))
  let color (x : Fin n) := if hx : x ≠ z then Classical.choose (good x hx) else 0
  have hc (x : Fin n) (hx : x ≠ z) (i : Fin 5) :
      A (e i) x = true ↔ cycleAdjacent (color x) i := by
    simpa only [color, dif_pos hx] using Classical.choose_spec (good x hx) i
  refine ⟨z, color, ?_⟩
  intro x y hx hy hxy
  apply classes_adjacent_of_disjoint
  intro i hi
  have hix := (hc x hx i).2 hi.1
  have hiy := (hc y hy i).2 hi.2
  exact Bool.false_ne_true ((ht (e i) x y hix hxy).symm.trans hiy)

theorem NoPentagonDeletion.profileBound {n : ℕ} (hn : 0 < n) {A : AdjMatrix n}
    (h : NoPentagonDeletion A) (hs : Symmetric A) (ht : TriangleFree A) :
    PentagonProfileBound A := by
  classical
  by_contra miss
  exact h (cycleMap_after_deletion hn hs ht miss)

def NoPentagonDeletionPair {n : ℕ} (A : AdjMatrix n) : Prop :=
  ¬ ∃ (p q : Fin n) (color : Fin n → Fin 5), p ≠ q ∧
    ∀ x y, x ≠ p → x ≠ q → y ≠ p → y ≠ q →
      A x y = true → cycleAdjacent (color x) (color y)

theorem NoPentagonDeletionPair.profileBound {n : ℕ} (hn : 2 ≤ n) {A : AdjMatrix n}
    (h : NoPentagonDeletionPair A) (hs : Symmetric A) (ht : TriangleFree A)
    (root : Fin 5 ↪ Fin n) (he : ∀ i j, A (root i) (root j) = true ↔ cycleAdjacent i j) :
    3 ≤ (univ.filter fun x => (univ.filter fun i => A (root i) x = true).card < 2).card := by
  classical
  let bad : Finset (Fin n) := univ.filter fun x => (univ.filter fun i =>
    A (root i) x = true).card < 2
  change 3 ≤ bad.card
  by_contra! hsize
  have hsize' : bad.card ≤ 2 := by omega
  have hone (z : Fin n) : ∃ w : Fin n, w ≠ z := by
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : a ≠ b := by intro hh; exact Nat.zero_ne_one (congrArg Fin.val hh)
    by_cases hz : a = z
    · exact ⟨b, hz ▸ hab.symm⟩
    · exact ⟨a, hz⟩
  obtain ⟨p, q, hpq, hp⟩ : ∃ p q : Fin n, p ≠ q ∧ ∀ x ∈ bad, x = p ∨ x = q := by
    by_cases hb : bad.Nonempty
    · obtain ⟨p, hp⟩ := hb
      have c : (bad.erase p).card ≤ 1 := by rw [card_erase_of_mem hp]; omega
      by_cases hd : (bad.erase p).Nonempty
      · obtain ⟨q, hq⟩ := hd
        refine ⟨p, q, (mem_erase.mp hq).1.symm, fun x hx => ?_⟩
        by_cases hxp : x = p
        · exact Or.inl hxp
        · exact Or.inr (card_le_one.mp c x (mem_erase.mpr ⟨hxp, hx⟩) q hq)
      · obtain ⟨q, hq⟩ := hone p
        refine ⟨p, q, hq.symm, fun x hx => Or.inl ?_⟩
        by_contra hxp
        exact hd ⟨x, mem_erase.mpr ⟨hxp, hx⟩⟩
    · let p : Fin n := ⟨0, by omega⟩
      obtain ⟨q, hq⟩ := hone p
      exact ⟨p, q, hq.symm, fun x hx => (hb ⟨x, hx⟩).elim⟩
  have good (x : Fin n) (hx : x ≠ p ∧ x ≠ q) :
      ∃ a, ∀ i, A (root i) x = true ↔ cycleAdjacent a i := by
    apply profile_of_two_neighbors
    · intro i j hix hjx hij
      have hf := ht (root i) x (root j) hix (by rwa [hs x])
      exact Bool.false_ne_true (hf.symm.trans ((he i j).2 hij))
    · by_contra! hcount
      have hx_bad := hp x (mem_filter.2 ⟨mem_univ _, hcount⟩)
      exact hx_bad.elim hx.1 hx.2
  let color (x : Fin n) := if hx : x ≠ p ∧ x ≠ q then Classical.choose (good x hx) else 0
  have hc (x : Fin n) (hx : x ≠ p ∧ x ≠ q) (i : Fin 5) :
      A (root i) x = true ↔ cycleAdjacent (color x) i := by
    simpa only [color, dif_pos hx] using Classical.choose_spec (good x hx) i
  refine h ⟨p, q, color, hpq, ?_⟩
  intro x y hxp hxq hyp hyq hxy
  apply classes_adjacent_of_disjoint
  intro i hi
  have hix := (hc x ⟨hxp, hxq⟩ i).2 hi.1
  have hiy := (hc y ⟨hyp, hyq⟩ i).2 hi.2
  exact Bool.false_ne_true ((ht (root i) x y hix hxy).symm.trans hiy)

/-- Short profiles outside the deletion budget must have incompatible neighbors
if their proposed pentagon colors cannot be extended. -/
theorem pentagonExtensionBlockers {n k : ℕ} (hn : k ≤ n) {A : AdjMatrix n}
    (h : Erdos23Template.NoMapAfter A cycleAdjacent k) (hs : Symmetric A) (ht : TriangleFree A)
    (root : Fin 5 ↪ Fin n) (he : ∀ i j, A (root i) (root j) = true ↔ cycleAdjacent i j)
    (pins : Finset (Fin n)) (paint : Fin n → Fin 5)
    (hpins : ∀ x ∈ pins, (univ.filter fun i => A (root i) x = true).card < 2)
    (hpaint : ∀ x ∈ pins, ∀ y ∈ pins, A x y = true → cycleAdjacent (paint x) (paint y)) :
    let short := univ.filter fun x => (univ.filter fun i => A (root i) x = true).card < 2
    let blockers := fun x => univ.filter fun y => y ∉ short ∧ A x y = true ∧
      ∃ b, (∀ i, A (root i) y = true ↔ cycleAdjacent b i) ∧ ¬cycleAdjacent (paint x) b
    k + 1 + pins.card ≤ short.card + ∑ x ∈ pins, (blockers x).card := by
  classical
  intro short blockers
  let keep := pins.filter fun x => (blockers x).card = 0
  let drop := short \ keep
  have keepPins : keep ⊆ pins := filter_subset ..
  have keepShort : keep ⊆ short := fun x hx =>
    mem_filter.mpr ⟨mem_univ x, hpins x (keepPins hx)⟩
  have cost : (pins \ keep).card ≤ ∑ x ∈ pins, (blockers x).card := by
    have indicator (x : Fin n) (hx : x ∈ pins) :
        (if x ∉ keep then 1 else 0) ≤ (blockers x).card := by
      by_cases hk : x ∈ keep
      · simp [hk]
      · have positive : (blockers x).card ≠ 0 := fun z => hk (mem_filter.mpr ⟨hx, z⟩)
        simp only [hk, not_false_eq_true, if_true]
        omega
    have total := sum_le_sum (s := pins) indicator
    rwa [sum_boole, filter_notMem_eq_sdiff] at total
  by_contra! few
  have small : drop.card ≤ k := by
    rw [card_sdiff_of_subset keepPins] at cost
    dsimp [drop]
    rw [card_sdiff_of_subset keepShort]
    have p := card_le_card keepPins
    have s := card_le_card keepShort
    omega
  obtain ⟨deleted, sub, _, size⟩ := exists_subsuperset_card_eq (s := drop) (t := univ)
    (subset_univ _) small (by simpa using hn)
  have good (y : Fin n) (hy : y ∉ short) :
      ∃ b, ∀ i, A (root i) y = true ↔ cycleAdjacent b i := by
    apply profile_of_two_neighbors
    · intro i j hiy hjy hij
      have forbid := ht (root i) y (root j) hiy (by rwa [hs y])
      exact Bool.false_ne_true (forbid.symm.trans ((he i j).2 hij))
    · exact Nat.le_of_not_gt fun few => hy (mem_filter.mpr ⟨mem_univ y, few⟩)
  let color (y : Fin n) := if hy : y ∉ short then Classical.choose (good y hy) else paint y
  have label (y : Fin n) (hy : y ∉ short) (i : Fin 5) :
      A (root i) y = true ↔ cycleAdjacent (color y) i := by
    simpa only [color, dif_pos hy] using Classical.choose_spec (good y hy) i
  have pinned (x : Fin n) (hx : x ∈ short) : color x = paint x :=
    dif_neg fun hp => hp hx
  have retained (y : Fin n) (outside : y ∉ deleted) (hy : y ∈ short) : y ∈ keep := by
    by_contra missing
    exact outside (sub (mem_sdiff.mpr ⟨hy, missing⟩))
  have mixed (x y : Fin n) (hx : x ∈ keep) (hy : y ∉ short) (edge : A x y = true) :
      cycleAdjacent (color x) (color y) := by
    rw [pinned x (keepShort hx)]
    by_contra incompatible
    have hmem : y ∈ blockers x := mem_filter.mpr ⟨mem_univ y, hy, edge, color y,
      label y hy, incompatible⟩
    have positive := card_pos.mpr ⟨y, hmem⟩
    have zero : (blockers x).card = 0 := (mem_filter.mp hx).2
    omega
  apply h deleted size color
  intro x y hxOutside hyOutside edge
  by_cases hx : x ∈ short <;> by_cases hy : y ∈ short
  · have edges := hpaint x (keepPins (retained x hxOutside hx)) y
      (keepPins (retained y hyOutside hy)) edge
    simpa only [pinned x hx, pinned y hy] using edges
  · exact mixed x y (retained x hxOutside hx) hy edge
  · have rev := mixed y x (retained y hyOutside hy) hx (by rwa [hs y x])
    exact rev.symm
  · apply classes_adjacent_of_disjoint
    intro i hi
    have hix := (label x hx i).2 hi.1
    have hiy := (label y hy i).2 hi.2
    exact Bool.false_ne_true ((ht (root i) x y hix edge).symm.trans hiy)

theorem pentagonShortProfiles {n k : ℕ} (hn : k ≤ n) {A : AdjMatrix n}
    (h : Erdos23Template.NoMapAfter A cycleAdjacent k) (hs : Symmetric A) (ht : TriangleFree A)
    (root : Fin 5 ↪ Fin n) (he : ∀ i j, A (root i) (root j) = true ↔ cycleAdjacent i j) :
    k + 1 ≤ (univ.filter fun x => (univ.filter fun i => A (root i) x = true).card < 2).card := by
  classical
  simpa using pentagonExtensionBlockers hn h hs ht root he ∅ (fun _ => 0) (by simp) (by simp)

theorem NoPentagonDeletionPair.noMapAfter {n : ℕ} {A : AdjMatrix n}
    (h : NoPentagonDeletionPair A) : Erdos23Template.NoMapAfter A cycleAdjacent 2 := by
  classical
  intro deleted size color hom
  obtain ⟨p, q, neq, pair⟩ := card_eq_two.mp size
  apply h
  refine ⟨p, q, color, neq, ?_⟩
  intro x y hxp hxq hyp hyq edge
  apply hom x y _ _ edge <;> simp [pair, hxp, hxq, hyp, hyq]

/-- A short profile retained beyond the two deletions requires a blocker. -/
theorem NoPentagonDeletionPair.extensionBlockers {n : ℕ} (hn : 2 ≤ n) {A : AdjMatrix n}
    (h : NoPentagonDeletionPair A) (hs : Symmetric A) (ht : TriangleFree A)
    (root : Fin 5 ↪ Fin n) (he : ∀ i j, A (root i) (root j) = true ↔ cycleAdjacent i j)
    (pins : Finset (Fin n)) (paint : Fin n → Fin 5)
    (hpins : ∀ x ∈ pins, (univ.filter fun i => A (root i) x = true).card < 2)
    (hpaint : ∀ x ∈ pins, ∀ y ∈ pins, A x y = true → cycleAdjacent (paint x) (paint y)) :
    let short := univ.filter fun x => (univ.filter fun i => A (root i) x = true).card < 2
    let blockers := fun x => univ.filter fun y => y ∉ short ∧ A x y = true ∧
      ∃ b, (∀ i, A (root i) y = true ↔ cycleAdjacent b i) ∧ ¬cycleAdjacent (paint x) b
    3 + pins.card ≤ short.card + ∑ x ∈ pins, (blockers x).card :=
  pentagonExtensionBlockers hn h.noMapAfter hs ht root he pins paint hpins hpaint

end Erdos23Enumeration
