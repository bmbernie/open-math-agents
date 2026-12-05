import CertifiedBlockGroup
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Cut, edge-count, and moment rows for finite certificates with a smaller cut threshold. -/

namespace Erdos23Catalogue.SparseFlagCertificate

open Finset Erdos23Enumeration Erdos23Finite
open scoped Classical

structure Obstruction (n lo hi cutoff : ℕ) (A : AdjMatrix n) : Prop where
  symmetric : Symmetric A
  loopless : Loopless A
  triangleFree : TriangleFree A
  edgeLower : 2 * lo ≤ orderedEdges A
  edgeUpper : orderedEdges A ≤ 2 * hi
  cutLower : ∀ c : Fin n → Bool, (cutoff : ℤ) ≤
    ∑ i, ∑ j, if c i = c j then adjWeight A 1 i j else 0

private def profileColor {k : ℕ} (outerColors undecided : ℕ) (p : Fin k → Bool) : Option Bool :=
  let i := profileCode p
  if undecided.testBit i then none else some (outerColors.testBit i)

/-- A cut row using the actual target instead of the twenty-five-vertex target. -/
def cut {n h lo hi k cutoff : ℕ} (fit : k + 2 ≤ h) (hle : cutoff ≤ 52)
    (word rootColors outerColors undecided : ℕ) : RootedGraphRow n h lo hi :=
  let color (i : Fin k) := rootColors.testBit i.val
  let profile := profileColor (k := k) outerColors undecided
  { rootOrder := k, outerOrder := 2, word := word, fits := fit
    raw := conditionedExpectedCut n (rootMatches word) color profile cutoff
    nonnegative A bad := by
      apply sum_conditionedExpectedCut_nonneg bad.symmetric bad.loopless
      intro c
      exact (by exact_mod_cast hle : (cutoff : ℤ) ≤ 52).trans (bad.cutLower c)
    zero B mismatch := by simp [conditionedExpectedCut, mismatch]
    evaluateAt B root := profiledCutTerm B root (matrix k word) color profile (n - k : ℕ) cutoff
    evaluate_eq B := profiledColorAggregate_eq n B (matrix k word) color profile cutoff }

def Sound {n h lo hi : ℕ} (cutoff : ℕ) (row : RootedGraphRow n h lo hi) : Prop :=
  ∀ A : AdjMatrix n, Obstruction n lo hi cutoff A →
    0 ≤ ∑ e : Fin (row.rootOrder + row.outerOrder) ↪ Fin n, row.raw (sample A e)

theorem sound_cut {n h lo hi k cutoff : ℕ} (fit : k + 2 ≤ h) (hle : cutoff ≤ 52)
    (word rootColors outerColors undecided : ℕ) :
    Sound cutoff (cut (n := n) (lo := lo) (hi := hi) fit hle word rootColors outerColors undecided) := by
  intro A bad
  exact sum_conditionedExpectedCut_nonneg bad.symmetric bad.loopless (rootMatches word)
    (fun i : Fin k => rootColors.testBit i.val) (profileColor outerColors undecided) cutoff bad.cutLower

private theorem sum_adjWeight {n : ℕ} (A : AdjMatrix n) (sign : ℤ) :
    (∑ i, ∑ j, adjWeight A sign i j) = sign * (orderedEdges A : ℤ) := by
  unfold orderedEdges degree
  simp_rw [Nat.cast_sum, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    cases hij : A i j <;> simp [adjWeight, hij]

theorem sound_lower {n h lo hi k cutoff : ℕ} (fit : k + 2 ≤ h) (word : ℕ) :
    Sound cutoff (RootedGraphRow.ofLower (n := n) (lo := lo) (hi := hi) fit word) := by
  intro A bad
  change 0 ≤ ∑ e : Fin (k + 2) ↪ Fin n,
    conditionedEdges n (rootMatches word) 1 (2 * lo) (sample A e)
  apply sum_conditionedEdges_nonneg bad.symmetric bad.loopless
  rw [sum_adjWeight, one_mul]
  exact_mod_cast bad.edgeLower

theorem sound_upper {n h lo hi k cutoff : ℕ} (fit : k + 2 ≤ h) (word : ℕ) :
    Sound cutoff (RootedGraphRow.ofUpper (n := n) (lo := lo) (hi := hi) fit word) := by
  intro A bad
  change 0 ≤ ∑ e : Fin (k + 2) ↪ Fin n,
    conditionedEdges n (rootMatches word) (-1) (-(2 * hi)) (sample A e)
  apply sum_conditionedEdges_nonneg bad.symmetric bad.loopless
  rw [sum_adjWeight, neg_one_mul, neg_le_neg_iff]
  exact_mod_cast bad.edgeUpper

theorem sound_moment {n h lo hi k r cutoff : ℕ} (fit : k + 2 * r ≤ h) (word : ℕ)
    (table : List (ℕ × ℤ)) :
    Sound cutoff (RootedGraphRow.ofMomentCodes (n := n) (lo := lo) (hi := hi) fit word table) := by
  intro A _
  exact sum_conditionedMomentExec_nonneg A (le_refl (2 * r)) (rootMatches word) (tableFlagWeight table)

theorem sound_momentBlock {n h lo hi k r cutoff : ℕ} (fit : k + 2 * r ≤ h) (word : ℕ)
    (rows : MomentBlockRows) :
    ∀ entry ∈ (RootedRowGroup.mk k word (momentBlockRows (n := n) (lo := lo) (hi := hi)
      fit word rows)).plainRows, Sound cutoff entry.2 := by
  intro entry he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hp
  exact sound_moment fit word a.2

theorem groupedScore_empty {n h lo hi : ℕ} (groups : List (RootedRowGroup n h lo hi)) :
    groupedScoreExec groups (matrix h 0) =
      (groups.map fun group => certifiedEmptyScore
        (group.plainRows.map fun (w, row) => (w, row.graphRow))).sum := by
  rw [groupedScoreExec_eq, ← certifiedEmptyScore_eq]
  induction groups with
  | nil => rfl
  | cons group rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.sum_cons,
      certifiedEmptyScore, List.sum_append, mul_add] at ih ⊢
    rw [← ih]

theorem eliminate {n h lo hi cutoff : ℕ} {A : AdjMatrix n} {words : List ℕ}
    (hn : h ≤ n) (covered : Covers h 0 words) (groups : List (RootedRowGroup n h lo hi))
    (sound : ∀ row ∈ groups.flatMap RootedRowGroup.plainRows, Sound cutoff row.2)
    (negative : ∀ word ∈ words, groupedScoreExec groups (matrix h word) < 0)
    (bad : Obstruction n lo hi cutoff A) : False := by
  let rows := (groups.flatMap RootedRowGroup.plainRows).map fun (w, row) => (w, row.graphRow)
  apply contradiction_of_sample_scores hn bad.symmetric bad.loopless bad.triangleFree covered
    (certifiedScore rows) (averageNumerator_relabel _)
    (fun word hw => by rw [← groupedScoreExec_eq]; exact negative word hw)
  apply sum_averageNumerator_nonnegative
  let scores := rows.map fun (w, row) => (w, row.score)
  have hsum := sum_weighted_scores A scores (by
    intro e he
    obtain ⟨⟨w, row⟩, hr, rfl⟩ := List.mem_map.1 he
    obtain ⟨p, hp, h⟩ := List.mem_map.1 hr
    cases h
    exact sum_hostLift_nonneg A _ _ (sound p hp A bad))
  dsimp only [scores] at hsum
  simp_rw [List.map_map] at hsum
  exact hsum

/-- Convert a checked matrix certificate into a cut of the simple graph. -/
theorem cut_of_no_obstruction {n lo hi beta : ℕ} (hbeta : 0 < beta)
    (certificate : ∀ A : AdjMatrix n, Obstruction n lo hi (2 * beta) A → False)
    (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3)
    (lower : lo ≤ G.edgeFinset.card) (upper : G.edgeFinset.card ≤ hi) :
    ∃ c : Fin n → Bool,
      (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 2 * (beta - 1) := by
  classical
  by_contra! bad
  let A : AdjMatrix n := fun i j => decide (G.Adj i j)
  have degrees (i : Fin n) : degree A i = G.degree i := by
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]
    simp [degree, A]
  have ordered : orderedEdges A = 2 * G.edgeFinset.card := by
    unfold orderedEdges
    simp_rw [degrees]
    exact G.sum_degrees_eq_twice_card_edges
  apply certificate A
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [A, G.adj_comm i j]
  · intro i
    simp [A]
  · intro i j k hij hjk
    simp only [A, decide_eq_true_eq, decide_eq_false_iff_not] at hij hjk ⊢
    exact fun hik => ht {i, j, k} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hij, hik, hjk⟩)
  · rw [ordered]
    omega
  · rw [ordered]
    omega
  · intro c
    let D : AdjMatrix n := fun i j => A i j && (c i == c j)
    have symmetric : Symmetric D := by
      intro i j
      simp only [D, A, G.adj_comm i j]
      cases c i <;> cases c j <;> rfl
    have loopless : Loopless D := by
      intro i
      simp [D, A]
    obtain ⟨q, hq⟩ := even_orderedEdges D symmetric loopless
    have hD : orderedEdges D = ∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0 := by
      simp only [orderedEdges, degree, D, A, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    have hh := bad c
    rw [← hD, hq] at hh
    have hz : (∑ i, ∑ j, if c i = c j then adjWeight A 1 i j else 0) = (orderedEdges D : ℤ) := by
      unfold orderedEdges degree
      simp only [Nat.cast_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      by_cases ha : G.Adj i j <;> by_cases hc : c i = c j <;> simp [D, A, adjWeight, ha, hc]
    rw [hz, hq]
    omega

end Erdos23Catalogue.SparseFlagCertificate
