import RootedEmbedding
import FiniteMomentEvaluator
import MomentPairSum

/-! Compute each flag score once before adding its contributions to moment rows. -/

namespace Erdos23Enumeration

open Finset Erdos23Finite

private def flagBank {W : Type*} [Fintype W] [DecidableEq W] {r : ℕ}
    (score : (Fin r ↪ W) → ℤ) : Finset ((Fin r ↪ W) × Finset W × ℤ) :=
  (@univ _ (sampleFintype W r)).map
    ⟨fun e => (e, univ.map e, score e), fun _ _ he => congrArg Prod.fst he⟩

private theorem sum_by_key {I K : Type*} [DecidableEq K] (s : Finset I)
    (key : I → K) (value : I → ℤ) (c : K → ℤ) :
    (∑ x ∈ s, c (key x) * value x) =
      ∑ k ∈ s.image key, c k * ∑ x ∈ s.filter (fun x => key x = k), value x := by
  have h (i : I) (hi : i ∈ s) : key i ∈ s.image key := mem_image_of_mem key hi
  rw [← sum_fiberwise_of_maps_to h (fun x => c (key x) * value x)]
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]

private theorem sum_pairs_by_key {I K : Type*} [DecidableEq K] (s : Finset I)
    (key : I → K) (value : I → ℤ) (c : K → K → ℤ) :
    (∑ a ∈ s, ∑ b ∈ s, c (key a) (key b) * (value a * value b)) =
      ∑ a ∈ s.image key, ∑ b ∈ s.image key, c a b *
        ((∑ x ∈ s.filter (fun x => key x = a), value x) *
          ∑ y ∈ s.filter (fun y => key y = b), value y) := by
  let keys := s.image key
  let amount (k : K) := ∑ x ∈ s.filter (fun x => key x = k), value x
  calc
    _ = ∑ a ∈ s, (value a) * (∑ b ∈ s, c (key a) (key b) * value b) := by
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      ring
    _ = ∑ a ∈ s, (value a) * (∑ b ∈ keys, c (key a) b * amount b) := by
      apply sum_congr rfl
      intro a _
      rw [sum_by_key s key value (c (key a))]
    _ = ∑ b ∈ keys, (amount b) * (∑ a ∈ s, c (key a) b * value a) := by
      simp only [mul_sum]
      rw [sum_comm (s := s) (t := keys)]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro a _
      ring
    _ = ∑ b ∈ keys, (amount b) * (∑ a ∈ keys, c a b * amount a) := by
      apply sum_congr rfl
      intro b _
      rw [sum_by_key s key value (fun a => c a b)]
    _ = _ := by
      change _ = ∑ a ∈ keys, ∑ b ∈ keys, c a b * (amount a * amount b)
      calc
        _ = ∑ b ∈ keys, ∑ a ∈ keys, (amount b) * (c a b * amount a) :=
          sum_congr rfl fun b _ => mul_sum _ _ _
        _ = _ := by
          rw [sum_comm (s := keys) (t := keys)]
          apply sum_congr rfl
          intro a _
          apply sum_congr rfl
          intro b _
          ring

private def groupedFlagBank {W : Type*} [Fintype W] [DecidableEq W] {r : ℕ}
    (score : (Fin r ↪ W) → ℤ) : Finset (Finset W × ℤ) :=
  let bank := flagBank score
  let key := fun entry : (Fin r ↪ W) × Finset W × ℤ => entry.2.1
  (bank.image key).map ⟨fun s => (s, (bank.filter (fun x => key x = s)).sum fun x => x.2.2),
    fun _ _ he => congrArg Prod.fst he⟩

private def pairScore {W : Type*} [Fintype W] [DecidableEq W] {r : ℕ}
    (factor : ℕ → ℤ) (score : (Fin r ↪ W) → ℤ) : ℤ :=
  if 2 ≤ r then
    let bank := groupedFlagBank score
    bank.sum fun a => bank.sum fun b => factor (a.1 ∪ b.1).card * (a.2 * b.2)
  else
    let bank := flagBank score
    bank.sum fun a => bank.sum fun b => factor (a.2.1 ∪ b.2.1).card * (a.2.2 * b.2.2)

private theorem pairScore_eq {W : Type*} [Fintype W] [DecidableEq W] {r : ℕ}
    (factor : ℕ → ℤ) (score : (Fin r ↪ W) → ℤ) :
    pairScore factor score = ∑ a : Fin r ↪ W, ∑ b : Fin r ↪ W,
      factor (flagUnionSize a b) * (score a * score b) := by
  have ungrouped : ((flagBank score).sum fun a => (flagBank score).sum fun b =>
      factor (a.2.1 ∪ b.2.1).card * (a.2.2 * b.2.2)) =
        ∑ a : Fin r ↪ W, ∑ b : Fin r ↪ W,
          factor (flagUnionSize a b) * (score a * score b) := by
    simp only [flagBank, sum_map, flagUnionSize]
    rw [Subsingleton.elim (sampleFintype W r) (inferInstance : Fintype (Fin r ↪ W))]
    rfl
  unfold pairScore
  split
  · rw [← ungrouped]
    simp only [groupedFlagBank, sum_map]
    exact (sum_pairs_by_key (flagBank score) (fun e => e.2.1) (fun e => e.2.2)
      (fun a b => factor (a ∪ b).card)).symm
  · exact ungrouped

/-- Compute the flag weight of each ordered flag at one root, then pair them. -/
def rootedMomentTerm {k r h : ℕ} (n : ℕ) (A : AdjMatrix h) (root : Fin k ↪ Fin h)
    (flagScore : (Fin r → Fin k → Bool) → AdjMatrix r → ℤ) : ℤ :=
  letI := unusedFintype root
  pairScore (W := ↥(Set.range root)ᶜ)
    (fun u => (n - k).descFactorial u * (((h - k) - u).descFactorial (2 * r - u) : ℤ))
    (fun e => flagWeight A root (e.trans (Function.Embedding.subtype _)) flagScore)

theorem rootedMomentTerm_eq_pairs {k r h : ℕ} (n : ℕ) (A : AdjMatrix h) (root : Fin k ↪ Fin h)
    (flagScore : (Fin r → Fin k → Bool) → AdjMatrix r → ℤ) :
    letI := unusedFintype root
    let score (e : Fin r ↪ ↥(Set.range root)ᶜ) :=
      flagWeight A root (e.trans (Function.Embedding.subtype _)) flagScore
    rootedMomentTerm n A root flagScore = ∑ a, ∑ b,
      (n - k).descFactorial (flagUnionSize a b) *
        ((h - k - flagUnionSize a b).descFactorial (2 * r - flagUnionSize a b) : ℤ) *
        (score a * score b) := by
  exact @pairScore_eq _ (unusedFintype root) inferInstance r _ _

/-- Sum the pair-based moment evaluation over matching roots. -/
def rootedMomentPairs {k r h : ℕ} (n : ℕ) (A : AdjMatrix h) (P : AdjMatrix k)
    (flagScore : (Fin r → Fin k → Bool) → AdjMatrix r → ℤ) : ℤ :=
  (@univ _ (matchingFintype A k P)).sum fun root => rootedMomentTerm n A root.1 flagScore

theorem rootedMomentTerm_eq_sample {k r h : ℕ} (n : ℕ) (A : AdjMatrix h) (P : AdjMatrix k)
    (flagScore : (Fin r → Fin k → Bool) → AdjMatrix r → ℤ)
    (root : Fin k ↪ Fin h) (matched : Matches A P root) :
    rootedMomentTerm n A root flagScore =
      rootedSampleTerm A root
        (conditionedMomentExec n (le_refl (2 * r)) (fun B => ∀ i j, B i j = P i j) flagScore) := by
  unfold rootedMomentTerm rootedSampleTerm
  let _ := unusedFintype root
  let _ := overlapFintype r
  let _ : ∀ p : Overlap (Fin r) (Fin r), Fintype (Fresh p) := freshFintype
  let W := ↥(Set.range root)ᶜ
  let flag (e : Fin r ↪ W) := flagWeight A root (e.trans (Function.Embedding.subtype _)) flagScore
  have cardW : Fintype.card W = h - k := by
    dsimp only [W]
    rw [Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin, Fintype.card_fin]
  let factor (u : ℕ) : ℤ := (n - k).descFactorial u
  change pairScore _ flag = _
  rw [pairScore_eq, sumSamples_eq]
  have hpair := sum_weightedOverlap_eq_pairs (overlapPositions (le_refl (2 * r))) flag factor
  rw [cardW] at hpair
  rw [← hpair]
  apply sum_congr rfl
  intro outer _
  let e := (executableSplit k (2 * r) (Fin h)).symm ⟨root, outer⟩
  have he : splitSample k (2 * r) (Fin h) e = ⟨root, outer⟩ :=
    (executableSplit k (2 * r) (Fin h)).apply_symm_apply _
  have hroot : (Fin.castAddEmb (2 * r)).trans e = root := by
    rw [← splitSample_fst, he]
  have houter : (Fin.natAddEmb k).trans e = outer.trans (Function.Embedding.subtype _) := by
    apply Function.Embedding.ext
    intro j
    change e (Fin.natAdd k j) = (outer j).1
    rw [← splitSample_snd_val, he]
  have hm : ∀ i j, sample (sample A e) (Fin.castAddEmb (2 * r)) i j = P i j := by
    rw [sample_sample, hroot]
    exact matched
  change _ = conditionedMomentExec n (le_refl (2 * r)) _ flagScore (sample A e)
  simp only [conditionedMomentExec, conditionedMoment]
  rw [if_pos hm]
  apply sum_congr rfl
  intro p _
  simp only [overlapProduct, flag, flagWeight, rootProfile_sample, sample_sample,
    ← Function.Embedding.trans_apply, Function.Embedding.trans_assoc, hroot, houter, factor]

theorem rootedMomentPairs_eq {k r h : ℕ} (n : ℕ) (A : AdjMatrix h) (P : AdjMatrix k)
    (flagScore : (Fin r → Fin k → Bool) → AdjMatrix r → ℤ) :
    rootedMomentPairs n A P flagScore =
      rootedSumSamples A P
        (conditionedMomentExec n (le_refl (2 * r)) (fun B => ∀ i j, B i j = P i j) flagScore) := by
  unfold rootedMomentPairs rootedSumSamples
  exact sum_congr rfl fun root _ => rootedMomentTerm_eq_sample n A P flagScore root.1 root.2

private theorem sum_overlap_card {r : ℕ} (N : ℕ)
    [Fintype (Overlap (Fin r) (Fin r))] [∀ p : Overlap (Fin r) (Fin r), Fintype (Fresh p)] :
    (∑ p : Overlap (Fin r) (Fin r), (N.descFactorial (Fintype.card (Fin r ⊕ Fresh p)) : ℤ)) =
      (N.descFactorial r : ℤ) ^ 2 := by
  have h := sum_samplePair (V := Fin N) (α := Fin r) (β := Fin r) (fun _ => 1) (fun _ => 1)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_embedding_eq, Fintype.card_fin] at h
  simpa only [pow_two] using h

/-- On an edgeless sample every flag has the same value, so the overlap sum
can be computed by the total ordered flag count. -/
theorem conditionedMomentExec_zero {k r h : ℕ} (n : ℕ) (room : 2 * r ≤ h)
    (pattern : AdjMatrix k → Prop) [DecidablePred pattern]
    (flagScore : (Fin r → Fin k → Bool) → AdjMatrix r → ℤ) :
    conditionedMomentExec n room pattern flagScore (matrix (k + h) 0) =
      if pattern (matrix k 0) then ((n - k).descFactorial r : ℤ) ^ 2 *
        (flagScore (fun _ _ => false) (matrix r 0)) ^ 2 else 0 := by
  let _ := overlapFintype r
  let _ : ∀ p : Overlap (Fin r) (Fin r), Fintype (Fresh p) := freshFintype
  have zeroSample {a b : ℕ} (e : Fin a ↪ Fin b) : sample (matrix b 0) e = matrix a 0 := by
    funext i j
    simp [sample, matrix, adj]
  have zeroFlag (e : Fin r ↪ Fin (k + h)) :
      flagWeight (matrix (k + h) 0) (Fin.castAddEmb h) e flagScore =
        flagScore (fun _ _ => false) (matrix r 0) := by
    simp only [flagWeight, zeroSample]
    congr 1
    funext i j
    simp [rootProfile, matrix, adj]
  unfold conditionedMomentExec conditionedMoment
  simp only [zeroSample]
  split
  · simp only [overlapProduct, zeroFlag, ← pow_two]
    rw [← sum_mul, sum_overlap_card]
  · rfl

end Erdos23Enumeration
