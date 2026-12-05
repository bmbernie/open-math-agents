import FlagRowData
import Mathlib.Logic.Equiv.Fin.Basic

/-! Finite certificate rows sampled with replacement. -/

namespace Erdos23Enumeration

open Finset Erdos23Finite

def pullback {n h : ℕ} (A : AdjMatrix n) (p : Fin h → Fin n) : AdjMatrix h :=
  fun i j => A (p i) (p j)

private theorem sum_restrictMap_nonnegative {h n t : ℕ} (positions : Fin t ↪ Fin h)
    (f : (Fin t → Fin n) → ℤ) (hf : 0 ≤ ∑ p, f p) :
    0 ≤ ∑ p : Fin h → Fin n, f (p ∘ positions) := by
  classical
  let C := {v : Fin h // v ∉ Set.range positions}
  let labels : Fin t ⊕ C ≃ Fin h :=
    (Equiv.sumCongr (Equiv.ofInjective positions positions.injective) (Equiv.refl C)).trans
      (Equiv.sumCompl (· ∈ Set.range positions))
  let split : (Fin h → Fin n) ≃ (Fin t → Fin n) × (C → Fin n) :=
    (Equiv.arrowCongr labels.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  let g : (Fin t → Fin n) × (C → Fin n) → ℤ := fun p => f p.1
  change 0 ≤ ∑ p, g (split p)
  rw [split.sum_comp, Fintype.sum_prod_type, sum_comm]
  exact sum_nonneg fun _ _ => hf

structure ReplacementRow (n h lo hi : ℕ) where
  order : ℕ
  fits : order ≤ h
  raw : AdjMatrix order → ℤ
  nonnegative (A : AdjMatrix n) (bad : CutObstruction n lo hi A) :
    0 ≤ ∑ p : Fin order → Fin n, raw (pullback A p)

def ReplacementRow.score {n h lo hi : ℕ} (row : ReplacementRow n h lo hi) (B : AdjMatrix h) : ℤ :=
  sumSamples fun e => row.raw (sample B e)

private theorem ReplacementRow.score_relabel {n h lo hi : ℕ} (row : ReplacementRow n h lo hi)
    (B : AdjMatrix h) (p : Fin h ≃ Fin h) : row.score (relabel B p) = row.score B := by
  classical
  simp only [ReplacementRow.score, sumSamples_eq]
  let r : (Fin row.order ↪ Fin h) ≃ (Fin row.order ↪ Fin h) :=
    { toFun e := e.trans p.toEmbedding
      invFun e := e.trans p.symm.toEmbedding
      left_inv e := by ext i; simp
      right_inv e := by ext i; simp }
  exact r.sum_comp (fun e => row.raw (sample B e))

private theorem ReplacementRow.score_nonnegative {n h lo hi : ℕ} (row : ReplacementRow n h lo hi)
    (A : AdjMatrix n) (bad : CutObstruction n lo hi A) :
    0 ≤ ∑ p : Fin h → Fin n, row.score (pullback A p) := by
  classical
  simp only [ReplacementRow.score, sumSamples_eq]
  rw [sum_comm]
  apply sum_nonneg
  intro e _
  exact sum_restrictMap_nonnegative e _ (row.nonnegative A bad)

def replacementScore {n h lo hi : ℕ} (rows : List (ℕ × ReplacementRow n h lo hi))
    (B : AdjMatrix h) : ℤ :=
  (rows.map fun (w, row) => (w : ℤ) * row.score B).sum

private theorem replacementScore_relabel {n h lo hi : ℕ} (rows : List (ℕ × ReplacementRow n h lo hi))
    (B : AdjMatrix h) (p : Fin h ≃ Fin h) :
    replacementScore rows (relabel B p) = replacementScore rows B := by
  simp only [replacementScore, ReplacementRow.score_relabel]

private theorem replacementScore_nonnegative {n h lo hi : ℕ} (rows : List (ℕ × ReplacementRow n h lo hi))
    (A : AdjMatrix n) (bad : CutObstruction n lo hi A) :
    0 ≤ ∑ p : Fin h → Fin n, replacementScore rows (pullback A p) := by
  induction rows with
  | nil => simp [replacementScore]
  | cons entry rest ih =>
    obtain ⟨w, row⟩ := entry
    simp only [replacementScore, List.map_cons, List.sum_cons, sum_add_distrib, ← mul_sum]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (row.score_nonnegative A bad)) ih

theorem replacement_certificate_eliminates {n h lo hi : ℕ} {A : AdjMatrix n} {masks : List ℕ}
    (hn : 0 < n) (cover : Covers h 0 masks) (rows : List (ℕ × ReplacementRow n h lo hi))
    (negative : ∀ word ∈ masks, replacementScore rows (matrix h word) < 0)
    (bad : CutObstruction n lo hi A) : False := by
  classical
  have hnonempty : (univ : Finset (Fin h → Fin n)).Nonempty := ⟨fun _ => ⟨0, hn⟩, mem_univ _⟩
  have hsum : (∑ p : Fin h → Fin n, replacementScore rows (pullback A p)) <
      ∑ _ : Fin h → Fin n, (0 : ℤ) := by
    apply sum_lt_sum_of_nonempty hnonempty
    intro p _
    obtain ⟨word, hw, _, e, he⟩ := cover (pullback A p) (fun i j => bad.symmetric (p i) (p j))
      (fun i => bad.loopless (p i)) (fun i j k => bad.triangleFree (p i) (p j) (p k)) (by simp)
    rw [← replacementScore_relabel rows (pullback A p) e, he]
    exact negative word hw
  exact (not_lt_of_ge (replacementScore_nonnegative rows A bad)) (by simpa using hsum)

private theorem sum_splitMap {k r n : ℕ} (f : (Fin k → Fin n) → (Fin r → Fin n) → ℤ) :
    (∑ p : Fin (k + r) → Fin n, f (p ∘ Fin.castAdd r) (p ∘ Fin.natAdd k)) =
      ∑ a : Fin k → Fin n, ∑ b : Fin r → Fin n, f a b := by
  classical
  let e : (Fin (k + r) → Fin n) ≃ (Fin k → Fin n) × (Fin r → Fin n) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  calc
    _ = ∑ q : (Fin k → Fin n) × (Fin r → Fin n), f q.1 q.2 :=
      e.sum_comp (fun q => f q.1 q.2)
    _ = _ := Fintype.sum_prod_type _

/-- A product of independently sampled flags conditioned on the same roots. -/
def ReplacementRow.ofMoment {n h lo hi k r : ℕ} (fit : k + (r + r) ≤ h) (word : ℕ)
    (flag : (Fin r → Fin k → Bool) → AdjMatrix r → ℤ) : ReplacementRow n h lo hi where
  order := k + (r + r)
  fits := fit
  raw B :=
    let root := Fin.castAdd (r + r) (n := k)
    let a := Fin.natAdd k ∘ Fin.castAdd r (n := r)
    let b := Fin.natAdd k ∘ Fin.natAdd r (m := r)
    if rootMatches word (pullback B root) then
      flag (fun x i => B (root i) (a x)) (pullback B a) *
        flag (fun x i => B (root i) (b x)) (pullback B b)
    else 0
  nonnegative A _ := by
    classical
    let score (root : Fin k → Fin n) (ext : Fin r → Fin n) :=
      flag (fun x i => A (root i) (ext x)) (pullback A ext)
    let f (root : Fin k → Fin n) (outer : Fin (r + r) → Fin n) :=
      if rootMatches word (pullback A root) then score root (outer ∘ Fin.castAdd r) *
        score root (outer ∘ Fin.natAdd r) else 0
    change 0 ≤ ∑ p : Fin (k + (r + r)) → Fin n, f (p ∘ Fin.castAdd (r + r)) (p ∘ Fin.natAdd k)
    rw [sum_splitMap f]
    apply sum_nonneg
    intro root _
    by_cases matchRoot : rootMatches word (pullback A root)
    · simp only [f, if_pos matchRoot]
      rw [sum_splitMap (fun a b => score root a * score root b)]
      simp_rw [← mul_sum]
      rw [← sum_mul]
      exact mul_self_nonneg _
    · simp [f, matchRoot]

private def ReplacementRow.ofPairs {n h lo hi k : ℕ} (fit : k + 2 ≤ h) (word : ℕ)
    (threshold : ℤ) (value : (Fin k → Bool) → (Fin k → Bool) → Bool → ℤ)
    (sound : ∀ A : AdjMatrix n, CutObstruction n lo hi A → ∀ root : Fin k → Fin n,
      rootMatches word (pullback A root) → threshold ≤
      ∑ x, ∑ y, value (fun i => A (root i) x) (fun i => A (root i) y) (A x y)) :
    ReplacementRow n h lo hi where
  order := k + 2
  fits := fit
  raw B :=
    let root := Fin.castAdd 2 (n := k)
    let x := Fin.natAdd k (0 : Fin 2)
    let y := Fin.natAdd k (1 : Fin 2)
    if rootMatches word (pullback B root) then
      (n : ℤ) ^ 2 * value (fun i => B (root i) x) (fun i => B (root i) y) (B x y) - threshold
    else 0
  nonnegative A bad := by
    classical
    let g (root : Fin k → Fin n) (x y : Fin n) :=
      value (fun i => A (root i) x) (fun i => A (root i) y) (A x y)
    let f (root : Fin k → Fin n) (outer : Fin 2 → Fin n) :=
      if rootMatches word (pullback A root) then (n : ℤ) ^ 2 * g root (outer 0) (outer 1) - threshold
      else 0
    change 0 ≤ ∑ p : Fin (k + 2) → Fin n, f (p ∘ Fin.castAdd 2) (p ∘ Fin.natAdd k)
    rw [sum_splitMap f]
    apply sum_nonneg
    intro root _
    by_cases matchesRoot : rootMatches word (pullback A root)
    · simp only [f, if_pos matchesRoot]
      have hpairs : (∑ p : Fin 2 → Fin n, ((n : ℤ) ^ 2 * g root (p 0) (p 1) - threshold)) =
          (n : ℤ) ^ 2 * ((∑ x, ∑ y, g root x y) - threshold) := by
        calc
          _ = ∑ q : Fin n × Fin n, ((n : ℤ) ^ 2 * g root q.1 q.2 - threshold) :=
            (finTwoArrowEquiv _).sum_comp _
          _ = _ := by
            rw [Fintype.sum_prod_type]
            simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
      rw [hpairs]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (sound A bad root matchesRoot))
    · simp [f, matchesRoot]

private def cutPairValue {k : ℕ} (color : (Fin k → Bool) → Option Bool)
    (p q : Fin k → Bool) (edge : Bool) : ℤ :=
  if edge then
    match color p, color q with
    | some a, some b => if a = b then 2 else 0
    | _, _ => 1
  else 0

/-- A root-conditioned cut which colors all vertices by the same adjacency rule. -/
def ReplacementRow.ofCut {n h lo hi k : ℕ} (fit : k + 2 ≤ h) (word : ℕ)
    (color : (Fin k → Bool) → Option Bool) : ReplacementRow n h lo hi :=
  ReplacementRow.ofPairs fit word 104 (cutPairValue color) fun A bad root _ => by
    let prescribed (x : Fin n) := color (fun i => A (root i) x)
    have hd (x : Fin n) : adjWeight A 1 x x = 0 := by simp [adjWeight, bad.loopless x]
    have hv (x y : Fin n) : cutPairValue color (fun i => A (root i) x) (fun i => A (root i) y) (A x y) =
        doubledExpectedWeight prescribed (adjWeight A 1) x y := by
      have hpx : color (fun i => A (root i) x) = prescribed x := rfl
      have hpy : color (fun i => A (root i) y) = prescribed y := rfl
      simp only [cutPairValue, hpx, hpy]
      cases hx : prescribed x <;> cases hy : prescribed y <;> cases he : A x y <;>
        simp [doubledExpectedWeight, adjWeight, hx, hy, he]
    simp_rw [hv]
    exact doubledExpectedWeight_bound prescribed _ hd 52 bad.cutLower

private theorem sum_edge_value {n : ℕ} (A : AdjMatrix n) (sign : ℤ) :
    (∑ x, ∑ y, if A x y then sign else 0) = sign * (orderedEdges A : ℤ) := by
  unfold orderedEdges degree
  simp_rw [Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  cases A x y <;> simp

def ReplacementRow.ofLower {n h lo hi k : ℕ} (fit : k + 2 ≤ h) (word : ℕ) :
    ReplacementRow n h lo hi :=
  ReplacementRow.ofPairs fit word (2 * lo) (fun _ _ edge => if edge then 1 else 0) fun A bad _ _ => by
    rw [sum_edge_value, one_mul]
    exact_mod_cast bad.edgeLower

def ReplacementRow.ofUpper {n h lo hi k : ℕ} (fit : k + 2 ≤ h) (word : ℕ) :
    ReplacementRow n h lo hi :=
  ReplacementRow.ofPairs fit word (-(2 * hi)) (fun _ _ edge => if edge then -1 else 0) fun A bad _ _ => by
    rw [sum_edge_value, neg_one_mul, neg_le_neg_iff]
    exact_mod_cast bad.edgeUpper

def ReplacementRow.ofCutCodes {n h lo hi k : ℕ} (fit : k + 2 ≤ h) (word color free : ℕ) :
    ReplacementRow n h lo hi :=
  ReplacementRow.ofCut fit word fun p =>
    let i := profileCode p
    if free.testBit i then none else some (color.testBit i)

def ReplacementRow.ofMomentCodes {n h lo hi k r : ℕ} (fit : k + (r + r) ≤ h) (word : ℕ)
    (weights : List (ℕ × ℤ)) : ReplacementRow n h lo hi :=
  ReplacementRow.ofMoment fit word (tableFlagWeight weights)

end Erdos23Enumeration
