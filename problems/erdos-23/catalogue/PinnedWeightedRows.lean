import PinnedGraphRows
import PinnedRootedSum
import CompactMomentOne
import RootedCutReplay

/-! Edge weights specified by the root index or the neighborhood profile. -/

namespace Erdos23Catalogue.PinnedWeightedRows

open Erdos23Enumeration Erdos23Finite Finset

abbrev Label (k : ℕ) := Fin k ⊕ (Fin k → Bool)

def hostLabel {k r : ℕ} (B : AdjMatrix (k + r)) (x : Fin (k + r)) : Label k :=
  if hx : x.val < k then .inl ⟨x.val, hx⟩
  else .inr (rootProfile B (Fin.castAddEmb r) x)

noncomputable def graphLabel {n k : ℕ} (A : AdjMatrix n) (root : Fin k ↪ Fin n)
    (x : Fin n) : Label k := by
  classical
  exact if hx : ∃ i, root i = x then .inl (Classical.choose hx)
    else .inr (rootProfile A root x)

@[simp] theorem graphLabel_root {n k : ℕ} (A : AdjMatrix n) (root : Fin k ↪ Fin n)
    (i : Fin k) : graphLabel A root (root i) = .inl i := by
  classical
  have hx : ∃ j, root j = root i := ⟨i, rfl⟩
  rw [graphLabel, dif_pos hx]
  exact congrArg Sum.inl (root.injective (Classical.choose_spec hx))

theorem graphLabel_eq_inl {n k : ℕ} (A : AdjMatrix n) (root : Fin k ↪ Fin n)
    (x : Fin n) (i : Fin k) : graphLabel A root x = .inl i ↔ x = root i := by
  classical
  constructor
  · intro hi
    unfold graphLabel at hi
    split at hi
    · rename_i h
      have eq : Classical.choose h = i := Sum.inl.inj hi
      rw [← eq]
      exact (Classical.choose_spec h).symm
    · contradiction
  · rintro rfl
    exact graphLabel_root A root i

@[simp] theorem graphLabel_outside {n k : ℕ} (A : AdjMatrix n) (root : Fin k ↪ Fin n)
    (x : ↥(Set.range root)ᶜ) : graphLabel A root x.1 = .inr (rootProfile A root x.1) := by
  classical
  have hx : ¬ ∃ i, root i = x.1 := x.2
  rw [graphLabel, dif_neg hx]

theorem hostLabel_sample {n k r : ℕ} (A : AdjMatrix n) (e : Fin (k + r) ↪ Fin n)
    (x : Fin (k + r)) : hostLabel (sample A e) x =
      graphLabel A ((Fin.castAddEmb r).trans e) (e x) := by
  classical
  unfold hostLabel graphLabel
  by_cases hx : x.val < k
  · have he : (Fin.castAddEmb r) (⟨x.val, hx⟩ : Fin k) = x := Fin.ext rfl
    have hi : ∃ i, ((Fin.castAddEmb r).trans e) i = e x := ⟨_, congrArg e he⟩
    rw [dif_pos hx, dif_pos hi]
    exact congrArg Sum.inl ((Fin.castAddEmb r).injective
      (he.trans (e.injective (Classical.choose_spec hi)).symm))
  · have hi : ¬ ∃ i, ((Fin.castAddEmb r).trans e) i = e x := by
      rintro ⟨i, hi⟩
      exact hx ((e.injective hi) ▸ i.isLt)
    rw [dif_neg hx, dif_neg hi, rootProfile_sample]

def hostWeight {k r : ℕ} (coe : Label k → Label k → ℤ)
    (B : AdjMatrix (k + r)) (x y : Fin (k + r)) : ℤ :=
  if B x y = true then coe (hostLabel B x) (hostLabel B y) else 0

noncomputable def graphWeight {n k : ℕ} (coe : Label k → Label k → ℤ)
    (A : AdjMatrix n) (root : Fin k ↪ Fin n) (x y : Fin n) : ℤ :=
  if A x y = true then coe (graphLabel A root x) (graphLabel A root y) else 0

theorem hostWeight_sample {n k r : ℕ} (coe : Label k → Label k → ℤ)
    (A : AdjMatrix n) (e : Fin (k + r) ↪ Fin n) (x y : Fin (k + r)) :
    hostWeight coe (sample A e) x y = graphWeight coe A ((Fin.castAddEmb r).trans e) (e x) (e y) := by
  simp only [hostWeight, graphWeight, hostLabel_sample, sample]

def raw {k : ℕ} (n word : ℕ) (threshold : ℤ) (coe : Label (k + 1) → Label (k + 1) → ℤ)
    (B : AdjMatrix (k + 3)) : ℤ :=
  let root := Fin.castAddEmb 2 (n := k + 1)
  if rootMatches word (sample B root) then
    sampleCut ((n - (k + 1) : ℕ) : ℤ) threshold (hostWeight coe B) root
      (Fin.natAdd (k + 1) 0) (Fin.natAdd (k + 1) 1)
  else 0

theorem sum_raw_nonnegative {n k : ℕ} {A : AdjMatrix n} (pivot : Fin n)
    (symmetric : Symmetric A) (loopless : Loopless A) (word : ℕ) (threshold : ℤ)
    (coe : Label (k + 1) → Label (k + 1) → ℤ) (hcoe : ∀ a b, coe a b = coe b a)
    (valid : ∀ root : Fin (k + 1) ↪ Fin n, root 0 = pivot → rootMatches word (sample A root) →
      threshold ≤ ∑ x, ∑ y, graphWeight coe A root x y) :
    0 ≤ pinnedSampleSum pivot (fun e : Fin (k + 3) ↪ Fin n => raw n word threshold coe (sample A e)) := by
  let select (root : Fin (k + 1) ↪ Fin n) := root 0 = pivot ∧ rootMatches word (sample A root)
  let _ : DecidablePred select := fun _ => inferInstanceAs (Decidable (_ ∧ _))
  have hs (root : Fin (k + 1) ↪ Fin n) (i j : Fin n) :
      graphWeight coe A root i j = graphWeight coe A root j i := by
    simp only [graphWeight]
    rw [symmetric j i, hcoe (graphLabel A root j) (graphLabel A root i)]
  have hl (root : Fin (k + 1) ↪ Fin n) (i : Fin n) : graphWeight coe A root i i = 0 := by
    simp [graphWeight, loopless i]
  have h := sum_sampleCut_nonneg select threshold (graphWeight coe A) hs hl
    (fun root hr => valid root hr.1 hr.2)
  convert h using 1
  unfold pinnedSampleSum
  apply sum_congr rfl
  intro e _
  have forward : ((Fin.castAddEmb 2 (n := k + 1)).trans e) 0 = e 0 := rfl
  simp only [raw, sample_sample, select, forward, Fintype.card_fin, sampleCut,
    hostWeight_sample, Function.Embedding.trans_apply]
  by_cases hp : e 0 = pivot <;>
    by_cases hw : rootMatches word (sample A ((Fin.castAddEmb 2).trans e)) <;>
    simp only [hp, hw, true_and, false_and, if_true, if_false]

/-- Compile an ambient profiled edge inequality to a pinned sample row. -/
def graphRow {n h lo hi delta k : ℕ} (fit : k + 2 ≤ h)
    (word : ℕ) (threshold : ℤ) (coe : Label (k + 1) → Label (k + 1) → ℤ)
    (hcoe : ∀ a b, coe a b = coe b a)
    (valid : ∀ (A : AdjMatrix n) (pivot : Fin n), CutObstruction n lo hi A →
      degree A pivot = delta → ∀ root : Fin (k + 1) ↪ Fin n,
        root 0 = pivot → rootMatches word (sample A root) →
        threshold ≤ ∑ x, ∑ y, graphWeight coe A root x y) :
    PinnedGraphRow n h lo hi delta where
  order := k + 2
  fits := fit
  raw := raw n word threshold coe
  nonnegative A pivot bad hd _ :=
    sum_raw_nonnegative pivot bad.symmetric bad.loopless word threshold coe hcoe (valid A pivot bad hd)

private theorem sum_finRange {k : ℕ} (f : Fin k → ℤ) :
    ((List.finRange k).map f).sum = ∑ i, f i := by
  let F : Finset (Fin k) := ⟨List.finRange k, List.nodup_finRange k⟩
  have hF : F = univ := Finset.eq_univ_iff_forall.2 (List.mem_finRange ·)
  rw [← hF]
  rfl

private theorem sum_outside {h k : ℕ} (root : Fin k ↪ Fin h) (f : Fin h → ℤ) :
    ((compactOutside (List.ofFn root)).map f).sum = ∑ x ∈ unusedVertices root, f x := by
  rw [← compactOutside_eq root]
  rfl

private theorem outside_length {h k : ℕ} (root : Fin k ↪ Fin h) :
    (compactOutside (List.ofFn root)).length = (unusedVertices root).card := by
  rw [← compactOutside_eq root]
  rfl

private theorem sum_orderedPair {h : ℕ} (U : Finset (Fin h)) (f : Fin h → Fin h → ℤ) :
    orderedPairSum U f = ∑ x ∈ U, ∑ y ∈ U, if x = y then 0 else f x y := by
  unfold orderedPairSum
  apply sum_congr rfl
  intro x hx
  have he : (∑ b ∈ U.erase x, f x b) =
      ∑ b ∈ U.erase x, if x = b then 0 else f x b := by
    apply sum_congr rfl
    intro b hb
    rw [if_neg (ne_of_mem_erase hb).symm]
  rw [he]
  simpa using sum_erase_add U (fun b => if x = b then 0 else f x b) hx

def decodeProfile {k : ℕ} (code : ℕ) (i : Fin k) : Bool := code.testBit i.val

@[simp] theorem decodeProfile_code {k : ℕ} (p : Fin k → Bool) :
    decodeProfile (profileCode p) = p := by
  funext i
  rw [decodeProfile, profileCode, testBit_encodeMask]
  simp [i.isLt]

/-- Evaluate one profile-weighted inequality without rebuilding a graph for
each choice of two outside vertices. -/
def compactWeightedTerm {h k : ℕ} (B : AdjMatrix h) (roots : List (Fin h))
    (P : AdjMatrix k) (R threshold : ℤ) (coeff : Label k → Label k → ℤ) : ℤ :=
  let outside := compactOutside roots
  let bank := outside.map fun x => (x, compactProfileCode B roots x)
  let S : ℤ := outside.length
  let base := ((List.finRange k).map fun i =>
    ((List.finRange k).map fun j => if P i j then coeff (.inl i) (.inl j) else 0).sum).sum
  let cross := (bank.map fun (_, code) => ((List.finRange k).map fun i =>
    if code.testBit i.val then coeff (.inl i) (.inr (decodeProfile code)) else 0).sum).sum
  let pair := (bank.map fun (x,left) => (bank.map fun (y,right) =>
    if x ≠ y ∧ B x y = true then coeff (.inr (decodeProfile left)) (.inr (decodeProfile right))
    else 0).sum).sum
  S * (S - 1) * (base - threshold) + 2 * R * (S - 1) * cross + R * (R - 1) * pair

theorem compactWeightedTerm_eq {h k : ℕ} (B : AdjMatrix h) (root : Fin k ↪ Fin h)
    (P : AdjMatrix k) (matched : Matches B P root) (R threshold : ℤ)
    (coeff : Label k → Label k → ℤ) :
    compactWeightedTerm B (List.ofFn root) P R threshold coeff =
      rootedCutTerm root R threshold (graphWeight coeff B root) := by
  let U := unusedVertices root
  let S : ℤ := U.card
  let base := ∑ i, ∑ j, graphWeight coeff B root (root i) (root j)
  let cross (x : Fin h) := ∑ i, graphWeight coeff B root (root i) x
  let pair (x y : Fin h) := graphWeight coeff B root x y
  let p (x : Fin h) := rootProfile B root x
  let lowBase := ∑ i, ∑ j, if P i j then coeff (.inl i) (.inl j) else 0
  let lowCross (x : Fin h) := ∑ i, if p x i then coeff (.inl i) (.inr (p x)) else 0
  let lowPair (x y : Fin h) := if B x y then coeff (.inr (p x)) (.inr (p y)) else 0
  change _ = S * (S - 1) * (base - threshold) +
    2 * R * (S - 1) * (∑ x ∈ U, cross x) + R * (R - 1) * orderedPairSum U pair
  have adjbit (x : Fin h) (i : Fin k) : (profileCode (p x)).testBit i.val = p x i :=
    congrFun (decodeProfile_code (p x)) i
  have pairSplit (x y : Fin h) : (if x ≠ y ∧ B x y = true then coeff (.inr (p x)) (.inr (p y)) else 0) =
      if x = y then 0 else lowPair x y := by
    by_cases hxy : x = y <;> simp [hxy, lowPair]
  have form : compactWeightedTerm B (List.ofFn root) P R threshold coeff =
      S * (S - 1) * (lowBase - threshold) + 2 * R * (S - 1) * (∑ x ∈ U, lowCross x) +
        R * (R - 1) * orderedPairSum U lowPair := by
    simp only [compactWeightedTerm, List.map_map, Function.comp_apply, compactProfileCode_ofFn,
      outside_length, decodeProfile_code, sum_finRange, sum_outside, sum_orderedPair,
      show ∀ x : Fin h, rootProfile B root x = p x from fun _ => rfl,
      adjbit, pairSplit, lowBase, lowCross, S, U]
  have base_eq : lowBase = base := by
    simp only [lowBase, base, graphWeight, graphLabel_root]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [matched i j]
  have label (x : Fin h) (hx : x ∈ U) : graphLabel B root x = .inr (p x) :=
    graphLabel_outside B root ⟨x, (mem_unusedVertices root x).mp hx⟩
  have cross_eq : (∑ x ∈ U, lowCross x) = ∑ x ∈ U, cross x := by
    apply sum_congr rfl
    intro x hx
    simp only [lowCross, cross, p, rootProfile, graphWeight, graphLabel_root, label x hx]
  have pair_eq : orderedPairSum U lowPair = orderedPairSum U pair := by
    rw [sum_orderedPair, sum_orderedPair]
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    simp only [lowPair, pair, graphWeight, label x hx, label y hy]
  rw [form, base_eq, cross_eq, pair_eq]

theorem weightedTerm_eq_sample {h k : ℕ} (n word : ℕ) (B : AdjMatrix h)
    (root : Fin (k + 1) ↪ Fin h) (matched : Matches B (matrix (k + 1) word) root)
    (threshold : ℤ) (coeff : Label (k + 1) → Label (k + 1) → ℤ) :
    compactWeightedTerm B (List.ofFn root) (matrix (k + 1) word) (n - (k + 1) : ℕ) threshold coeff =
      rootedSampleTerm (r := 2) B root (raw n word threshold coeff) := by
  rw [compactWeightedTerm_eq B root _ matched]
  apply rootedCutTerm_eq_sample
  intro outer
  let e := (executableSplit (k + 1) 2 (Fin h)).symm ⟨root, outer⟩
  have he : splitSample (k + 1) 2 (Fin h) e = ⟨root, outer⟩ :=
    (executableSplit (k + 1) 2 (Fin h)).apply_symm_apply _
  have hr : (Fin.castAddEmb 2).trans e = root := by rw [← splitSample_fst, he]
  have hi (i : Fin (k + 1)) : e ((Fin.castAddEmb 2) i) = root i :=
    congrArg (fun e : Fin (k + 1) ↪ Fin h => e i) hr
  have ho (i : Fin 2) : e (Fin.natAdd (k + 1) i) = (outer i).1 := by
    rw [← splitSample_snd_val, he]
  have hm : rootMatches word (sample (sample B e) (Fin.castAddEmb 2)) := by
    rw [sample_sample, hr]
    exact matched
  change raw n word threshold coeff (sample B e) = _
  simp only [raw, hm, if_true, sampleCut, hostWeight_sample, hr, hi, ho]

end Erdos23Catalogue.PinnedWeightedRows
