import DegreeFourStarGramExec

/-! Evaluate the linear two-outside-vertex rows with shared profile codes. -/

namespace Erdos23Catalogue.DegreeFourStarCoverage

open Erdos23Enumeration Erdos23Finite Finset PinnedWeightedRows

structure LocalCoefficients (k : ℕ) where
  base : ℤ
  linear : (Fin (k + 1) → Bool) → ℤ
  pair : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) → Bool → ℤ

def LocalCoefficients.raw {k : ℕ} (c : LocalCoefficients k) (n word : ℕ) : AdjMatrix (k + 3) → ℤ :=
  PinnedLocalSampling.raw n word c.base c.linear c.pair

def LocalCoefficients.eval {k : ℕ} (c : LocalCoefficients k) (remaining : ℤ)
    (left right : ℕ) (edge : Bool) : ℤ :=
  c.base + remaining * c.linear (decodeProfile left) +
    remaining * (remaining - 1) * c.pair (decodeProfile left) (decodeProfile right) edge

private def bankKeys {h : ℕ} (B : AdjMatrix h) (root : List (Fin h)) : List (ℕ × ℕ × Bool) :=
  let bank := (compactOutside root).map fun v => (v, compactProfileCode B root v)
  bank.flatMap fun (x, left) => (bank.filter fun y => x != y.1).map fun (y, right) => (left, right, B x y)

private theorem bankKeys_eq {h : ℕ} (B : AdjMatrix h) (root : List (Fin h)) :
    bankKeys B root = (compactPairs root).map fun (x,y) =>
      (compactProfileCode B root x, compactProfileCode B root y, B x y) := by
  change _ = ((compactOutside root).flatMap fun x =>
    ((compactOutside root).filter fun y => x != y).map fun y => (x,y)).map _
  simp only [bankKeys, List.flatMap_map, Function.comp_def, List.filter_map, List.map_map,
    List.map_flatMap]

def LocalCoefficients.compactTerm {h k : ℕ} (c : LocalCoefficients k) (n : ℕ)
    (B : AdjMatrix h) (root : List (Fin h)) : ℤ :=
  ((bankKeys B root).map fun (left, right, edge) => c.eval (n - (k + 1) : ℕ) left right edge).sum

private theorem compactTerm_eq {h k : ℕ} (c : LocalCoefficients k) (n word : ℕ)
    (B : AdjMatrix h) (r : Fin (k + 1) ↪ Fin h) (matched : Matches B (matrix (k + 1) word) r) :
    c.compactTerm n B (List.ofFn r) = rootedSampleTerm (r := 2) B r (c.raw n word) := by
  let _ := unusedFintype r
  unfold LocalCoefficients.compactTerm rootedSampleTerm
  rw [bankKeys_eq, List.map_map, sum_compactPairs, sumSamples_eq]
  apply sum_congr rfl
  intro outer _
  let full := (executableSplit (k + 1) 2 (Fin h)).symm ⟨r, outer⟩
  have fs : splitSample (k + 1) 2 (Fin h) full = ⟨r, outer⟩ :=
    (executableSplit (k + 1) 2 (Fin h)).apply_symm_apply ⟨r, outer⟩
  have root : (Fin.castAddEmb 2).trans full = r := by rw [← splitSample_fst, fs]
  have vertices (i : Fin 2) : full (Fin.natAdd (k + 1) i) = (outer i).1 := by
    rw [← splitSample_snd_val, fs]
  have check : rootMatches word (sample B r) := matched
  change c.eval _ (compactProfileCode B (List.ofFn r) (outer 0).1)
    (compactProfileCode B (List.ofFn r) (outer 1).1) (B (outer 0).1 (outer 1).1) =
    c.raw n word (sample B full)
  simp only [LocalCoefficients.raw, PinnedLocalSampling.raw, sample_sample, rootProfile_sample,
    compactProfileCode_ofFn, decodeProfile_code, root, vertices, check, if_true,
    LocalCoefficients.eval, sample]

structure LocalRow (n h : ℕ) (context : AdjMatrix n → Fin n → Prop) (k word : ℕ) where
  source : SupportedRow n h context
  size : source.order = k + 2
  coeff : LocalCoefficients k
  valid : ∀ B, source.raw (size.symm ▸ B) = coeff.raw n word B

def LocalRow.prepared {n h k word : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (row : LocalRow n h context k word) : PreparedRow n h context where
  source := row.source
  rootOrder := k
  word := word
  evaluateAt B root := row.coeff.compactTerm n B root
  evaluate_eq B := by
    rw [pinnedCompactTermSum_eq_on B word _ _ (fun e matched => compactTerm_eq row.coeff n word B e matched)]
    rw [pinnedRootTermSum_eq (r := 2) B word (row.coeff.raw n word) ?_ _ (fun _ _ => rfl)]
    · exact (pinnedSampleSum_congr_rootOrder B row.size (row.source.raw) (row.coeff.raw n word) row.valid).symm
    · intro C hm
      simp [LocalCoefficients.raw, PinnedLocalSampling.raw, hm]

def weightedLocalCoefficients {k : ℕ} (word : ℕ) (threshold : ℤ)
    (coeff : Label (k + 1) → Label (k + 1) → ℤ) : LocalCoefficients k :=
  ⟨weightBase (matrix (k + 1) word) coeff - threshold, weightLinear coeff, weightPair coeff⟩

theorem weightedRaw_eq_local {k : ℕ} (n word : ℕ) (threshold : ℤ)
    (coeff : Label (k + 1) → Label (k + 1) → ℤ) :
    PinnedWeightedRows.raw n word threshold coeff = (weightedLocalCoefficients word threshold coeff).raw n word := by
  funext B
  let r := Fin.castAddEmb 2 (n := k + 1)
  let outer := Fin.natAdd (k + 1) (m := 2)
  have rootLabel (i : Fin (k + 1)) : hostLabel (k := k + 1) (r := 2) B (r i) = .inl i := by
    unfold hostLabel
    rw [dif_pos (show (r i).val < k + 1 from i.isLt)]
    rfl
  have outerLabel (i : Fin 2) : hostLabel (k := k + 1) (r := 2) B (outer i) =
      .inr (rootProfile B r (outer i)) := by
    have no : ¬ (outer i).val < k + 1 := by
      change ¬ k + 1 + i.val < k + 1
      omega
    simp [hostLabel, no, r]
  unfold PinnedWeightedRows.raw LocalCoefficients.raw PinnedLocalSampling.raw
  change (if rootMatches word (sample B r) then _ else 0) = (if rootMatches word (sample B r) then _ else 0)
  by_cases matched : rootMatches word (sample B r)
  · rw [if_pos matched, if_pos matched]
    have adj (i j : Fin (k + 1)) : B (r i) (r j) = matrix (k + 1) word i j := matched i j
    let amount : ℤ := (n - (k + 1) : ℕ)
    change sampleCut amount threshold (hostWeight coeff B) r (outer 0) (outer 1) =
      weightBase (matrix (k + 1) word) coeff - threshold +
      amount * weightLinear coeff (rootProfile B r (outer 0)) + amount * (amount - 1) *
        weightPair coeff (rootProfile B r (outer 0)) (rootProfile B r (outer 1)) (B (outer 0) (outer 1))
    simp only [sampleCut, hostWeight, rootLabel, outerLabel, adj, weightBase, weightLinear, weightPair, rootProfile]
    have identity (base linear pair threshold amount : ℤ) :
        base + 2 * amount * linear + amount * (amount - 1) * pair - threshold =
          base - threshold + amount * (2 * linear) + amount * (amount - 1) * pair := by ring
    exact identity _ _ _ _ _
  · rw [if_neg matched, if_neg matched]

def LocalRow.ofWeighted {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (row : SupportedRow n h context) (order : row.order = k + 2) (word : ℕ) (threshold : ℤ)
    (coeff : Label (k + 1) → Label (k + 1) → ℤ)
    (agrees : ∀ B, row.raw (order.symm ▸ B) = PinnedWeightedRows.raw n word threshold coeff B) :
    LocalRow n h context k word :=
  ⟨row, order, weightedLocalCoefficients word threshold coeff,
    fun B => (agrees B).trans (congrFun (weightedRaw_eq_local n word threshold coeff) B)⟩

abbrev LocalKey := ℕ × ℕ × Bool

def localKeyIndex (key : LocalKey) : ℕ := 31 * key.1 + 2 * key.2.1 + key.2.2.toNat

def localCoefficient {n h k word : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (rows : List (ℕ × LocalRow n h context k word)) (key : LocalKey) : ℤ :=
  (rows.map fun (w, row) => (w : ℤ) * row.coeff.eval (n - (k + 1) : ℕ) key.1 key.2.1 key.2.2).sum

private theorem sum_map_mul {α : Type*} (xs : List α) (f : α → ℤ) (c : ℤ) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private theorem sum_map_add {α : Type*} (xs : List α) (f g : α → ℤ) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc, add_left_comm]

private theorem sum_map_switch {α β : Type*} (xs : List α) (ys : List β) (f : α → β → ℤ) :
    (xs.map fun x => (ys.map (f x)).sum).sum = (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, sum_map_add]

def localBaseCoefficient {n h k word : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (rows : List (ℕ × LocalRow n h context k word)) : ℤ :=
  (rows.map fun (weight, row) => (weight : ℤ) * row.coeff.base).sum

def localCoefficientWithBase {n h k word : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (rows : List (ℕ × LocalRow n h context k word)) (base : ℤ) (key : LocalKey) : ℤ :=
  let remaining : ℤ := (n - (k + 1) : ℕ)
  let left := decodeProfile key.1
  let right := decodeProfile key.2.1
  let linear := (rows.map fun (weight, row) => (weight : ℤ) * row.coeff.linear left).sum
  let pair := (rows.map fun (weight, row) => (weight : ℤ) * row.coeff.pair left right key.2.2).sum
  base + remaining * linear + remaining * (remaining - 1) * pair

theorem localCoefficientWithBase_eq {n h k word : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (rows : List (ℕ × LocalRow n h context k word)) (base : ℤ)
    (checked : base = localBaseCoefficient rows) : localCoefficientWithBase rows base = localCoefficient rows := by
  funext key
  simp only [localCoefficientWithBase, checked, localBaseCoefficient, ← sum_map_mul rows, ← sum_map_add,
    localCoefficient]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  unfold LocalCoefficients.eval
  ring

private theorem local_combined {n h k word : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (rows : List (ℕ × LocalRow n h context k word)) (B : AdjMatrix (h + 1))
    (roots : List (List (Fin (h + 1)))) :
    (((roots.flatMap (bankKeys B)).map (localCoefficient rows))).sum =
      (rows.map fun (w, row) => (w : ℤ) * (roots.map (row.coeff.compactTerm n B)).sum).sum := by
  unfold localCoefficient
  rw [sum_map_switch]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [sum_map_mul]
  simp only [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map]
  rfl

def RootSuppliedGroup.ofLocal {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (word : ℕ) (rows : List (ℕ × LocalRow n h context k word))
    (coefficient : LocalKey → ℤ) (correct : coefficient = localCoefficient rows) :
    RootSuppliedGroup n h context where
  rootOrder := k
  word := word
  rows := rows.map fun (w, row) => (w, row.prepared)
  evaluateWith B roots :=
    let left := h - (k + 2)
    (left.descFactorial left : ℤ) * Erd23Core.weightedScore
      ((roots.flatMap (bankKeys B)).map fun key => (key, 1)) coefficient 8 localKeyIndex
  evaluateWith_eq B roots perm := by
    simp only [correct, weightedScore_asSum, List.map_map, Function.comp_def, one_mul]
    rw [local_combined]
    simp only [evalPreparedRows, List.map_map, Function.comp_def]
    rw [← sum_map_mul rows]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    have same := (perm.map (p.2.coeff.compactTerm n B)).sum_eq
    simp only [LocalRow.prepared, PreparedRow.evaluate, pinnedCompactTermSum, p.2.size]
    rw [same]
    ring

abbrev LocalMemo := Array (List (LocalKey × ℤ))

def memoLocal (memo : LocalMemo) (exactCoefficient : LocalKey → ℤ) (key : LocalKey) : ℤ :=
  ((memo[localKeyIndex key % memo.size]?.getD []).lookup key).getD (exactCoefficient key)

def checkLocalMemo (memo : LocalMemo) (exactCoefficient : LocalKey → ℤ) : Bool :=
  memo.toList.all fun bucket => bucket.all fun (key, value) => decide (value = exactCoefficient key)

private theorem lookup_mem {key : LocalKey} {value : ℤ} {bucket : List (LocalKey × ℤ)}
    (found : bucket.lookup key = some value) : (key, value) ∈ bucket := by
  induction bucket with
  | nil => simp at found
  | cons entry rest ih =>
    obtain ⟨other, v⟩ := entry
    by_cases same : key = other
    · simp [List.lookup, same] at found ⊢
      exact Or.inl found.symm
    · have ne : (key == other) = false := by
        cases h : key == other with
        | false => rfl
        | true => exact False.elim (same (beq_iff_eq.mp h))
      simp [List.lookup, same, ne] at found ⊢
      exact ih found

theorem memoLocal_eq {memo : LocalMemo} {exactCoefficient : LocalKey → ℤ}
    (checked : checkLocalMemo memo exactCoefficient = true) : memoLocal memo exactCoefficient = exactCoefficient := by
  funext key
  let i := localKeyIndex key % memo.size
  by_cases bound : i < memo.size
  · simp only [memoLocal, ← show i = localKeyIndex key % memo.size from rfl,
      Array.getElem?_eq_getElem bound, Option.getD_some]
    cases hvalue : memo[i].lookup key with
    | none => rfl
    | some value =>
      have bucket := List.all_eq_true.mp checked memo[i] (Array.getElem_mem_toList bound)
      have good := List.all_eq_true.mp bucket (key, value) (lookup_mem hvalue)
      exact of_decide_eq_true good
  · have empty : memo[i]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt bound)
    simp [memoLocal, ← show i = localKeyIndex key % memo.size from rfl, empty]

def memoGram (memo : LocalMemo) (rows : GramRows) (a b : ℕ) : ℤ :=
  memoLocal memo (fun key => gramCoeff rows key.1 key.2.1) (a, b, false)

theorem memoGram_eq {memo : LocalMemo} {rows : GramRows}
    (checked : checkLocalMemo memo (fun key => gramCoeff rows key.1 key.2.1) = true) :
    memoGram memo rows = gramCoeff rows := by
  funext a b
  simp only [memoGram, memoLocal_eq checked]

/-- The list of oriented pairs indexed by their adjacency to the roots. -/
def localPairKeys {h : ℕ} (B : AdjMatrix h) (root : List (Fin h)) : List LocalKey :=
  bankKeys B root

theorem localPairKeys_eq {h : ℕ} (B : AdjMatrix h) (root : List (Fin h)) :
    localPairKeys B root = (compactPairs root).map fun (x,y) =>
      (compactProfileCode B root x, compactProfileCode B root y, B x y) :=
  bankKeys_eq B root

/-- The local evaluator without its internal weighted-key aggregation. -/
theorem RootSuppliedGroup.ofLocal_evaluateWith_eq_sum
    {n h k word : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (rows : List (ℕ × LocalRow n h context k word))
    (coeff : LocalKey → ℤ) (correct : coeff = localCoefficient rows)
    (B : AdjMatrix (h + 1)) (roots : List (List (Fin (h + 1)))) :
    (RootSuppliedGroup.ofLocal word rows coeff correct).evaluateWith B roots =
      ((h - (k + 2)).descFactorial (h - (k + 2)) : ℤ) *
        (roots.map fun root => ((localPairKeys B root).map coeff).sum).sum := by
  simp [RootSuppliedGroup.ofLocal, localPairKeys, weightedScore_asSum, List.map_map,
    List.map_flatten, List.flatMap, List.sum_flatten, Function.comp_def]

end Erdos23Catalogue.DegreeFourStarCoverage
