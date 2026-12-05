import DegreeFourStarRows
import CompactMomentTwo

/-! Evaluate degree-four rows only at their matching roots. -/

namespace Erdos23Catalogue.DegreeFourStarCoverage

open Erdos23Enumeration Erdos23Finite Finset

def pinnedRootTermSum {h k : ℕ} (B : AdjMatrix (h + 1)) (word : ℕ)
    (evaluate : (Fin (k + 1) ↪ Fin (h + 1)) → ℤ) : ℤ :=
  (@univ _ (matchingFintype B (k + 1) (matrix (k + 1) word))).sum fun e =>
    if e.1 0 = 0 then evaluate e.1 else 0

def pinnedCompactTermSum {h k : ℕ} (B : AdjMatrix (h + 1)) (word : ℕ)
    (evaluate : List (Fin (h + 1)) → ℤ) : ℤ :=
  ((pinnedCompactRootLists B (matrix (k + 1) word) 0).map evaluate).sum

theorem pinnedCompactTermSum_eq {h k : ℕ} (B : AdjMatrix (h + 1)) (word : ℕ)
    (evaluate : List (Fin (h + 1)) → ℤ) (term : (Fin (k + 1) ↪ Fin (h + 1)) → ℤ)
    (eq : ∀ e : Fin (k + 1) ↪ Fin (h + 1), evaluate (List.ofFn e) = term e) :
    pinnedCompactTermSum (k := k) B word evaluate = pinnedRootTermSum B word term := by
  unfold pinnedCompactTermSum pinnedRootTermSum
  rw [sum_pinnedCompactRootLists]
  simp only [eq]

theorem pinnedCompactTermSum_eq_on {h k : ℕ} (B : AdjMatrix (h + 1)) (word : ℕ)
    (evaluate : List (Fin (h + 1)) → ℤ) (term : (Fin (k + 1) ↪ Fin (h + 1)) → ℤ)
    (eq : ∀ e : Fin (k + 1) ↪ Fin (h + 1), Matches B (matrix (k + 1) word) e →
      evaluate (List.ofFn e) = term e) :
    pinnedCompactTermSum (k := k) B word evaluate = pinnedRootTermSum B word term := by
  unfold pinnedCompactTermSum pinnedRootTermSum
  rw [sum_pinnedCompactRootLists]
  apply sum_congr rfl
  intro root _
  rw [eq root.1 root.2]

theorem pinnedRootTermSum_eq {h k r : ℕ} (B : AdjMatrix (h + 1)) (word : ℕ)
    (raw : AdjMatrix ((k + 1) + r) → ℤ)
    (zero : ∀ C, ¬ rootMatches word (sample C (Fin.castAddEmb r)) → raw C = 0)
    (evaluate : (Fin (k + 1) ↪ Fin (h + 1)) → ℤ)
    (evaluate_eq : ∀ e, Matches B (matrix (k + 1) word) e → evaluate e = rootedSampleTerm B e raw) :
    pinnedRootTermSum B word evaluate =
      ∑ e : Fin ((k + 1) + r) ↪ Fin (h + 1),
        if e ⟨0, by omega⟩ = 0 then raw (sample B e) else 0 := by
  classical
  let split := executableSplit (k + 1) r (Fin (h + 1))
  let inner (e : Fin (k + 1) ↪ Fin (h + 1)) (a : Fin r ↪ ↥(Set.range e)ᶜ) :=
    raw (sample B (split.symm ⟨e, a⟩))
  let canonical (e : Fin (k + 1) ↪ Fin (h + 1)) : Fintype (Fin r ↪ ↥(Set.range e)ᶜ) :=
    inferInstance
  let term (e : Fin (k + 1) ↪ Fin (h + 1)) := if e 0 = 0 then ∑ a, inner e a else 0
  have leftSum : pinnedRootTermSum B word evaluate =
      (@univ _ (matchingFintype B (k + 1) (matrix (k + 1) word))).sum (fun e => term e.1) := by
    unfold pinnedRootTermSum
    apply sum_congr rfl
    intro root _
    rw [evaluate_eq _ root.2]
    by_cases hr : root.1 0 = 0
    · simp only [rootedSampleTerm, term, hr, if_true]
      let computed := @sampleFintype ↥(Set.range root.1)ᶜ (unusedFintype root.1) inferInstance r
      exact congrArg (fun inst => (@univ _ inst).sum (inner root.1))
        (Subsingleton.elim computed (canonical root.1))
    · simp [term, hr]
  have rightSum : (∑ e : Fin ((k + 1) + r) ↪ Fin (h + 1),
        if e ⟨0, by omega⟩ = 0 then raw (sample B e) else 0) = ∑ e, term e := by
    let gate (p : Σ e : Fin (k + 1) ↪ Fin (h + 1), Fin r ↪ ↥(Set.range e)ᶜ) :=
      if p.1 0 = 0 then inner p.1 p.2 else 0
    calc
      _ = ∑ e : Fin ((k + 1) + r) ↪ Fin (h + 1), gate (split e) := by
        apply sum_congr rfl
        intro e _
        have hprefix : (split e).1 0 = e ⟨0, by omega⟩ := rfl
        have same : split.symm ⟨(split e).1, (split e).2⟩ = e := split.symm_apply_apply e
        simp only [gate, inner, hprefix, same]
      _ = ∑ p, gate p := split.sum_comp gate
      _ = _ := by
        rw [Fintype.sum_sigma]
        apply sum_congr rfl
        intro e _
        by_cases he : e 0 = 0 <;> simp [gate, term, he]
  have hzero (e : Fin (k + 1) ↪ Fin (h + 1)) (hm : ¬ Matches B (matrix (k + 1) word) e) :
      term e = 0 := by
    unfold term
    split
    · apply sum_eq_zero
      intro a _
      apply zero
      intro ha
      apply hm
      have hprefix : (Fin.castAddEmb r).trans (split.symm ⟨e, a⟩) = e := by
        rw [← splitSample_fst, show split = splitSample (k + 1) r (Fin (h + 1)) from rfl,
          Equiv.apply_symm_apply]
      change ∀ i j, sample B e i j = matrix (k + 1) word i j
      rw [← hprefix, ← sample_sample]
      exact ha
    · rfl
  rw [leftSum, rightSum]
  let selected := (univ : Finset (Fin (k + 1) ↪ Fin (h + 1))).filter (Matches B (matrix (k + 1) word))
  calc
    _ = selected.sum term := (Finset.sum_subtype selected (by simp [selected]) term).symm
    _ = _ := Finset.sum_filter_of_ne (p := Matches B (matrix (k + 1) word))
      (fun e _ hne => by by_contra hm; exact hne (hzero e hm))

structure PreparedRow (n h : ℕ) (context : AdjMatrix n → Fin n → Prop) where
  source : SupportedRow n h context
  rootOrder : ℕ
  word : ℕ
  evaluateAt : AdjMatrix (h + 1) → List (Fin (h + 1)) → ℤ
  evaluate_eq (B : AdjMatrix (h + 1)) :
    pinnedCompactTermSum (k := rootOrder) B word (evaluateAt B) =
      pinnedSampleSum 0 (fun e => source.raw (sample B e))

def PreparedRow.evaluate {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (row : PreparedRow n h context) (B : AdjMatrix (h + 1)) : ℤ :=
  pinnedCompactTermSum (k := row.rootOrder) B row.word (row.evaluateAt B)

private def listMatrix {h k : ℕ} (B : AdjMatrix (h + 1)) (vertices : List (Fin (h + 1))) :
    AdjMatrix k :=
  fun x y => B (vertices[x.val]?.getD 0) (vertices[y.val]?.getD 0)

private theorem listMatrix_ofFn {h k : ℕ} (B : AdjMatrix (h + 1)) (e : Fin k ↪ Fin (h + 1)) :
    listMatrix B (List.ofFn e) = sample B e := by
  funext i j
  simp only [listMatrix, sample, List.getElem?_ofFn, dif_pos i.isLt, dif_pos j.isLt, Option.getD_some]

def compactSampleTwo {h k : ℕ} (B : AdjMatrix (h + 1)) (root : List (Fin (h + 1)))
    (raw : AdjMatrix (k + 2) → ℤ) : ℤ :=
  ((compactPairs root).map fun p => raw (listMatrix B (root ++ [p.1, p.2]))).sum

theorem compactSampleTwo_eq {h k : ℕ} (B : AdjMatrix (h + 1)) (root : Fin k ↪ Fin (h + 1))
    (raw : AdjMatrix (k + 2) → ℤ) :
    compactSampleTwo B (List.ofFn root) raw = rootedSampleTerm (r := 2) B root raw := by
  let _ := unusedFintype root
  unfold compactSampleTwo rootedSampleTerm
  rw [sum_compactPairs, sumSamples_eq]
  apply sum_congr rfl
  intro outer _
  let e := (executableSplit k 2 (Fin (h + 1))).symm ⟨root, outer⟩
  have full : (e : Fin (k + 2) → Fin (h + 1)) = Fin.append root (fun i : Fin 2 => (outer i).1) := by
    funext i
    change AnchoredSampling.append root outer i = Fin.append root (fun j : Fin 2 => (outer j).1) i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    cases j <;> simp
  change raw (listMatrix B (List.ofFn root ++ [(outer 0).1, (outer 1).1])) =
    raw (sample B e)
  rw [← listMatrix_ofFn, full, List.ofFn_fin_append]
  rfl

private theorem codeBound_two (k : ℕ) : FlagCodeBound k 2 (2 ^ k * 2 ^ k * 2) := by
  intro profiles B
  have hi : profileCode (profiles 0) < 2 ^ k := encodeMask_lt k _
  have hj : profileCode (profiles 1) < 2 ^ k := encodeMask_lt k _
  have edge : (B 0 1).toNat ≤ 1 := by cases B 0 1 <;> decide
  unfold smallFlagCode
  apply lt_of_le_of_lt (min_le_left _ _)
  change (profileCode (profiles 0) * 2 ^ k + profileCode (profiles 1)) * 2 +
    (B 0 1).toNat < 2 ^ k * 2 ^ k * 2
  have q : (profileCode (profiles 0) + 1) * 2 ^ k ≤ 2 ^ k * 2 ^ k := by gcongr; omega
  rw [add_mul, one_mul] at q
  omega

private theorem compactMomentOne_eq {h k : ℕ} (n : ℕ) (B : AdjMatrix h) (e : Fin k ↪ Fin h)
    (table : List (ℕ × ℤ)) :
    compactMomentOneTerm n B (List.ofFn e) (fun a b => (table.lookup a).getD 0 * (table.lookup b).getD 0) =
      rootedMomentTerm (r := 1) n B e (smallFlagWeight table) := by
  rw [compactMomentOneTerm_eq, blockRootExec_eq_pairs, rootedMomentTerm_eq_pairs]
  rfl

private theorem compactMomentTwo_eq {h k : ℕ} (n : ℕ) (B : AdjMatrix h) (e : Fin k ↪ Fin h)
    (table : List (ℕ × ℤ)) :
    compactMomentTwoTerm n B (List.ofFn e) (fun a b => (table.lookup a).getD 0 * (table.lookup b).getD 0) =
      rootedMomentTerm (r := 2) n B e (smallFlagWeight table) := by
  rw [compactMomentTwoTerm_eq n B e (codeBound_two k), blockRootExec_eq_pairs, rootedMomentTerm_eq_pairs]
  rfl

private theorem pinnedSampleSum_congr_order {h s t : ℕ} (B : AdjMatrix (h + 1))
    (order : s = t) (f : AdjMatrix (s + 1) → ℤ) (g : AdjMatrix (t + 1) → ℤ)
    (agrees : ∀ C, f (order.symm ▸ C) = g C) :
    pinnedSampleSum 0 (fun e => f (sample B e)) = pinnedSampleSum 0 (fun e => g (sample B e)) := by
  subst s
  simp_rw [agrees]

theorem pinnedSampleSum_congr_rootOrder {h s t : ℕ} (B : AdjMatrix (h + 1))
    (order : s = t) (f : AdjMatrix (s + 1) → ℤ) (g : AdjMatrix (t + 1) → ℤ)
    (agrees : ∀ C, f (order.symm ▸ C) = g C) :
    pinnedSampleSum 0 (fun e => f (sample B e)) = pinnedSampleSum 0 (fun e => g (sample B e)) :=
  pinnedSampleSum_congr_order B order f g agrees

def prepareTwo {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (row : SupportedRow n h context) (order : row.order = k + 2) (word : ℕ)
    (raw : AdjMatrix (k + 3) → ℤ) (agrees : ∀ C, row.raw (order.symm ▸ C) = raw C)
    (zero : ∀ C, ¬ rootMatches word (sample C (Fin.castAddEmb 2)) → raw C = 0) :
    PreparedRow n h context where
  source := row
  rootOrder := k
  word := word
  evaluateAt B e := compactSampleTwo B e raw
  evaluate_eq B := by
    rw [pinnedCompactTermSum_eq B word _ _ (fun e => compactSampleTwo_eq B e raw)]
    rw [pinnedRootTermSum_eq (r := 2) B word raw zero _ (fun _ _ => rfl)]
    exact (pinnedSampleSum_congr_order B order row.raw raw agrees).symm

def prepareWeighted {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (row : SupportedRow n h context) (order : row.order = k + 2) (word : ℕ) (threshold : ℤ)
    (coeff : PinnedWeightedRows.Label (k + 1) → PinnedWeightedRows.Label (k + 1) → ℤ)
    (agrees : ∀ C, row.raw (order.symm ▸ C) = PinnedWeightedRows.raw n word threshold coeff C) :
    PreparedRow n h context where
  source := row
  rootOrder := k
  word := word
  evaluateAt B e := PinnedWeightedRows.compactWeightedTerm B e (matrix (k + 1) word)
    (n - (k + 1) : ℕ) threshold coeff
  evaluate_eq B := by
    let raw := PinnedWeightedRows.raw n word threshold coeff
    rw [pinnedCompactTermSum_eq_on B word _ _
      (fun e matched => PinnedWeightedRows.weightedTerm_eq_sample n word B e matched threshold coeff)]
    have zero (C : AdjMatrix ((k + 1) + 2)) (hm : ¬ rootMatches word (sample C (Fin.castAddEmb 2))) :
        raw C = 0 := by
      simp [raw, PinnedWeightedRows.raw, hm]
    rw [pinnedRootTermSum_eq (r := 2) B word raw zero _ (fun _ _ => rfl)]
    exact (pinnedSampleSum_congr_order B order row.raw raw agrees).symm

def prepareGramOne {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (fit : k + 2 ≤ h) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (table : List (ℕ × ℤ)) : PreparedRow n h context where
  source := ofGramOne fit word hd table
  rootOrder := k
  word := word
  evaluateAt B e :=
    compactMomentOneTerm n B e (fun a b => (table.lookup a).getD 0 * (table.lookup b).getD 0)
  evaluate_eq B := by
    unfold pinnedSampleSum
    rw [pinnedCompactTermSum_eq B word _ _ (fun e => compactMomentOne_eq n B e table)]
    apply pinnedRootTermSum_eq (r := 2) B word
    · intro C hm
      simp [ofGramOne, conditionedMomentExec, conditionedMoment, hm]
    · intro e matched
      exact rootedMomentTerm_eq_sample (r := 1) n B (matrix (k + 1) word) (smallFlagWeight table) e matched

def prepareGramTwo {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (fit : k + 4 ≤ h) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (table : List (ℕ × ℤ)) : PreparedRow n h context where
  source := ofGramTwo fit word hd table
  rootOrder := k
  word := word
  evaluateAt B e :=
    compactMomentTwoTerm n B e (fun a b => (table.lookup a).getD 0 * (table.lookup b).getD 0)
  evaluate_eq B := by
    unfold pinnedSampleSum
    rw [pinnedCompactTermSum_eq B word _ _ (fun e => compactMomentTwo_eq n B e table)]
    apply pinnedRootTermSum_eq (r := 4) B word
    · intro C hm
      simp [ofGramTwo, conditionedMomentExec, conditionedMoment, hm]
    · intro e matched
      exact rootedMomentTerm_eq_sample (r := 2) n B (matrix (k + 1) word) (smallFlagWeight table) e matched

def evalPreparedRows {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (rows : List (ℕ × PreparedRow n h context)) (B : AdjMatrix (h + 1)) : ℤ :=
  (rows.map fun (w, row) => (w : ℤ) * ((h - row.source.order).descFactorial (h - row.source.order) : ℤ) *
    row.evaluate B).sum

theorem evalPreparedRows_eq {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (rows : List (ℕ × PreparedRow n h context)) (B : AdjMatrix (h + 1)) :
    evalPreparedRows rows B = scoreRows (rows.map fun (w, row) => (w, row.source)) B := by
  rw [← scoreRowsExec_eq]
  induction rows with
  | nil => rfl
  | cons p rows ih =>
    obtain ⟨w, row⟩ := p
    simp only [evalPreparedRows, scoreRowsExec, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, PreparedRow.evaluate, row.evaluate_eq, pinnedSumSamples_eq]

structure PreparedGroup (n h : ℕ) (context : AdjMatrix n → Fin n → Prop) where
  rootOrder : ℕ
  word : ℕ
  rows : List (ℕ × PreparedRow n h context)
  sameRoot : rows.all (fun p => p.2.rootOrder == rootOrder && p.2.word == word) = true

def PreparedGroup.evaluate {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (group : PreparedGroup n h context) (B : AdjMatrix (h + 1)) : ℤ :=
  pinnedCompactTermSum (k := group.rootOrder) B group.word fun root =>
    (group.rows.map fun (w, row) => (w : ℤ) * ((h - row.source.order).descFactorial
      (h - row.source.order) : ℤ) * row.evaluateAt B root).sum

private theorem sum_map_mul_int {α : Type*} (xs : List α) (f : α → ℤ) (c : ℤ) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private theorem sum_map_add_int {α : Type*} (xs : List α) (f g : α → ℤ) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc, add_left_comm]

theorem PreparedGroup.evaluate_eq {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (group : PreparedGroup n h context) (B : AdjMatrix (h + 1)) :
    group.evaluate B = evalPreparedRows group.rows B := by
  obtain ⟨k, word, rows, same⟩ := group
  induction rows with
  | nil => simp [PreparedGroup.evaluate, evalPreparedRows, pinnedCompactTermSum]
  | cons p rows ih =>
    obtain ⟨w, row⟩ := p
    have split : (row.rootOrder = k ∧ row.word = word) ∧
        rows.all (fun p => p.2.rootOrder == k && p.2.word == word) = true := by
      simpa only [List.all_cons, Bool.and_eq_true, beq_iff_eq] using same
    have head := split.1
    simp only [PreparedGroup.evaluate, evalPreparedRows, List.map_cons, List.sum_cons,
      pinnedCompactTermSum, sum_map_add_int, sum_map_mul_int] at ih ⊢
    rw [ih split.2]
    obtain ⟨hk, hw⟩ := head
    subst k
    subst word
    rfl

def evalPreparedGroups {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (groups : List (PreparedGroup n h context)) (B : AdjMatrix (h + 1)) : ℤ :=
  (groups.map fun group => group.evaluate B).sum

private theorem evalPreparedRows_append {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (xs ys : List (ℕ × PreparedRow n h context)) (B : AdjMatrix (h + 1)) :
    evalPreparedRows (xs ++ ys) B = evalPreparedRows xs B + evalPreparedRows ys B := by
  simp [evalPreparedRows, List.map_append, List.sum_append]

theorem evalPreparedGroups_eq {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (groups : List (PreparedGroup n h context)) (B : AdjMatrix (h + 1)) :
    evalPreparedGroups groups B = evalPreparedRows (groups.flatMap (·.rows)) B := by
  induction groups with
  | nil => rfl
  | cons group groups ih =>
    simp only [evalPreparedGroups, List.map_cons, List.sum_cons, List.flatMap_cons,
      evalPreparedRows_append, group.evaluate_eq]
    rw [← ih]
    rfl

end Erdos23Catalogue.DegreeFourStarCoverage
