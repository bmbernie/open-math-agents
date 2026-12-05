import IndependentCoreMask
import IndependentCoreRows

/-! Transfer a checked core certificate from a numbered core to the original graph. -/

namespace N5Reduction.IndependentCoreMask

open Finset Erdos23Enumeration
open scoped Classical

theorem sum_labels {b : ℕ} {T : Finset V} (label : Fin b ≃ ↥T) (f : V → ℕ) :
    (∑ i : Fin b, f (label i)) = ∑ x ∈ T, f x :=
  (label.sum_comp (fun x => f x)).trans (sum_coe_sort T f)

noncomputable def maskOf {b : ℕ} {T : Finset V} (label : Fin b ≃ ↥T) (I : Finset V) : ℕ :=
  encodeMask b (fun i => if h : i < b then decide ((label ⟨i, h⟩ : V) ∈ I) else false)

theorem maskOf_bit {b : ℕ} {T : Finset V} (label : Fin b ≃ ↥T) (I : Finset V) (i : Fin b) :
    (maskOf label I).testBit i.val = decide ((label i : V) ∈ I) := by
  rw [maskOf, testBit_encodeMask, decide_eq_true i.isLt, Bool.true_and, dif_pos i.isLt]

noncomputable def colorOf {b : ℕ} {T : Finset V} (label : Fin b ≃ ↥T) (colors : ℕ) : Col :=
  fun x => if hx : x ∈ T then if colors.testBit (label.symm ⟨x, hx⟩).val then 1 else 0 else 0

theorem colorOf_label {b : ℕ} {T : Finset V} (label : Fin b ≃ ↥T) (colors : ℕ) (i : Fin b) :
    colorOf label colors (label i) = if colors.testBit i.val then 1 else 0 := by
  simp [colorOf, (label i).property]

theorem ones_maskOf {b : ℕ} {T I : Finset V} (label : Fin b ≃ ↥T) (inside : I ⊆ T) :
    Erdos23Profile.ones b (maskOf label I) = I.card := by
  simp_rw [Erdos23Profile.ones_eq_sum, maskOf_bit, decide_eq_true_eq]
  rw [sum_labels label (fun x => if x ∈ I then 1 else 0), ← card_filter]
  congr 1
  ext x
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨inside h, h⟩⟩

theorem ones_colored {b : ℕ} {T I : Finset V} (label : Fin b ≃ ↥T) (inside : I ⊆ T)
    (colors : ℕ) : Erdos23Profile.ones b (maskOf label I &&& colors) =
      (I.filter (fun x => colorOf label colors x = 1)).card := by
  rw [Erdos23Profile.ones_eq_sum]
  have eq : (∑ i : Fin b, if (maskOf label I &&& colors).testBit i.val then (1 : ℕ) else 0) =
      ∑ i : Fin b, if ((label i : V) ∈ I ∧ colorOf label colors (label i) = 1) then 1 else 0 := by
    apply sum_congr rfl
    intro i _
    rw [Nat.testBit_and, maskOf_bit, colorOf_label]
    cases colors.testBit i.val <;> simp
  rw [eq, sum_labels label (fun x => if x ∈ I ∧ colorOf label colors x = 1 then 1 else 0), ← card_filter]
  congr 1
  ext x
  simp only [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨inside h.1, h⟩⟩

private theorem ones_other_color {b : ℕ} {T I : Finset V} (label : Fin b ≃ ↥T) (inside : I ⊆ T)
    (colors : ℕ) : Erdos23Profile.ones b (maskOf label I &&& ((2 ^ b - 1) ^^^ colors)) =
      (I.filter (fun x => colorOf label colors x = 0)).card := by
  rw [ones_colored label inside]
  congr 1
  ext x
  by_cases hx : x ∈ I
  · have ht := inside hx
    let i := label.symm ⟨x, ht⟩
    have bit (mask : ℕ) : colorOf label mask x = if mask.testBit i.val then 1 else 0 := by
      simp [colorOf, ht, i]
    simp only [mem_filter, hx, true_and, bit]
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true i.isLt, Bool.true_xor]
    cases colors.testBit i.val <;> decide
  · simp [hx]

theorem degree_labels {b word : ℕ} {T : Finset V} (G : SimpleGraph V)
    (label : Fin b ≃ ↥T) (adjacency : ∀ i j : Fin b,
      decide (G.Adj (label i) (label j)) = matrix b word i j) (i : Fin b) :
    degree (matrix b word) i = ∑ y ∈ T, w G (label i) y := by
  unfold degree
  simp only [← adjacency, decide_eq_true_eq]
  exact sum_labels label (w G (label i))

theorem orderedEdges_labels {b word : ℕ} {T : Finset V} (G : SimpleGraph V)
    (label : Fin b ≃ ↥T) (adjacency : ∀ i j : Fin b,
      decide (G.Adj (label i) (label j)) = matrix b word i j) :
    orderedEdges (matrix b word) = total (w G) T := by
  simp only [orderedEdges, degree_labels G label adjacency, total]
  exact sum_labels label (fun x => ∑ y ∈ T, w G x y)

private theorem core_loss_labels {b word : ℕ} {T : Finset V} (G : SimpleGraph V)
    (label : Fin b ≃ ↥T) (adjacency : ∀ i j : Fin b,
      decide (G.Adj (label i) (label j)) = matrix b word i j) (colors : ℕ) :
    2 * Erdos23Profile.maskLoss b word colors = loss G (colorOf label colors) T := by
  let D : AdjMatrix b := fun i j => matrix b word i j && (colors.testBit i.val == colors.testBit j.val)
  have symmetric : Symmetric D := by
    intro i j
    simp only [D, matrix, adj_symm word i.val j.val]
    cases colors.testBit i.val <;> cases colors.testBit j.val <;> rfl
  have loopless : Loopless D := by
    intro i
    simp [D, matrix, adj]
  have counts : orderedEdges D = loss G (colorOf label colors) T := by
    unfold orderedEdges degree loss total
    simp_rw [← sum_labels label]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases ha : G.Adj (label i) (label j) <;>
      cases hi : colors.testBit i.val <;> cases hj : colors.testBit j.val <;>
      simp [D, mono, w, colorOf_label, ← adjacency, ha, hi, hj]
  change 2 * (orderedEdges D / 2) = _
  rw [Nat.mul_comm 2, Nat.div_mul_cancel (even_orderedEdges D symmetric loopless), counts]

private noncomputable def Row.toGraph {b : ℕ} {T : Finset V} (label : Fin b ≃ ↥T) :
    Row b → CoreProfileRow T
  | .cut colors => .cut (colorOf label colors)
  | .degreeUpper i => .degreeUpper (label i)
  | .edgesLower => .edgesLower

private theorem row_value {b word cap lo : ℕ} (G : SimpleGraph V) (S I : Finset V) (inside : I ⊆ Sᶜ)
    (label : Fin b ≃ ↥(Sᶜ : Finset V)) (adjacency : ∀ i j : Fin b,
      decide (G.Adj (label i) (label j)) = matrix b word i j) (row : Row b) :
    (row.toGraph label).value G S cap lo I =
      2 * ((S.card : ℤ) * row.coefficient (maskOf label I) + row.offset lo cap word) := by
  cases row with
  | cut colors =>
    have h : (loss G (colorOf label colors) Sᶜ : ℤ) =
        2 * (Erdos23Profile.maskLoss b word colors : ℤ) := by
      exact_mod_cast (core_loss_labels G label adjacency colors).symm
    simp only [Row.toGraph, CoreProfileRow.value, Row.coefficient, Row.offset,
      ones_other_color label inside colors, ones_colored label inside colors, h, Nat.cast_min]
    rw [min_comm (↑((I.filter fun y => colorOf label colors y = 1).card) : ℤ)]
    ring
  | degreeUpper i =>
    simp only [Row.toGraph, CoreProfileRow.value, Row.coefficient, Row.offset,
      maskOf_bit, decide_eq_true_eq, degree_labels G label adjacency]
    ring
  | edgesLower =>
    have symmetric : Symmetric (matrix b word) := fun i j => adj_symm word i.val j.val
    have loopless : Loopless (matrix b word) := by intro i; simp [matrix, adj]
    have h : 2 * Erdos23Profile.maskEdges b word = total (w G) Sᶜ := by
      rw [Erdos23Profile.maskEdges, Nat.mul_comm 2, Nat.div_mul_cancel (even_orderedEdges _ symmetric loopless),
        orderedEdges_labels G label adjacency]
    have h' : (total (w G) Sᶜ : ℤ) = 2 * (Erdos23Profile.maskEdges b word : ℤ) := by exact_mod_cast h.symm
    simp only [Row.toGraph, CoreProfileRow.value, Row.coefficient, Row.offset, ones_maskOf label inside, h']
    ring

/-- A certified word for the complementary core rules out a cut obstruction. -/
theorem eliminates {b word cap lo minDegree : ℕ} (G : SimpleGraph V) (S : Finset V)
    (label : Fin b ≃ ↥(Sᶜ : Finset V)) (adjacency : ∀ i j : Fin b,
      decide (G.Adj (label i) (label j)) = matrix b word i j)
    (ht : G.CliqueFree 3) (nonempty : S.Nonempty)
    (independent : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (degreeBound : ∀ x, G.degree x ≤ cap) (degreeLower : ∀ x ∈ S, minDegree ≤ G.degree x)
    (edgeBound : lo ≤ G.edgeFinset.card) (bad : ∀ c, 52 ≤ loss G c univ) (rows : List (Term b))
    (verified : verifies lo cap minDegree S.card word rows = true) : False := by
  let concrete := rows.map fun term => (term.weight, term.row.toGraph label)
  apply coreProfileCertificate_eliminates G S ht nonempty independent degreeBound degreeLower edgeBound bad concrete
  intro I inside ind hmin hmax
  have hind : Erdos23Profile.independentMask b word (maskOf label I) := by
    intro i j hi hj
    simp only [maskOf_bit, decide_eq_true_eq] at hi hj
    change matrix b word i j = false
    rw [← adjacency]
    exact decide_eq_false (ind _ hi _ hj)
  have fit : maskOf label I < 2 ^ b := encodeMask_lt _ _
  have negative := score_negative verified fit hind
    (by simpa only [ones_maskOf label inside] using hmin)
    (by simpa only [ones_maskOf label inside] using hmax)
  have factor (xs : List ℤ) : (xs.map fun x => 2 * x).sum = 2 * xs.sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [List.sum_cons, ih, mul_add]
  have totalScore : (concrete.map fun (weight, row) => (weight : ℤ) * row.value G S cap lo I).sum =
      2 * score S.card rows (maskOf label I) := by
    simp only [score, ← factor, concrete, List.map_map, Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro term hterm
    rw [row_value G S I inside label adjacency term.row, offsets_verified verified hterm]
    ring
  rw [totalScore]
  exact mul_neg_of_pos_of_neg (by decide) negative

end N5Reduction.IndependentCoreMask
