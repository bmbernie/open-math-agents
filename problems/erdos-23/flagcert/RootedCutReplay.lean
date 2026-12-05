import RootedEmbedding

/-! Evaluate a rooted cut by summing each part of the cut weight once. -/

namespace Erdos23Enumeration

open Finset Erdos23Finite

private def cutAggregate {V : Type*} [DecidableEq V] {k : ℕ}
    (R threshold : ℤ) (w : V → V → ℤ) (root : Fin k ↪ V) (U : Finset V) : ℤ :=
  let S : ℤ := U.card
  S * (S - 1) * ((∑ i, ∑ j, w (root i) (root j)) - threshold) +
    2 * R * (S - 1) * (∑ a ∈ U, ∑ i, w (root i) a) +
    R * (R - 1) * orderedPairSum U w

private theorem cutAggregate_eq {V : Type*} [DecidableEq V] {k : ℕ}
    (R threshold : ℤ) (w : V → V → ℤ) (root : Fin k ↪ V) (U : Finset V) :
    cutAggregate R threshold w root U = ∑ e : Fin 2 ↪ U, sampleCut R threshold w root (e 0) (e 1) := by
  rw [← orderedPairSum_eq_embeddingSum]
  let inner : ℤ := ∑ i, ∑ j, w (root i) (root j)
  let cross (a : V) : ℤ := ∑ i, w (root i) a
  let S : ℤ := U.card
  have linear (f g : V → V → ℤ) : orderedPairSum U (fun a b => f a b + g a b) =
      orderedPairSum U f + orderedPairSum U g := by simp [orderedPairSum, sum_add_distrib]
  have mul (t : ℤ) (f : V → V → ℤ) : orderedPairSum U (fun a b => t * f a b) =
      t * orderedPairSum U f := by simp [orderedPairSum, mul_sum]
  have left (f : V → ℤ) : orderedPairSum U (fun a _ => f a) =
      (S - 1) * ∑ a ∈ U, f a := by
    unfold orderedPairSum
    rw [mul_sum]
    apply sum_congr rfl
    intro a ha
    rw [sum_const, nsmul_eq_mul]
    congr 1
    have hn := card_erase_of_mem ha
    have hpos : 0 < U.card := card_pos.mpr ⟨a, ha⟩
    dsimp [S]
    omega
  symm
  calc
    _ = orderedPairSum U (fun a b => (inner - threshold) + 2 * R * cross a + R * (R - 1) * w a b) := by
      unfold orderedPairSum
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      unfold sampleCut inner cross
      ring
    _ = _ := by
      simp only [linear, mul, left, cutAggregate, sum_const, nsmul_eq_mul]
      change (S - 1) * (S * (inner - threshold)) + 2 * R * ((S - 1) * ∑ a ∈ U, cross a) +
        R * (R - 1) * orderedPairSum U w = _
      ring

/-- Evaluate one cut at a specified root by splitting its weight sum. -/
def rootedCutTerm {h k : ℕ} (root : Fin k ↪ Fin h)
    (R threshold : ℤ) (w : Fin h → Fin h → ℤ) : ℤ :=
  cutAggregate R threshold w root (unusedVertices root)

/-- Sum one ambient cut evaluation per matching root. -/
def rootedCutAggregate {h k : ℕ} (A : AdjMatrix h) (P : AdjMatrix k)
    (R threshold : ℤ) (w : (Fin k ↪ Fin h) → Fin h → Fin h → ℤ) : ℤ :=
  (@univ _ (matchingFintype A k P)).sum fun root =>
    rootedCutTerm root.1 R threshold (w root.1)

theorem rootedCutTerm_eq_sample {h k : ℕ} (A : AdjMatrix h) (root : Fin k ↪ Fin h)
    (R threshold : ℤ) (w : Fin h → Fin h → ℤ)
    (raw : AdjMatrix (k + 2) → ℤ)
    (eval : ∀ outer : Fin 2 ↪ ↥(Set.range root)ᶜ,
      raw (sample A ((executableSplit k 2 (Fin h)).symm ⟨root, outer⟩)) =
        sampleCut R threshold w root (outer 0).1 (outer 1).1) :
    rootedCutTerm root R threshold w = rootedSampleTerm A root raw := by
  unfold rootedCutTerm rootedSampleTerm
  let U := unusedVertices root
  let _ := unusedFintype root
  let into : ↥(Set.range root)ᶜ ≃ U :=
    Equiv.subtypeEquivProp (by ext x; exact (mem_unusedVertices root x).symm)
  let shift := Equiv.embeddingCongr (Equiv.refl (Fin 2)) into
  rw [cutAggregate_eq, sumSamples_eq]
  calc
    _ = ∑ e : Fin 2 ↪ ↥(Set.range root)ᶜ, sampleCut R threshold w root (e 0).1 (e 1).1 :=
      (shift.sum_comp (fun e => sampleCut R threshold w root (e 0).1 (e 1).1)).symm
    _ = _ := sum_congr rfl fun e _ => (eval e).symm

theorem rootedCutAggregate_eq {h k : ℕ} (A : AdjMatrix h) (P : AdjMatrix k)
    (R threshold : ℤ) (w : (Fin k ↪ Fin h) → Fin h → Fin h → ℤ)
    (raw : AdjMatrix (k + 2) → ℤ)
    (eval : ∀ (root : Fin k ↪ Fin h) (outer : Fin 2 ↪ ↥(Set.range root)ᶜ), Matches A P root →
      raw (sample A ((executableSplit k 2 (Fin h)).symm ⟨root, outer⟩)) =
        sampleCut R threshold (w root) root (outer 0).1 (outer 1).1) :
    rootedCutAggregate A P R threshold w = rootedSumSamples A P raw := by
  unfold rootedCutAggregate rootedSumSamples
  exact sum_congr rfl fun root _ =>
    rootedCutTerm_eq_sample A root.1 R threshold (w root.1) raw (fun outer => eval root.1 outer root.2)

private theorem root_of_split {h k r : ℕ} (root : Fin k ↪ Fin h)
    (outer : Fin r ↪ ↥(Set.range root)ᶜ) :
    (Fin.castAddEmb r).trans ((executableSplit k r (Fin h)).symm ⟨root, outer⟩) = root := by
  rw [← splitSample_fst]
  exact congrArg Sigma.fst ((executableSplit k r (Fin h)).apply_symm_apply ⟨root, outer⟩)

private theorem outer_of_split {h k r : ℕ} (root : Fin k ↪ Fin h)
    (outer : Fin r ↪ ↥(Set.range root)ᶜ) (i : Fin r) :
    (executableSplit k r (Fin h)).symm ⟨root, outer⟩ (Fin.natAdd k i) = (outer i).1 := by
  rw [← splitSample_snd_val]
  exact congrArg (fun p : Σ t : Fin k ↪ Fin h, Fin r ↪ ↥(Set.range t)ᶜ => (p.2 i).1)
    ((executableSplit k r (Fin h)).apply_symm_apply ⟨root, outer⟩)

theorem rootedEdgeAggregate_eq {h k : ℕ} (n : ℕ) (A : AdjMatrix h) (P : AdjMatrix k)
    (sign threshold : ℤ) :
    rootedCutAggregate A P (n - k : ℕ) threshold (fun _ => adjWeight A sign) =
      rootedSumSamples A P (conditionedEdges n (fun B => ∀ i j, B i j = P i j) sign threshold) := by
  apply rootedCutAggregate_eq
  intro root outer hm
  let e := (executableSplit k 2 (Fin h)).symm ⟨root, outer⟩
  have hroot : (Fin.castAddEmb 2).trans e = root := root_of_split root outer
  have hmatch : ∀ i j, sample (sample A e) (Fin.castAddEmb 2) i j = P i j := by
    rw [sample_sample, hroot]
    exact hm
  change conditionedEdges n _ sign threshold (sample A e) = _
  unfold conditionedEdges
  rw [if_pos hmatch]
  simp only [sampleCut, adjWeight, sample, ← Function.Embedding.trans_apply, hroot,
    show e (Fin.natAdd k 0) = (outer 0).1 from outer_of_split root outer 0,
    show e (Fin.natAdd k 1) = (outer 1).1 from outer_of_split root outer 1]

private def vertexColor {h k : ℕ} (A : AdjMatrix h) (root : Fin k ↪ Fin h)
    (color : Fin k → Bool) (profile : (Fin k → Bool) → Option Bool) (x : Fin h) : Option Bool :=
  match (List.finRange k).find? (fun i => root i == x) with
  | some i => some (color i)
  | none => profile (rootProfile A root x)

private theorem vertexColor_inside {h k : ℕ} (A : AdjMatrix h) (root : Fin k ↪ Fin h)
    (color : Fin k → Bool) (profile : (Fin k → Bool) → Option Bool) (i : Fin k) :
    vertexColor A root color profile (root i) = some (color i) := by
  unfold vertexColor
  split
  · rename_i j hj
    have he : root j = root i :=
      beq_iff_eq.mp (List.find?_some (p := fun z : Fin k => root z == root i) (a := j) hj)
    rw [root.injective he]
  · rename_i hj
    have hc := List.find?_eq_none.mp hj i (List.mem_finRange i)
    simp at hc

private theorem vertexColor_outside {h k : ℕ} (A : AdjMatrix h) (root : Fin k ↪ Fin h)
    (color : Fin k → Bool) (profile : (Fin k → Bool) → Option Bool) (x : Fin h)
    (outside : x ∉ Set.range root) :
    vertexColor A root color profile x = profile (rootProfile A root x) := by
  have hn : (List.finRange k).find? (fun i => root i == x) = none := by
    rw [List.find?_eq_none]
    intro i _ hi
    exact outside ⟨i, beq_iff_eq.mp hi⟩
  simp [vertexColor, hn]

/-- Cache the color assigned to each of the fixed host vertices. -/
def cutWeights {h k : ℕ} (A : AdjMatrix h) (root : Fin k ↪ Fin h)
    (color : Fin k → Bool) (profile : (Fin k → Bool) → Option Bool) : Fin h → Fin h → ℤ :=
  let cached := Vector.ofFn (vertexColor A root color profile)
  doubledExpectedWeight cached.get (adjWeight A 1)

/-- Calculate host colors before forming the two-variable weight function. -/
def rootedColorTerm {h k : ℕ} (A : AdjMatrix h) (root : Fin k ↪ Fin h)
    (color : Fin k → Bool) (profile : (Fin k → Bool) → Option Bool) (R threshold : ℤ) : ℤ :=
  let cached := Vector.ofFn (vertexColor A root color profile)
  rootedCutTerm root R (2 * threshold) (doubledExpectedWeight cached.get (adjWeight A 1))

private theorem color_of_sample {h k : ℕ} (A : AdjMatrix h) (e : Fin (k + 2) ↪ Fin h)
    (color : Fin k → Bool) (profile : (Fin k → Bool) → Option Bool) (i : Fin (k + 2)) :
    hostColor color profile (sample A e) i =
      vertexColor A ((Fin.castAddEmb 2).trans e) color profile (e i) := by
  unfold hostColor
  split
  · rename_i hi
    have he : (Fin.castAddEmb 2) (⟨i.val, hi⟩ : Fin k) = i := Fin.ext rfl
    rw [← congrArg e he]
    exact (vertexColor_inside A ((Fin.castAddEmb 2).trans e) color profile ⟨i.val, hi⟩).symm
  · rename_i hi
    have outside : e i ∉ Set.range ((Fin.castAddEmb 2).trans e) := by
      rintro ⟨j, hj⟩
      exact hi ((e.injective hj) ▸ j.isLt)
    rw [vertexColor_outside _ _ _ _ _ outside, rootProfile_sample]

theorem rootedColorTerm_eq_sample {h k : ℕ} (n : ℕ) (A : AdjMatrix h) (P : AdjMatrix k)
    (color : Fin k → Bool) (profile : (Fin k → Bool) → Option Bool) (threshold : ℤ)
    (root : Fin k ↪ Fin h) (hm : Matches A P root) :
    rootedCutTerm root (n - k : ℕ) (2 * threshold) (cutWeights A root color profile) =
      rootedSampleTerm A root
        (conditionedExpectedCut n (fun B => ∀ i j, B i j = P i j) color profile threshold) := by
  apply rootedCutTerm_eq_sample
  intro outer
  let e := (executableSplit k 2 (Fin h)).symm ⟨root, outer⟩
  have hroot : (Fin.castAddEmb 2).trans e = root := root_of_split root outer
  have hmatch : ∀ i j, sample (sample A e) (Fin.castAddEmb 2) i j = P i j := by
    rw [sample_sample, hroot]
    exact hm
  change conditionedExpectedCut n _ color profile threshold (sample A e) = _
  unfold conditionedExpectedCut
  rw [if_pos hmatch]
  have hweight (i j : Fin (k + 2)) :
      doubledExpectedWeight (hostColor color profile (sample A e)) (adjWeight (sample A e) 1) i j =
        cutWeights A root color profile (e i) (e j) := by
    have cached_eq (x : Fin h) :
        (Vector.ofFn (vertexColor A root color profile)).get x = vertexColor A root color profile x := by
      change (Vector.ofFn (vertexColor A root color profile))[x.val] = _
      rw [Vector.getElem_ofFn]
    simp only [doubledExpectedWeight, color_of_sample, hroot, cutWeights, cached_eq]
    rfl
  simp only [sampleCut, hweight, ← Function.Embedding.trans_apply, hroot,
    show e (Fin.natAdd k 0) = (outer 0).1 from outer_of_split root outer 0,
    show e (Fin.natAdd k 1) = (outer 1).1 from outer_of_split root outer 1]

theorem rootedColorAggregate_eq {h k : ℕ} (n : ℕ) (A : AdjMatrix h) (P : AdjMatrix k)
    (color : Fin k → Bool) (profile : (Fin k → Bool) → Option Bool) (threshold : ℤ) :
    rootedCutAggregate A P (n - k : ℕ) (2 * threshold) (fun root => cutWeights A root color profile) =
      rootedSumSamples A P
        (conditionedExpectedCut n (fun B => ∀ i j, B i j = P i j) color profile threshold) := by
  unfold rootedCutAggregate rootedSumSamples
  exact sum_congr rfl fun root _ => rootedColorTerm_eq_sample n A P color profile threshold root.1 root.2

private def colorEdge (a b : Option Bool) (edge : Bool) : ℤ :=
  if edge then
    match a, b with
    | some c, some d => if c = d then 2 else 0
    | _, _ => 1
  else 0

private theorem cutWeights_colorEdge {h k : ℕ} (A : AdjMatrix h) (root : Fin k ↪ Fin h)
    (color : Fin k → Bool) (profile : (Fin k → Bool) → Option Bool) (i j : Fin h) :
    cutWeights A root color profile i j =
      colorEdge (vertexColor A root color profile i) (vertexColor A root color profile j) (A i j) := by
  have transport (x : Fin h) : (Vector.ofFn (vertexColor A root color profile)).get x =
      vertexColor A root color profile x := by
    change (Vector.ofFn (vertexColor A root color profile))[x.val] = _
    rw [Vector.getElem_ofFn]
  simp only [cutWeights, doubledExpectedWeight, transport, colorEdge, adjWeight]
  cases vertexColor A root color profile i <;>
    cases vertexColor A root color profile j <;> cases A i j <;> simp

/-- Use the prescribed root graph for the root-root term and calculate the
profile coloring only on outer vertices. -/
def profiledCutTerm {h k : ℕ} (A : AdjMatrix h) (root : Fin k ↪ Fin h) (P : AdjMatrix k)
    (color : Fin k → Bool) (profile : (Fin k → Bool) → Option Bool) (R threshold : ℤ) : ℤ :=
  let U := unusedVertices root
  let S : ℤ := U.card
  let outerColor := Vector.ofFn fun x => profile (rootProfile A root x)
  let base := ∑ i, ∑ j, colorEdge (some (color i)) (some (color j)) (P i j)
  let cross x := ∑ i, colorEdge (some (color i)) (outerColor.get x) (A (root i) x)
  let outside x y := colorEdge (outerColor.get x) (outerColor.get y) (A x y)
  S * (S - 1) * (base - 2 * threshold) + 2 * R * (S - 1) * (∑ x ∈ U, cross x) +
    R * (R - 1) * orderedPairSum U outside

theorem profiledCutTerm_eq {h k : ℕ} (A : AdjMatrix h) (root : Fin k ↪ Fin h)
    (P : AdjMatrix k) (matchRoot : Matches A P root)
    (color : Fin k → Bool) (profile : (Fin k → Bool) → Option Bool) (R threshold : ℤ) :
    profiledCutTerm A root P color profile R threshold =
      rootedCutTerm root R (2 * threshold) (cutWeights A root color profile) := by
  let U := unusedVertices root
  let outerColor := Vector.ofFn fun x => profile (rootProfile A root x)
  let w := cutWeights A root color profile
  have decode (x : Fin h) : outerColor.get x = profile (rootProfile A root x) := by
    change (Vector.ofFn (fun x => profile (rootProfile A root x)))[x.val] = _
    rw [Vector.getElem_ofFn]
  have outsideColor (x : Fin h) (hx : x ∈ U) :
      vertexColor A root color profile x = outerColor.get x := by
    rw [decode]
    exact vertexColor_outside A root color profile x ((mem_unusedVertices root x).1 hx)
  have inside : (∑ i, ∑ j, w (root i) (root j)) =
      ∑ i, ∑ j, colorEdge (some (color i)) (some (color j)) (P i j) := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [w, cutWeights_colorEdge, vertexColor_inside, matchRoot i j]
  have cross : (∑ x ∈ U, ∑ i, w (root i) x) =
      ∑ x ∈ U, ∑ i, colorEdge (some (color i)) (outerColor.get x) (A (root i) x) := by
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro i _
    simp only [w, cutWeights_colorEdge, vertexColor_inside, outsideColor x hx]
  have outer : orderedPairSum U w = orderedPairSum U
      (fun x y => colorEdge (outerColor.get x) (outerColor.get y) (A x y)) := by
    unfold orderedPairSum
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    simp only [w, cutWeights_colorEdge, outsideColor x hx, outsideColor y (mem_of_mem_erase hy)]
  unfold rootedCutTerm cutAggregate
  change _ = (U.card : ℤ) * ((U.card : ℤ) - 1) * ((∑ i, ∑ j, w (root i) (root j)) - 2 * threshold) +
    2 * R * ((U.card : ℤ) - 1) * (∑ x ∈ U, ∑ i, w (root i) x) +
    R * (R - 1) * orderedPairSum U w
  rw [inside, cross, outer]
  rfl

theorem profiledColorAggregate_eq {h k : ℕ} (n : ℕ) (A : AdjMatrix h) (P : AdjMatrix k)
    (color : Fin k → Bool) (profile : (Fin k → Bool) → Option Bool) (threshold : ℤ) :
    ((@univ _ (matchingFintype A k P)).sum fun root =>
      profiledCutTerm A root.1 P color profile (n - k : ℕ) threshold) =
      rootedSumSamples A P
        (conditionedExpectedCut n (fun B => ∀ i j, B i j = P i j) color profile threshold) := by
  rw [← rootedColorAggregate_eq n A P color profile threshold]
  apply sum_congr rfl
  intro root _
  exact profiledCutTerm_eq A root.1 P root.2 color profile (n - k : ℕ) threshold

end Erdos23Enumeration
