import DegreeFourStarTaggedScore
import DegreeFourStarLocalExec

/-! Move the sum over root automorphisms into the reusable profile coefficients. -/

namespace Erdos23Catalogue.DegreeFourStarCoverage

open Erdos23Enumeration

private theorem sum_map_switch {α β : Type*} (xs : List α) (ys : List β) (f : α → β → ℤ) :
    (xs.map fun x => (ys.map (f x)).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  have add (g j : β → ℤ) :
      (ys.map fun y => g y + j y).sum = (ys.map g).sum + (ys.map j).sum := by
    induction ys with
    | nil => simp
    | cons y ys ih => simp [ih, add_assoc, add_left_comm]
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, add]

private theorem roots_eq_flatMap {h k : ℕ} (tags : List (Erd23Core.RootTag h))
    (word : ℕ) (autos : List (List (Fin k))) :
    Erd23Core.taggedRoots tags word autos =
      (Erd23Core.taggedRepresentatives tags word).flatMap
        (fun root => autos.map (Erd23Core.reorder root)) := by
  induction tags with
  | nil => rfl
  | cons tag tags ih =>
    unfold Erd23Core.taggedRoots Erd23Core.taggedRepresentatives at ih ⊢
    by_cases same : tag.1 = word <;> simp [same, ih]

private theorem sum_by_representatives {h k : ℕ} (tags : List (Erd23Core.RootTag h))
    (word : ℕ) (autos : List (List (Fin k))) (f g : List (Fin h) → ℤ)
    (same : ∀ root ∈ Erd23Core.taggedRepresentatives tags word,
      f root = (autos.map fun positions => g (Erd23Core.reorder root positions)).sum) :
    ((Erd23Core.taggedRepresentatives tags word).map f).sum =
      ((Erd23Core.taggedRoots tags word autos).map g).sum := by
  rw [roots_eq_flatMap]
  simp only [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
  exact congrArg List.sum (List.map_congr_left same)

private theorem exists_rep_embedding {h k : ℕ} (B : AdjMatrix h)
    {tags : List (Erd23Core.RootTag h)} {root : List (Fin h)} {word : ℕ} {v : Fin h}
    (checked : checkPinnedFootprints B k v tags = true)
    (mem : root ∈ Erd23Core.taggedRepresentatives tags word) :
    ∃ r : Fin (k + 1) ↪ Fin h, List.ofFn r = root := by
  obtain ⟨tag, ht, eq⟩ := List.mem_map.mp mem
  have present := (List.mem_filter.mp ht).1
  simp only [checkPinnedFootprints, Bool.and_eq_true] at checked
  have valid := List.all_eq_true.mp checked.1.2 tag present
  simp only [checkPinnedTag, Bool.and_eq_true] at valid
  obtain ⟨r, _, hr⟩ := rootTag_witness B tag valid.1
  exact ⟨r, hr.trans eq⟩

private theorem exists_auto_perm {k word : ℕ}
    {autos : List (List (Fin (k + 1)))} {positions : List (Fin (k + 1))}
    (checked : autos = pinnedCompactRootLists (matrix (k + 1) word) (matrix (k + 1) word) 0)
    (mem : positions ∈ autos) : ∃ p : Equiv.Perm (Fin (k + 1)), List.ofFn p = positions := by
  rw [checked] at mem
  obtain ⟨p, _, _, hp⟩ := mem_pinnedRoots.mp mem
  exact ⟨p.equivOfFiniteSelfEmbedding, hp⟩

private theorem checkTags_pinned {h k : ℕ} {models : ℕ → List ℕ}
    (B : AdjMatrix (h + 1)) (tags : ℕ → List (Erd23Core.RootTag (h + 1)))
    (checked : checkTags B models tags = true) (fits : k < h + 1) {word : ℕ}
    (known : word ∈ models k) :
    checkPinnedFootprints B k 0 (tags k) = true := by
  have valid := List.all_eq_true.mp checked _ (List.mem_range.mpr fits)
  have nonempty : (models k).isEmpty = false := by
    cases eq : models k with
    | nil => exact False.elim (List.not_mem_nil (eq ▸ known))
    | cons => rfl
  rw [if_neg (by simp [nonempty])] at valid
  simp only [Bool.and_eq_true] at valid
  exact valid.1

def localOrbitCoefficient {k : ℕ} (autos : List (List (Fin k)))
    (coeff : LocalKey → ℤ) (key : LocalKey) : ℤ :=
  (autos.map fun p => coeff (permuteProfileList p key.1, permuteProfileList p key.2.1, key.2.2)).sum

private theorem localOrbitSum {h k : ℕ} (B : AdjMatrix h) (r : Fin k ↪ Fin h)
    (autos : List (List (Fin k))) (autoPerm : ∀ a ∈ autos,
      ∃ p : Equiv.Perm (Fin k), List.ofFn p = a) (coeff : LocalKey → ℤ) :
    (((localPairKeys B (List.ofFn r)).map (localOrbitCoefficient autos coeff)).sum) =
      (autos.map fun p => ((localPairKeys B (Erd23Core.reorder (List.ofFn r) p)).map coeff).sum).sum := by
  unfold localOrbitCoefficient
  rw [← sum_map_switch autos (localPairKeys B (List.ofFn r))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro positions mem
  obtain ⟨p, rfl⟩ := autoPerm positions mem
  change _ = ((localPairKeys B (Erd23Core.reorder (List.ofFn r) (List.ofFn p.toEmbedding))).map coeff).sum
  rw [reorder_embeddings, localPairKeys_eq, localPairKeys_eq]
  simp only [List.map_map, Function.comp_def, permuteProfileList_ofFn, compactProfileCode_perm]
  have same : compactPairs (List.ofFn (p.toEmbedding.trans r)) = compactPairs (List.ofFn r) := by
    unfold compactPairs
    change ((compactOutside _).flatMap fun x => ((compactOutside _).filter fun y => x != y).map (x, ·)) =
      ((compactOutside _).flatMap fun x => ((compactOutside _).filter fun y => x != y).map (x, ·))
    rw [compactOutside_perm]
  rw [same]

def gramOneOrbitCoefficient {k : ℕ} (autos : List (List (Fin k)))
    (coeff : ℕ → ℕ → ℤ) (a b : ℕ) : ℤ :=
  (autos.map fun p => coeff (permuteProfileList p a) (permuteProfileList p b)).sum

private theorem gramOneOrbitSum {h k : ℕ} (n : ℕ) (B : AdjMatrix h) (r : Fin k ↪ Fin h)
    (autos : List (List (Fin k))) (autoPerm : ∀ a ∈ autos,
      ∃ p : Equiv.Perm (Fin k), List.ofFn p = a) (coeff : ℕ → ℕ → ℤ) :
    compactMomentOneTerm n B (List.ofFn r) (gramOneOrbitCoefficient autos coeff) =
      (autos.map fun p => compactMomentOneTerm n B (Erd23Core.reorder (List.ofFn r) p) coeff).sum := by
  let transported (p : List (Fin k)) (a b : ℕ) :=
    coeff (permuteProfileList p a) (permuteProfileList p b)
  have perOrder : (autos.map fun p => compactMomentOneTerm n B
      (Erd23Core.reorder (List.ofFn r) p) coeff) =
      autos.map (fun p => compactMomentOneTerm n B (List.ofFn r) (transported p)) := by
    apply List.map_congr_left
    intro positions mem
    obtain ⟨p, rfl⟩ := autoPerm positions mem
    change compactMomentOneTerm n B (Erd23Core.reorder (List.ofFn r) (List.ofFn p.toEmbedding)) _ = _
    rw [reorder_embeddings, compactMomentOneTerm_perm]
    simp only [transported, permuteProfileList_ofFn]
  rw [perOrder]
  let f (i : Fin autos.length) := transported autos[i]
  have mapSum (g : List (Fin k) → ℤ) : (autos.map g).sum = ∑ i : Fin autos.length, g autos[i] := by
    rw [← List.sum_ofFn]
    have gather : List.ofFn (fun i : Fin autos.length => autos[i]) = autos := List.ofFn_getElem
    apply congrArg List.sum
    simpa only [gather, Function.comp_def] using
      (List.map_ofFn (f := fun i : Fin autos.length => autos[i]) (g := g))
  rw [mapSum, compactMomentOneTerm_sum n B (List.ofFn r) f]
  congr 1
  funext a b
  exact mapSum (fun p => transported p a b)

def permuteTwoFlagList {k : ℕ} (positions : List (Fin k)) (word : ℕ) : ℕ :=
  let body := word / 2
  let left := permuteProfileList positions (body / 2 ^ k)
  let right := permuteProfileList positions (body % 2 ^ k)
  (min left right * 2 ^ k + max left right) * 2 + (word.testBit 0).toNat

private theorem permuteTwoFlagList_ofFn {k : ℕ} (p : Equiv.Perm (Fin k)) (word : ℕ) :
    permuteTwoFlagList (List.ofFn p) word = permuteTwoFlagCode p word := by
  simp only [permuteTwoFlagList, permuteProfileList_ofFn]
  rfl

def gramTwoOrbitCoefficient {k : ℕ} (autos : List (List (Fin k)))
    (coeff : ℕ → ℕ → ℤ) (a b : ℕ) : ℤ :=
  (autos.map fun p => coeff (permuteTwoFlagList p a) (permuteTwoFlagList p b)).sum

private theorem gramTwoOrbitSum {h k : ℕ} (n : ℕ) (B : AdjMatrix h) (symm : Symmetric B)
    (r : Fin k ↪ Fin h) (autos : List (List (Fin k))) (autoPerm : ∀ a ∈ autos,
      ∃ p : Equiv.Perm (Fin k), List.ofFn p = a) (coeff : ℕ → ℕ → ℤ) :
    compactMomentTwoTerm n B (List.ofFn r) (gramTwoOrbitCoefficient autos coeff) =
      (autos.map fun p => compactMomentTwoTerm n B (Erd23Core.reorder (List.ofFn r) p) coeff).sum := by
  let transported (p : List (Fin k)) (a b : ℕ) :=
    coeff (permuteTwoFlagList p a) (permuteTwoFlagList p b)
  have perOrder : (autos.map fun p => compactMomentTwoTerm n B
      (Erd23Core.reorder (List.ofFn r) p) coeff) =
      autos.map (fun p => compactMomentTwoTerm n B (List.ofFn r) (transported p)) := by
    apply List.map_congr_left
    intro positions mem
    obtain ⟨p, rfl⟩ := autoPerm positions mem
    change compactMomentTwoTerm n B (Erd23Core.reorder (List.ofFn r) (List.ofFn p.toEmbedding)) _ = _
    rw [reorder_embeddings, compactMomentTwoTerm_perm n symm]
    simp only [transported, permuteTwoFlagList_ofFn]
  rw [perOrder]
  let f (i : Fin autos.length) := transported autos[i]
  have mapSum (g : List (Fin k) → ℤ) : (autos.map g).sum = ∑ i : Fin autos.length, g autos[i] := by
    rw [← List.sum_ofFn]
    have gather : List.ofFn (fun i : Fin autos.length => autos[i]) = autos := List.ofFn_getElem
    apply congrArg List.sum
    simpa only [gather, Function.comp_def] using
      (List.map_ofFn (f := fun i : Fin autos.length => autos[i]) (g := g))
  rw [mapSum, compactMomentTwoTerm_sum n B (List.ofFn r) f]
  congr 1
  funext a b
  exact mapSum (fun p => transported p a b)

structure OrbitTaggedGroup (n h : ℕ) (context : AdjMatrix n → Fin n → Prop) (models : ℕ → List ℕ) where
  base : TaggedGroup n h context models
  evaluate : AdjMatrix (h + 1) → (ℕ → List (Erd23Core.RootTag (h + 1))) → ℤ
  evaluate_eq (B : AdjMatrix (h + 1)) (tags : ℕ → List (Erd23Core.RootTag (h + 1))) :
    checkTags B models tags = true → evaluate B tags = base.evaluate B tags

def OrbitTaggedGroup.ofTagged {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    {models : ℕ → List ℕ} (base : TaggedGroup n h context models) :
    OrbitTaggedGroup n h context models :=
  ⟨base, base.evaluate, fun _ _ _ => rfl⟩

def OrbitTaggedGroup.ofLocal {n h k word : ℕ} {context : AdjMatrix n → Fin n → Prop}
    {models : ℕ → List ℕ} (base : TaggedGroup n h context models)
    (rows : List (ℕ × LocalRow n h context k word))
    (coeff : LocalKey → ℤ) (correct : coeff = localCoefficient rows)
    (source_eq : base.source = RootSuppliedGroup.ofLocal word rows coeff correct)
    (autos : List (List (Fin (k + 1)))) (autos_eq :
      autos = pinnedCompactRootLists (matrix (k + 1) word) (matrix (k + 1) word) 0)
    (orbitCoeff : LocalKey → ℤ) (orbitOK : orbitCoeff = localOrbitCoefficient autos coeff) :
    OrbitTaggedGroup n h context models where
  base := base
  evaluate B tags :=
    let left := h - (k + 2)
    (left.descFactorial left : ℤ) *
      ((Erd23Core.taggedRepresentatives (tags k) word).map fun root =>
        ((localPairKeys B root).map orbitCoeff).sum).sum
  evaluate_eq B tags verified := by
    obtain ⟨source, fits, known, _, haveAutos, checked⟩ := base
    change source = _ at source_eq
    subst source
    change haveAutos = pinnedCompactRootLists (matrix (k + 1) word) (matrix (k + 1) word) 0 at checked
    change _ = (RootSuppliedGroup.ofLocal word rows coeff correct).evaluateWith B
      (Erd23Core.taggedRoots (tags k) word haveAutos)
    rw [RootSuppliedGroup.ofLocal_evaluateWith_eq_sum,
      checked.trans autos_eq.symm, orbitOK]
    apply congrArg (((h - (k + 2)).descFactorial (h - (k + 2)) : ℤ) * ·)
    apply sum_by_representatives
    intro root mem
    obtain ⟨r, rfl⟩ := exists_rep_embedding B (checkTags_pinned B tags verified fits known) mem
    exact localOrbitSum B r autos (fun _ => exists_auto_perm autos_eq) coeff

def OrbitTaggedGroup.ofGramOne {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    {models : ℕ → List ℕ} (base : TaggedGroup n h context models)
    (word : ℕ) (fit : k + 2 ≤ h) (hd : degree (matrix (k + 1) word) 0 = 4)
    (rows : GramRows) (coeff : ℕ → ℕ → ℤ) (correct : coeff = gramCoeff rows)
    (source_eq : base.source = RootSuppliedGroup.ofGramOneWithCoefficient word fit hd rows coeff correct)
    (autos : List (List (Fin (k + 1)))) (autos_eq :
      autos = pinnedCompactRootLists (matrix (k + 1) word) (matrix (k + 1) word) 0)
    (orbitCoeff : ℕ → ℕ → ℤ) (orbitOK : orbitCoeff = gramOneOrbitCoefficient autos coeff) :
    OrbitTaggedGroup n h context models where
  base := base
  evaluate B tags :=
    let left := h - (k + 2)
    (left.descFactorial left : ℤ) *
      ((Erd23Core.taggedRepresentatives (tags k) word).map fun root =>
        compactMomentOneTerm n B root orbitCoeff).sum
  evaluate_eq B tags verified := by
    obtain ⟨source, fits, known, _, haveAutos, checked⟩ := base
    change source = _ at source_eq
    subst source
    change haveAutos = pinnedCompactRootLists (matrix (k + 1) word) (matrix (k + 1) word) 0 at checked
    change _ = (RootSuppliedGroup.ofGramOneWithCoefficient word fit hd rows coeff correct).evaluateWith B
      (Erd23Core.taggedRoots (tags k) word haveAutos)
    rw [RootSuppliedGroup.ofGramOne_evaluateWith_eq_sum,
      checked.trans autos_eq.symm, orbitOK]
    apply congrArg (((h - (k + 2)).descFactorial (h - (k + 2)) : ℤ) * ·)
    apply sum_by_representatives
    intro root mem
    obtain ⟨r, rfl⟩ := exists_rep_embedding B (checkTags_pinned B tags verified fits known) mem
    exact gramOneOrbitSum n B r autos (fun _ => exists_auto_perm autos_eq) coeff

def checkSymmetry {h : ℕ} (B : AdjMatrix h) : Bool :=
  (List.finRange h).all fun x => (List.finRange h).all fun y => B x y == B y x

theorem checkSymmetry_sound {h : ℕ} {B : AdjMatrix h} (checked : checkSymmetry B = true) :
    Symmetric B := fun x y =>
  beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp checked x (List.mem_finRange x))
    y (List.mem_finRange y))

/-- A two-extension contraction on symmetric hosts, with the literal root sum on other matrices. -/
def OrbitTaggedGroup.ofGramTwo {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    {models : ℕ → List ℕ} (base : TaggedGroup n h context models)
    (word : ℕ) (fit : k + 4 ≤ h) (hd : degree (matrix (k + 1) word) 0 = 4)
    (rows : GramRows) (coeff : ℕ → ℕ → ℤ) (correct : coeff = gramCoeff rows)
    (source_eq : base.source = RootSuppliedGroup.ofGramTwoWithCoefficient word fit hd rows coeff correct)
    (autos : List (List (Fin (k + 1)))) (autos_eq :
      autos = pinnedCompactRootLists (matrix (k + 1) word) (matrix (k + 1) word) 0)
    (orbitCoeff : ℕ → ℕ → ℤ) (orbitOK : orbitCoeff = gramTwoOrbitCoefficient autos coeff) :
    OrbitTaggedGroup n h context models where
  base := base
  evaluate B tags :=
    if checkSymmetry B then
      let left := h - (k + 4)
      (left.descFactorial left : ℤ) *
        ((Erd23Core.taggedRepresentatives (tags k) word).map fun root =>
          compactMomentTwoTerm n B root orbitCoeff).sum
    else base.evaluate B tags
  evaluate_eq B tags verified := by
    by_cases symm : checkSymmetry B = true
    · rw [if_pos symm]
      obtain ⟨source, fits, known, _, haveAutos, checked⟩ := base
      change source = _ at source_eq
      subst source
      change haveAutos = pinnedCompactRootLists (matrix (k + 1) word) (matrix (k + 1) word) 0 at checked
      change _ = (RootSuppliedGroup.ofGramTwoWithCoefficient word fit hd rows coeff correct).evaluateWith B
        (Erd23Core.taggedRoots (tags k) word haveAutos)
      rw [RootSuppliedGroup.ofGramTwo_evaluateWith_eq_sum, checked.trans autos_eq.symm, orbitOK]
      apply congrArg (((h - (k + 4)).descFactorial (h - (k + 4)) : ℤ) * ·)
      apply sum_by_representatives
      intro root mem
      obtain ⟨r, rfl⟩ := exists_rep_embedding B (checkTags_pinned B tags verified fits known) mem
      exact gramTwoOrbitSum n B (checkSymmetry_sound symm) r autos (fun _ => exists_auto_perm autos_eq) coeff
    · rw [if_neg symm]

def evalOrbitTaggedGroups {n h : ℕ} {context : AdjMatrix n → Fin n → Prop} {models : ℕ → List ℕ}
    (groups : List (OrbitTaggedGroup n h context models)) (B : AdjMatrix (h + 1))
    (tags : ℕ → List (Erd23Core.RootTag (h + 1))) : ℤ :=
  (groups.map fun g => g.evaluate B tags).sum

theorem evalOrbitTaggedGroups_eq {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    {models : ℕ → List ℕ} (groups : List (OrbitTaggedGroup n h context models))
    (B : AdjMatrix (h + 1)) (tags : ℕ → List (Erd23Core.RootTag (h + 1)))
    (checked : checkTags B models tags = true) :
    evalOrbitTaggedGroups groups B tags = evalTaggedGroups (groups.map (·.base)) B tags := by
  unfold evalOrbitTaggedGroups evalTaggedGroups
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.sum
  exact List.map_congr_left (fun g _ => g.evaluate_eq B tags checked)

end Erdos23Catalogue.DegreeFourStarCoverage
