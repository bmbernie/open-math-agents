import CompactMomentOne

/-! Direct evaluation of two-extension Gram blocks on root lists. -/

namespace Erdos23Enumeration

open Finset Erdos23Finite

variable {h k : ℕ}

private def compactPairsBy (root : List (Fin h)) (keep : Fin h → Fin h → Bool) :
    List (Fin h × Fin h) :=
  let outer := compactOutside root
  outer.flatMap fun x => (outer.filter (keep x)).map fun y => (x, y)

/-- Pairs of distinct unused labels. -/
def compactPairs (root : List (Fin h)) : List (Fin h × Fin h) :=
  compactPairsBy root (fun x y => x != y)

private theorem sum_filter_eq_if {α : Type*} (p : α → Bool) (f : α → ℤ) (xs : List α) :
    ((xs.filter p).map f).sum = (xs.map fun x => if p x then f x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : p x <;> simp [hx, ih]

private theorem sum_compactPairsBy (root : Fin k ↪ Fin h) (keep : Fin h → Fin h → Bool)
    (f : Fin h × Fin h → ℤ) :
    ((compactPairsBy (List.ofFn root) keep).map f).sum =
      letI := unusedFintype root
      ∑ x : ↥(Set.range root)ᶜ, ∑ y : ↥(Set.range root)ᶜ,
        if keep x.1 y.1 then f (x.1, y.1) else 0 := by
  let _ := unusedFintype root
  unfold compactPairsBy
  rw [List.map_flatMap]
  simp only [List.flatMap, List.sum_flatten, List.map_map]
  change ((compactOutside (List.ofFn root)).map fun x =>
    (((compactOutside (List.ofFn root)).filter (keep x)).map fun y => f (x, y)).sum).sum = _
  simp_rw [sum_filter_eq_if]
  rw [sum_compactOutside]
  apply sum_congr rfl
  intro x _
  rw [sum_compactOutside]

def twoEmbeddingEquiv (W : Type*) : (Fin 2 ↪ W) ≃ {p : W × W // p.1 ≠ p.2} where
  toFun e := ⟨(e 0, e 1), fun h => (by decide : (0 : Fin 2) ≠ 1) (e.injective h)⟩
  invFun p := ⟨![p.1.1, p.1.2], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [p.2, Ne.symm p.2]⟩
  left_inv e := by
    apply Function.Embedding.ext
    intro i
    fin_cases i <;> rfl
  right_inv p := Subtype.ext rfl

theorem sum_compactPairs (root : Fin k ↪ Fin h) (f : Fin h × Fin h → ℤ) :
    ((compactPairs (List.ofFn root)).map f).sum =
      letI := unusedFintype root
      ∑ e : Fin 2 ↪ ↥(Set.range root)ᶜ, f ((e 0).1, (e 1).1) := by
  let _ := unusedFintype root
  let W := ↥(Set.range root)ᶜ
  let g (p : W × W) := f (p.1.1, p.2.1)
  have hl : ((compactPairs (List.ofFn root)).map f).sum =
      ∑ x : W, ∑ y : W, if x ≠ y then g (x, y) else 0 := by
    rw [compactPairs, sum_compactPairsBy]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    by_cases he : x = y
    · subst y
      simp [g]
    · have hv : x.val ≠ y.val := fun heq => he (Subtype.ext heq)
      simp [g, he, hv]
  rw [hl]
  calc
    _ = ∑ p : W × W, if p.1 ≠ p.2 then g p else 0 := (Fintype.sum_prod_type _).symm
    _ = ∑ p ∈ univ.filter (fun p : W × W => p.1 ≠ p.2), g p := (sum_filter _ _).symm
    _ = ∑ p : {p : W × W // p.1 ≠ p.2}, g p.1 := sum_subtype _ (by simp) _
    _ = _ := ((twoEmbeddingEquiv W).sum_comp (fun p => g p.1)).symm

private theorem sum_compactPairs_lt (root : Fin k ↪ Fin h) (f : Fin h × Fin h → ℤ)
    (symmetric : ∀ x y, f (x, y) = f (y, x)) :
    ((compactPairs (List.ofFn root)).map f).sum =
      2 * ((compactPairsBy (List.ofFn root) (fun x y => decide (x < y))).map f).sum := by
  let _ := unusedFintype root
  let W := ↥(Set.range root)ᶜ
  rw [compactPairs, sum_compactPairsBy, sum_compactPairsBy]
  simp only [bne_iff_ne, decide_eq_true_eq]
  let low (x y : W) := if x < y then f (x.val, y.val) else 0
  have pointwise (x y : W) : (if x.val ≠ y.val then f (x.val, y.val) else 0) = low x y + low y x := by
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · have hc : x.val ≠ y.val := fun he => hxy.ne (Subtype.ext he)
      simp [low, hxy, hc, hxy.asymm]
    · simp [low, lt_irrefl x]
    · have hc : x.val ≠ y.val := fun he => hxy.ne' (Subtype.ext he)
      simp [low, hxy, hc, hxy.asymm, symmetric x.val y.val]
  simp_rw [pointwise, sum_add_distrib]
  change (∑ x : W, ∑ y : W, low x y) + (∑ x : W, ∑ y : W, low y x) =
    2 * ∑ x : W, ∑ y : W, low x y
  rw [sum_comm (f := fun x y : W => low y x), two_mul]

private def compactTwoCode (A : AdjMatrix h) (root : List (Fin h)) (p : Fin h × Fin h) : ℕ :=
  let a := compactProfileCode A root p.1
  let b := compactProfileCode A root p.2
  let width := 2 ^ root.length
  min ((a * width + b) * 2 + (A p.1 p.2).toNat) ((b * width + a) * 2 + (A p.2 p.1).toNat)

private def packTwoProfiles (k a b : ℕ) (edge : Bool) : ℕ :=
  (min a b * 2 ^ k + max a b) * 2 + edge.toNat

/-- Relabel the root coordinates of a two-vertex flag on a symmetric host. -/
def permuteTwoFlagCode (p : Equiv.Perm (Fin k)) (word : ℕ) : ℕ :=
  let body := word / 2
  packTwoProfiles k (permuteProfileCode p (body / 2 ^ k))
    (permuteProfileCode p (body % 2 ^ k)) (word.testBit 0)

private theorem compactTwoCode_symmetric {A : AdjMatrix h} (hsymm : Symmetric A)
    (root : List (Fin h)) (x y : Fin h) :
    compactTwoCode A root (x, y) = packTwoProfiles root.length (compactProfileCode A root x)
      (compactProfileCode A root y) (A x y) := by
  have order (a b w : ℕ) (hw : 0 < w) (hab : a ≤ b) : a * w + b ≤ b * w + a := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    have hd := Nat.le_mul_of_pos_right d hw
    rw [Nat.add_mul]
    omega
  unfold compactTwoCode packTwoProfiles
  simp only [← hsymm x y]
  let a := compactProfileCode A root x
  let b := compactProfileCode A root y
  let w := 2 ^ root.length
  let t := (A x y).toNat
  change min ((a*w+b)*2+t) ((b*w+a)*2+t) = (min a b*w+max a b)*2+t
  by_cases hab : a ≤ b
  · have hc : (a*w+b)*2+t ≤ (b*w+a)*2+t := by have h := order a b w (by positivity) hab; omega
    rw [min_eq_left hc, min_eq_left hab, max_eq_right hab]
  · have hba : b ≤ a := le_of_lt (lt_of_not_ge hab)
    have hc : (b*w+a)*2+t ≤ (a*w+b)*2+t := by have h := order b a w (by positivity) hba; omega
    rw [min_eq_right hc, min_eq_right hba, max_eq_left hba]

private theorem permuteTwoFlagCode_pack (p : Equiv.Perm (Fin k)) (a b : ℕ)
    (ha : a < 2 ^ k) (hb : b < 2 ^ k) (edge : Bool) :
    permuteTwoFlagCode p (packTwoProfiles k a b edge) =
      packTwoProfiles k (permuteProfileCode p a) (permuteProfileCode p b) edge := by
  have hbit : (packTwoProfiles k a b edge).testBit 0 = edge := by
    rw [packTwoProfiles, Nat.testBit_zero]
    cases edge <;> simp
  have hbody : packTwoProfiles k a b edge / 2 = min a b * 2 ^ k + max a b := by
    unfold packTwoProfiles
    cases edge
    · simp
    · simp
      omega
  have hd := Nat.add_mul_div_right (z := 2 ^ k) (max a b) (min a b) (by positivity)
  have hm : max a b < 2 ^ k := max_lt ha hb
  have hdiv : (min a b * 2 ^ k + max a b) / 2 ^ k = min a b := by
    rw [Nat.add_comm, hd, Nat.div_eq_of_lt hm, zero_add]
  unfold permuteTwoFlagCode
  simp only [hbody, hbit, hdiv, Nat.mul_add_mod_of_lt hm]
  by_cases h : a ≤ b
  · rw [min_eq_left h, max_eq_right h]
  · have h' : b ≤ a := le_of_lt (lt_of_not_ge h)
    rw [min_eq_right h', max_eq_left h']
    simp [packTwoProfiles, min_comm, max_comm]

private theorem compactTwoCode_perm {A : AdjMatrix h} (hsymm : Symmetric A)
    (root : Fin k ↪ Fin h) (p : Equiv.Perm (Fin k)) (x y : Fin h) :
    compactTwoCode A (List.ofFn (p.toEmbedding.trans root)) (x, y) =
      permuteTwoFlagCode p (compactTwoCode A (List.ofFn root) (x, y)) := by
  rw [compactTwoCode_symmetric hsymm, compactTwoCode_symmetric hsymm]
  simp only [List.length_ofFn, compactProfileCode_perm]
  have h (v : Fin h) : compactProfileCode A (List.ofFn root) v < 2 ^ k := by
    rw [compactProfileCode_ofFn, profileCode]
    exact encodeMask_lt _ _
  exact (permuteTwoFlagCode_pack p _ _ (h x) (h y) (A x y)).symm

private theorem compactTwoCode_eq {d : ℕ} (A : AdjMatrix h) (root : Fin k ↪ Fin h)
    (bound : FlagCodeBound k 2 d) (flag : Fin 2 ↪ ↥(Set.range root)ᶜ) :
    compactTwoCode A (List.ofFn root) ((flag 0).1, (flag 1).1) =
      (rootFlagCode A root bound flag).val := by
  simp only [compactTwoCode, compactProfileCode_ofFn, List.length_ofFn]
  rfl

private def compactUnion (a b : Fin h × Fin h) : ℕ :=
  1 + (if b.1 = b.2 then 0 else 1) + (if a.2 = b.1 ∨ a.2 = b.2 then 0 else 1) +
    (if a.1 = a.2 ∨ a.1 = b.1 ∨ a.1 = b.2 then 0 else 1)

private theorem compactUnion_card (a b : Fin h × Fin h) :
    compactUnion a b = (({a.1, a.2} : Finset (Fin h)) ∪ {b.1, b.2}).card := by
  have hs : ({a.1, a.2} : Finset (Fin h)) ∪ {b.1, b.2} = insert a.1 (insert a.2 {b.1, b.2}) := by
    ext x
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  rw [hs]
  simp only [compactUnion, card_insert_eq_ite, mem_insert, mem_singleton, card_singleton]
  split_ifs <;> omega

private theorem compactUnion_eq (root : Fin k ↪ Fin h) (a b : Fin 2 ↪ ↥(Set.range root)ᶜ) :
    compactUnion ((a 0).1, (a 1).1) ((b 0).1, (b 1).1) = flagUnionSize a b := by
  let incl := Function.Embedding.subtype ((Set.range root)ᶜ)
  have hv : (univ : Finset (Fin 2)) = {0, 1} := by decide
  have hc := @Finset.card_map _ _ ((univ.map a) ∪ (univ.map b)) incl
  simpa [hv, incl, compactUnion_card, flagUnionSize, Finset.map_union] using hc

private def compactTwoTerm (n h k : ℕ) (coeff : ℕ → ℕ → ℤ)
    (a b : (Fin h × Fin h) × ℕ) : ℤ :=
  momentPairFactor n h k 2 (compactUnion a.1 b.1) * coeff a.2 b.2

private def compactMomentTwoOrdered (n : ℕ) (A : AdjMatrix h) (root : List (Fin h))
    (coeff : ℕ → ℕ → ℤ) : ℤ :=
  let bank := (compactPairs root).map fun p => (p, compactTwoCode A root p)
  (bank.map fun a => (bank.map fun b => compactTwoTerm n h root.length coeff a b).sum).sum

private def compactPairBank (A : AdjMatrix h) (root : List (Fin h)) : List ((Fin h × Fin h) × ℕ) :=
  (compactPairsBy root (fun x y => decide (x < y))).map fun p => (p, compactTwoCode A root p)

/-- Compute the flag code for each unordered pair once. -/
def compactMomentTwoTerm (n : ℕ) (A : AdjMatrix h) (root : List (Fin h))
    (coeff : ℕ → ℕ → ℤ) : ℤ :=
  let bank := compactPairBank A root
  4 * (bank.map fun a => (bank.map fun b => compactTwoTerm n h root.length coeff a b).sum).sum

/-- The two flag codes and the size of their union at each unordered pair event. -/
def compactMomentTwoKeys (A : AdjMatrix h) (root : List (Fin h)) : List (ℕ × ℕ × ℕ) :=
  let bank := compactPairBank A root
  bank.flatMap fun a => bank.map fun b => (a.2, b.2, compactUnion a.1 b.1)

theorem compactMomentTwoTerm_eq_keys (n : ℕ) (A : AdjMatrix h) (root : List (Fin h))
    (coeff : ℕ → ℕ → ℤ) :
    compactMomentTwoTerm n A root coeff =
      4 * ((compactMomentTwoKeys A root).map fun (a, b, u) =>
        momentPairFactor n h root.length 2 u * coeff a b).sum := by
  simp only [compactMomentTwoKeys, compactMomentTwoTerm, List.map_flatMap]
  simp only [List.flatMap, List.sum_flatten, List.map_map, compactTwoTerm, Function.comp_def]

theorem compactMomentTwoTerm_perm (n : ℕ) {A : AdjMatrix h} (hsymm : Symmetric A)
    (root : Fin k ↪ Fin h) (p : Equiv.Perm (Fin k)) (coeff : ℕ → ℕ → ℤ) :
    compactMomentTwoTerm n A (List.ofFn (p.toEmbedding.trans root)) coeff =
      compactMomentTwoTerm n A (List.ofFn root)
        (fun a b => coeff (permuteTwoFlagCode p a) (permuteTwoFlagCode p b)) := by
  simp only [compactMomentTwoTerm, compactPairBank, compactPairsBy, compactOutside_perm, List.length_ofFn,
    List.map_map, Function.comp_def]
  congr 1
  congr 1
  apply List.map_congr_left
  intro x _
  congr 1
  apply List.map_congr_left
  intro y _
  rcases x with ⟨x₁,x₂⟩
  rcases y with ⟨y₁,y₂⟩
  simp only [compactTwoTerm, compactTwoCode_perm hsymm]

theorem compactMomentTwoTerm_sum {ι : Type*} [Fintype ι] (n : ℕ) (A : AdjMatrix h)
    (root : List (Fin h)) (coeff : ι → ℕ → ℕ → ℤ) :
    (∑ i, compactMomentTwoTerm n A root (coeff i)) =
      compactMomentTwoTerm n A root (fun a b => ∑ i, coeff i a b) := by
  simp only [compactMomentTwoTerm, compactTwoTerm, ← mul_sum]
  simp_rw [sum_list_map_comm, ← mul_sum]

private theorem map_sum_twice (ts : List α) (f : α → ℤ) :
    ((ts.map fun x => 2 * f x).sum) = 2 * (ts.map f).sum := by
  induction ts with
  | nil => simp
  | cons x ts ih => simp [ih, mul_add]

private theorem compactMomentTwoTerm_eq_ordered (n : ℕ) (A : AdjMatrix h)
    (root : Fin k ↪ Fin h) (coeff : ℕ → ℕ → ℤ) :
    compactMomentTwoTerm n A (List.ofFn root) coeff =
      compactMomentTwoOrdered n A (List.ofFn root) coeff := by
  let L := List.ofFn root
  let ordered := compactPairs L
  let increasing := compactPairsBy L (fun x y => decide (x < y))
  let f (a b : Fin h × Fin h) := compactTwoTerm n h L.length coeff
    (a, compactTwoCode A L a) (b, compactTwoCode A L b)
  have codeSwap (x y : Fin h) : compactTwoCode A L (x, y) = compactTwoCode A L (y, x) := by
    unfold compactTwoCode
    exact min_comm _ _
  have left (b : Fin h × Fin h) (x y : Fin h) : f (x, y) b = f (y, x) b := by
    have union : compactUnion (x, y) b = compactUnion (y, x) b := by
      simp only [compactUnion_card]
      rw [Finset.pair_comm x y]
    unfold f compactTwoTerm
    rw [union, codeSwap x y]
  have right (a : Fin h × Fin h) (x y : Fin h) : f a (x, y) = f a (y, x) := by
    have union : compactUnion a (x, y) = compactUnion a (y, x) := by
      simp only [compactUnion_card]
      rw [Finset.pair_comm x y]
    unfold f compactTwoTerm
    rw [union, codeSwap x y]
  have inner (a : Fin h × Fin h) : (ordered.map (f a)).sum = 2 * (increasing.map (f a)).sum :=
    sum_compactPairs_lt root (f a) (right a)
  have outer : (ordered.map fun a => (ordered.map (f a)).sum).sum =
      2 * (increasing.map fun a => (ordered.map (f a)).sum).sum := by
    apply sum_compactPairs_lt root
    intro x y
    congr 1
    apply List.map_congr_left
    intro b _
    exact left b x y
  simp only [compactMomentTwoTerm, compactPairBank, compactMomentTwoOrdered, List.map_map]
  change 4 * (increasing.map fun a => (increasing.map (f a)).sum).sum =
    (ordered.map fun a => (ordered.map (f a)).sum).sum
  rw [outer]
  simp_rw [inner]
  rw [map_sum_twice, ← mul_assoc]
  rfl

theorem compactMomentTwoTerm_eq {d : ℕ} (n : ℕ) (A : AdjMatrix h) (root : Fin k ↪ Fin h)
    (bound : FlagCodeBound k 2 d) (coeff : ℕ → ℕ → ℤ) :
    compactMomentTwoTerm n A (List.ofFn root) coeff =
      blockRootExec n A root bound (fun a b => coeff a.val b.val) := by
  let _ := unusedFintype root
  rw [compactMomentTwoTerm_eq_ordered, blockRootExec_eq_pairs]
  simp only [compactMomentTwoOrdered, List.map_map, List.length_ofFn]
  rw [sum_compactPairs]
  apply sum_congr rfl
  intro a _
  simp only [Function.comp_apply]
  rw [sum_compactPairs]
  apply sum_congr rfl
  intro b _
  simp only [Function.comp_apply, compactTwoTerm, compactUnion_eq]
  rw [compactTwoCode_eq A root bound a, compactTwoCode_eq A root bound b]

/-- Evaluate a two-extension Gram block on cached compact root events. -/
def compactMomentTwoBlock {word : ℕ} (n : ℕ) (A : AdjMatrix h)
    (roots : CompactRootTable A k word) (coeff : ℕ → ℕ → ℤ) : ℤ :=
  let remaining := h - (k + 4)
  (remaining.descFactorial remaining : ℤ) *
    (roots.lists.map fun root => compactMomentTwoTerm n A root coeff).sum

theorem compactMomentTwoBlock_eq {word d : ℕ} (n : ℕ) (A : AdjMatrix h)
    (table : CompactRootTable A k word) (roots : RootSource A k word)
    (bound : FlagCodeBound k 2 d) (coeff : ℕ → ℕ → ℤ) :
    compactMomentTwoBlock n A table coeff =
      momentBlockExec n A roots bound (fun a b => coeff a.val b.val) := by
  unfold compactMomentTwoBlock momentBlockExec
  rw [table.correct, sum_compactRootLists]
  have hr : roots = matchingFintype A k (matrix k word) := Subsingleton.elim _ _
  rw [hr]
  simp only [show (2 * 2 : ℕ) = 4 by decide]
  congr 1
  apply sum_congr rfl
  intro root _
  exact compactMomentTwoTerm_eq n A root.1 bound coeff

theorem compactMomentTwoBlock_eq_fin {word d : ℕ} [NeZero d] (n : ℕ) (A : AdjMatrix h)
    (table : CompactRootTable A k word) (roots : RootSource A k word)
    (bound : FlagCodeBound k 2 d) (coeff : Fin d → Fin d → ℤ) :
    compactMomentTwoBlock n A table (fun a b => coeff (Fin.ofNat d a) (Fin.ofNat d b)) =
      momentBlockExec n A roots bound coeff := by
  have same (a : Fin d) : Fin.ofNat d a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  simpa only [same] using compactMomentTwoBlock_eq n A table roots bound
    (fun a b => coeff (Fin.ofNat d a) (Fin.ofNat d b))

end Erdos23Enumeration
