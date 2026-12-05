import DegreeFourStarOrbitScore
import DegreeFourStarPackedGram
import FlagReplayQuadraticMomentProof

/-! Score two-extension Gram rows by squares of sums of dense flag coefficients. -/

namespace Erdos23Catalogue.DegreeFourStarCoverage

open Erdos23Enumeration Erdos23RegularEight

private def flagValue (rank : ℕ → ℕ) (vector : Array ℤ) (a : ℕ) : ℤ :=
  vector[rank a]?.getD 0

def gramSquareTerm {h : ℕ} (n : ℕ) (B : AdjMatrix h) (root : List (Fin h))
    (vectors : DenseMomentVectors) (rank : ℕ → ℕ) : ℤ :=
  let bank := Erd23Core.gramPairBank B root
  let factor := Erd23Core.pairFactor n h root.length 2
  4 * (vectors.map fun (w, v) =>
    (w : ℤ) * Erd23Core.gramSquareBank
      (bank.map fun (p, a) => (p, flagValue rank v a))
      (factor 2) (factor 3) (factor 4)).sum

private theorem sum_commute {α β : Type*} (xs : List α) (ys : List β) (f : α → β → ℤ) :
    (xs.map fun x => (ys.map (f x)).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.sum_map_add, ih]

theorem gramSquareTerm_eq {h : ℕ} (n : ℕ) (B : AdjMatrix h) (root : List (Fin h))
    (vectors : DenseMomentVectors) (rank : ℕ → ℕ) :
    gramSquareTerm n B root vectors rank =
      compactMomentTwoTerm n B root (fun a b => vectorCoefficient vectors (rank a) (rank b)) := by
  let bank := Erd23Core.gramPairBank B root
  let factor (a b : (Fin h × Fin h) × ℕ) :=
    Erd23Core.pairFactor n h root.length 2 (Erd23Core.pairUnion a.1 b.1)
  let weight (v : Array ℤ) (p : (Fin h × Fin h) × ℕ) := flagValue rank v p.2
  have row (r : ℕ × Array ℤ) :
      (r.1 : ℤ) * Erd23Core.gramSquareBank (bank.map fun p => (p.1, weight r.2 p))
        (Erd23Core.pairFactor n h root.length 2 2)
        (Erd23Core.pairFactor n h root.length 2 3)
        (Erd23Core.pairFactor n h root.length 2 4) =
      (bank.map fun a => (bank.map fun b => factor a b *
        ((r.1 : ℤ) * weight r.2 a * weight r.2 b)).sum).sum := by
    have ordered (a : (Fin h × Fin h) × ℤ) (ha : a ∈ bank.map fun p => (p.1, weight r.2 p)) :
        a.1.1 < a.1.2 := by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      exact core_gramPairBank_ordered B root p hp
    have unique : ((bank.map fun p => (p.1, weight r.2 p)).map Prod.fst).Nodup := by
      simpa only [List.map_map, Function.comp_def] using core_gramPairBank_nodup B root
    rw [gramSquareBank_eq _ ordered unique]
    simp only [List.map_map, Function.comp_def, ← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    change (r.1 : ℤ) * (factor a b * (weight r.2 a * weight r.2 b)) = _
    ring
  rw [compactMomentTwoTerm_eq_keys, ← core_twoKeys]
  unfold gramSquareTerm
  apply congrArg ((4 : ℤ) * ·)
  have shape : Erd23Core.twoKeys B root =
      bank.flatMap fun a => bank.map fun b => (a.2, b.2, Erd23Core.pairUnion a.1 b.1) := rfl
  rw [shape]
  simp only [← core_pairFactor, List.flatMap, List.map_flatten, List.sum_flatten, List.map_map,
    Function.comp_def]
  erw [congrArg List.sum (List.map_congr_left (l := vectors) (fun r _ => row r)),
    sum_commute vectors bank]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [sum_commute vectors bank]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  rw [List.sum_map_mul_left]
  rfl

private def checkSign {k : ℕ} (recode : List (Fin k) → ℕ → ℕ) (domain : List ℕ) (rank : ℕ → ℕ)
    (v : Array ℤ) (positions : List (Fin k)) (sign : ℤ) : Bool :=
  domain.all fun a => decide (flagValue rank v (recode positions a) = sign * flagValue rank v a)

private def orbitRanks {k : ℕ} (recode : List (Fin k) → ℕ → ℕ) (domain : List ℕ) (rank : ℕ → ℕ)
    (autos : List (List (Fin k))) : List (List (ℕ × ℕ)) :=
  autos.map fun p => domain.map fun a => (rank a, rank (recode p a))

/-- The coordinate permutations that act on the supplied flag codes. -/
def twoOrbitRanks {k : ℕ} :=
  orbitRanks (k := k) permuteTwoFlagList

/-- Each checked permutation preserves the vector or changes its sign. -/
def checkRankSigns (maps : List (List (ℕ × ℕ))) (vectors : DenseMomentVectors) : Bool :=
  maps.all fun coords => vectors.all fun (_, v) =>
      coords.all (fun (i, j) => decide (v[j]?.getD 0 = v[i]?.getD 0)) ||
      coords.all (fun (i, j) => decide (v[j]?.getD 0 = -(v[i]?.getD 0)))

/-- Check the signs only on the flag codes used by the shortcut. -/
private def checkOrbitSignsWith {k : ℕ} (recode : List (Fin k) → ℕ → ℕ)
    (domain : List ℕ) (vectors : DenseMomentVectors)
    (rank : ℕ → ℕ) (autos : List (List (Fin k))) : Bool :=
  autos.all fun p => vectors.all fun (_, v) =>
    checkSign recode domain rank v p 1 || checkSign recode domain rank v p (-1)

private theorem checkOrbitSignsWith_eq_checkRankSigns {k : ℕ} (recode : List (Fin k) → ℕ → ℕ)
    (domain : List ℕ) (vectors : DenseMomentVectors) (rank : ℕ → ℕ) (autos : List (List (Fin k))) :
    checkOrbitSignsWith recode domain vectors rank autos =
      checkRankSigns (orbitRanks recode domain rank autos) vectors := by
  simp only [checkOrbitSignsWith, checkRankSigns, orbitRanks, checkSign, flagValue, List.all_map,
    Function.comp_def, one_mul, neg_one_mul]

def checkOrbitSigns {k : ℕ} (domain : List ℕ) (vectors : DenseMomentVectors)
    (rank : ℕ → ℕ) (autos : List (List (Fin k))) : Bool :=
  checkOrbitSignsWith permuteTwoFlagList domain vectors rank autos

theorem checkOrbitSigns_of_ranks {k : ℕ} (domain : List ℕ) (vectors : DenseMomentVectors)
    (rank : ℕ → ℕ) (autos : List (List (Fin k))) (maps : List (List (ℕ × ℕ)))
    (ranks : maps = twoOrbitRanks domain rank autos) (checked : checkRankSigns maps vectors = true) :
    checkOrbitSigns domain vectors rank autos = true := by
  rw [checkOrbitSigns, checkOrbitSignsWith_eq_checkRankSigns]
  change checkRankSigns (twoOrbitRanks domain rank autos) vectors = true
  rw [← ranks]
  exact checked

private theorem checkOrbitSignsWith_of_rows {k : ℕ} (recode : List (Fin k) → ℕ → ℕ)
    (domain : List ℕ) (vectors : DenseMomentVectors) (rank : ℕ → ℕ)
    (autos : List (List (Fin k)))
    (checked : ∀ row ∈ vectors, checkOrbitSignsWith recode domain [row] rank autos = true) :
    checkOrbitSignsWith recode domain vectors rank autos = true := by
  apply List.all_eq_true.mpr
  intro p hp
  apply List.all_eq_true.mpr
  intro row mem
  exact List.all_eq_true.mp (List.all_eq_true.mp (checked row mem) p hp) row (by simp)

theorem checkOrbitSigns_of_rows {k : ℕ} (domain : List ℕ) (vectors : DenseMomentVectors)
    (rank : ℕ → ℕ) (autos : List (List (Fin k)))
    (checked : ∀ row ∈ vectors, checkOrbitSigns domain [row] rank autos = true) :
    checkOrbitSigns domain vectors rank autos = true :=
  checkOrbitSignsWith_of_rows permuteTwoFlagList domain vectors rank autos checked

private theorem denseCoeff_preserved {k : ℕ} (recode : List (Fin k) → ℕ → ℕ)
    (domain : List ℕ) (vectors : DenseMomentVectors)
    (rank : ℕ → ℕ) (autos : List (List (Fin k)))
    (checked : checkOrbitSignsWith recode domain vectors rank autos = true) {a b : ℕ}
    (aIn : a ∈ domain) (bIn : b ∈ domain) (p : List (Fin k)) (hp : p ∈ autos) :
    vectorCoefficient vectors (rank (recode p a)) (rank (recode p b)) =
      vectorCoefficient vectors (rank a) (rank b) := by
  unfold vectorCoefficient
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨w, v⟩ hv
  have check := List.all_eq_true.mp (List.all_eq_true.mp checked p hp) (w, v) hv
  have signed (s : ℤ) (sq : s * s = 1) (passes : checkSign recode domain rank v p s = true) :
      (w : ℤ) * flagValue rank v (recode p a) * flagValue rank v (recode p b) =
      (w : ℤ) * flagValue rank v a * flagValue rank v b := by
    have sa := of_decide_eq_true (List.all_eq_true.mp passes a aIn)
    have sb := of_decide_eq_true (List.all_eq_true.mp passes b bIn)
    rw [sa, sb]
    calc
      _ = s * s * ((w : ℤ) * flagValue rank v a * flagValue rank v b) := by ring
      _ = _ := by rw [sq, one_mul]
  rcases Bool.or_eq_true_iff.mp check with plus | minus
  · exact signed 1 (by decide) plus
  · exact signed (-1) (by decide) minus

/-- Use one root order where every pair code lies in the signed domain. -/
def signedGramSquareTerm {h k : ℕ} (n : ℕ) (B : AdjMatrix h) (root : List (Fin h))
    (domain : List ℕ) (vectors : DenseMomentVectors) (rank : ℕ → ℕ)
    (autos : List (List (Fin k))) : ℤ :=
  if (Erd23Core.gramPairBank B root).all (fun p => domain.contains p.2) then
    (autos.length : ℤ) * gramSquareTerm n B root vectors rank
  else compactMomentTwoTerm n B root
    (gramTwoOrbitCoefficient autos (fun a b => vectorCoefficient vectors (rank a) (rank b)))

theorem signedGramSquareTerm_eq {h k : ℕ} (n : ℕ) (B : AdjMatrix h) (root : List (Fin h))
    (domain : List ℕ) (vectors : DenseMomentVectors) (rank : ℕ → ℕ)
    (autos : List (List (Fin k))) (checked : checkOrbitSigns domain vectors rank autos = true) :
    signedGramSquareTerm n B root domain vectors rank autos = compactMomentTwoTerm n B root
      (gramTwoOrbitCoefficient autos (fun a b => vectorCoefficient vectors (rank a) (rank b))) := by
  classical
  unfold signedGramSquareTerm
  split
  next cover =>
    rw [gramSquareTerm_eq, compactMomentTwoTerm_eq_keys, compactMomentTwoTerm_eq_keys, ← core_twoKeys,
      mul_left_comm (autos.length : ℤ) 4]
    apply congrArg ((4 : ℤ) * ·)
    simp only [← core_pairFactor, ← List.sum_map_mul_left]
    have shape : Erd23Core.twoKeys B root =
        (Erd23Core.gramPairBank B root).flatMap fun a =>
          (Erd23Core.gramPairBank B root).map fun b => (a.2, b.2, Erd23Core.pairUnion a.1 b.1) := rfl
    rw [shape]
    apply congrArg List.sum
    apply List.map_congr_left
    intro triple mem
    obtain ⟨a, ha, memRight⟩ := List.mem_flatMap.mp mem
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp memRight
    have aIn := List.contains_iff_mem.mp (List.all_eq_true.mp cover a ha)
    have bIn := List.contains_iff_mem.mp (List.all_eq_true.mp cover b hb)
    unfold gramTwoOrbitCoefficient
    rw [List.map_congr_left (l := autos)
      (denseCoeff_preserved permuteTwoFlagList domain vectors rank autos checked aIn bIn)]
    simp [mul_left_comm]
  · rfl

def OrbitTaggedGroup.ofSignedGramTwo {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    {models : ℕ → List ℕ} (base : TaggedGroup n h context models)
    (word : ℕ) (fit : k + 4 ≤ h) (hd : degree (matrix (k + 1) word) 0 = 4)
    (rows : GramRows) (vectors : DenseMomentVectors) (rank : ℕ → ℕ)
    (correct : (fun a b => vectorCoefficient vectors (rank a) (rank b)) = gramCoeff rows)
    (source_eq : base.source = RootSuppliedGroup.ofGramTwoWithCoefficient word fit hd rows
      (fun a b => vectorCoefficient vectors (rank a) (rank b)) correct)
    (autos : List (List (Fin (k + 1)))) (autos_eq :
      autos = pinnedCompactRootLists (matrix (k + 1) word) (matrix (k + 1) word) 0)
    (domain : List ℕ) (checked : checkOrbitSigns domain vectors rank autos = true) :
    OrbitTaggedGroup n h context models where
  base := base
  evaluate B tags :=
    if checkSymmetry B then
      let left := h - (k + 4)
      (left.descFactorial left : ℤ) *
        ((Erd23Core.taggedRepresentatives (tags k) word).map fun root =>
          signedGramSquareTerm n B root domain vectors rank autos).sum
    else base.evaluate B tags
  evaluate_eq B tags tagged := by
    let plain := OrbitTaggedGroup.ofGramTwo base word fit hd rows _ correct source_eq autos autos_eq
      (gramTwoOrbitCoefficient autos (fun a b => vectorCoefficient vectors (rank a) (rank b))) rfl
    have equal := plain.evaluate_eq B tags tagged
    change plain.evaluate B tags = base.evaluate B tags at equal
    refine Eq.trans ?_ equal
    unfold plain OrbitTaggedGroup.ofGramTwo
    simp only [signedGramSquareTerm_eq n B _ domain vectors rank autos checked]

def checkOneOrbitSigns {k : ℕ} (domain : List ℕ) (vectors : DenseMomentVectors)
    (rank : ℕ → ℕ) (autos : List (List (Fin k))) : Bool :=
  checkOrbitSignsWith permuteProfileList domain vectors rank autos

def oneOrbitRanks {k : ℕ} :=
  orbitRanks (k := k) permuteProfileList

theorem checkOneOrbitSigns_of_ranks {k : ℕ} (domain : List ℕ) (vectors : DenseMomentVectors)
    (rank : ℕ → ℕ) (autos : List (List (Fin k))) (maps : List (List (ℕ × ℕ)))
    (ranks : maps = oneOrbitRanks domain rank autos) (checked : checkRankSigns maps vectors = true) :
    checkOneOrbitSigns domain vectors rank autos = true := by
  rw [checkOneOrbitSigns, checkOrbitSignsWith_eq_checkRankSigns]
  change checkRankSigns (oneOrbitRanks domain rank autos) vectors = true
  rw [← ranks]
  exact checked

theorem checkOneOrbitSigns_of_rows {k : ℕ} (domain : List ℕ) (vectors : DenseMomentVectors)
    (rank : ℕ → ℕ) (autos : List (List (Fin k)))
    (checked : ∀ row ∈ vectors, checkOneOrbitSigns domain [row] rank autos = true) :
    checkOneOrbitSigns domain vectors rank autos = true :=
  checkOrbitSignsWith_of_rows permuteProfileList domain vectors rank autos checked

/-- Score one extension order when the representative uses only the checked codes. -/
def signedGramOneTerm {h k : ℕ} (n : ℕ) (B : AdjMatrix h) (root : List (Fin h))
    (domain : List ℕ) (vectors : DenseMomentVectors) (rank : ℕ → ℕ)
    (autos : List (List (Fin k))) : ℤ :=
  let coeff a b := vectorCoefficient vectors (rank a) (rank b)
  if (Erd23Core.outside root).all (fun x => domain.contains (Erd23Core.profile B root x)) then
    (autos.length : ℤ) * compactMomentOneTerm n B root coeff
  else compactMomentOneTerm n B root (gramOneOrbitCoefficient autos coeff)

theorem signedGramOneTerm_eq {h k : ℕ} (n : ℕ) (B : AdjMatrix h) (root : List (Fin h))
    (domain : List ℕ) (vectors : DenseMomentVectors) (rank : ℕ → ℕ)
    (autos : List (List (Fin k))) (checked : checkOneOrbitSigns domain vectors rank autos = true) :
    signedGramOneTerm n B root domain vectors rank autos = compactMomentOneTerm n B root
      (gramOneOrbitCoefficient autos (fun a b => vectorCoefficient vectors (rank a) (rank b))) := by
  unfold signedGramOneTerm
  dsimp only
  split
  next cover =>
    rw [compactMomentOneTerm_eq_keys, compactMomentOneTerm_eq_keys, ← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro tuple mem
    unfold oneKeys at mem
    obtain ⟨a, ha, step⟩ := List.mem_flatMap.mp mem
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp step
    have hit (p : Fin h × ℕ)
        (mem : p ∈ (Erd23Core.outside root).map fun x => (x, Erd23Core.profile B root x)) :
        p.2 ∈ domain := by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
      exact List.contains_iff_mem.mp (List.all_eq_true.mp cover x hx)
    unfold gramOneOrbitCoefficient
    dsimp only
    rw [List.map_congr_left (l := autos)
      (denseCoeff_preserved permuteProfileList domain vectors rank autos checked (hit a ha) (hit b hb))]
    simp [mul_left_comm]
  · rfl

def OrbitTaggedGroup.ofSignedGramOne {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    {models : ℕ → List ℕ} (base : TaggedGroup n h context models)
    (word : ℕ) (fit : k + 2 ≤ h) (hd : degree (matrix (k + 1) word) 0 = 4)
    (rows : GramRows) (vectors : DenseMomentVectors) (rank : ℕ → ℕ)
    (correct : (fun a b => vectorCoefficient vectors (rank a) (rank b)) = gramCoeff rows)
    (source_eq : base.source = RootSuppliedGroup.ofGramOneWithCoefficient word fit hd rows
      (fun a b => vectorCoefficient vectors (rank a) (rank b)) correct)
    (autos : List (List (Fin (k + 1)))) (autos_eq :
      autos = pinnedCompactRootLists (matrix (k + 1) word) (matrix (k + 1) word) 0)
    (domain : List ℕ) (checked : checkOneOrbitSigns domain vectors rank autos = true) :
    OrbitTaggedGroup n h context models where
  base := base
  evaluate B tags :=
    let left := h - (k + 2)
    (left.descFactorial left : ℤ) *
      ((Erd23Core.taggedRepresentatives (tags k) word).map fun root =>
        signedGramOneTerm n B root domain vectors rank autos).sum
  evaluate_eq B tags tagged := by
    let plain := OrbitTaggedGroup.ofGramOne base word fit hd rows _ correct source_eq autos autos_eq
      (gramOneOrbitCoefficient autos (fun a b => vectorCoefficient vectors (rank a) (rank b))) rfl
    have equal := plain.evaluate_eq B tags tagged
    change plain.evaluate B tags = base.evaluate B tags at equal
    refine Eq.trans ?_ equal
    unfold plain OrbitTaggedGroup.ofGramOne
    simp only [signedGramOneTerm_eq n B _ domain vectors rank autos checked]

end Erdos23Catalogue.DegreeFourStarCoverage
