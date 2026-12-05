import IndependentCoreBox
import IndependentCoreMasks

/-! Enumerate the sharp thirteen-vertex core layouts with certified pruning. -/

namespace Erdos23Enumeration.IndependentCoreLayout

open Finset N5Reduction.IndependentCoreSlope

def innerDegree {h t : ℕ} (profiles : Fin t → ℕ) (i : Fin h) : ℕ :=
  ∑ j, ((profiles j).testBit i.val).toNat

def outerDegree {t : ℕ} (h : ℕ) (tail : AdjMatrix t) (profiles : Fin t → ℕ) (j : Fin t) : ℕ :=
  degree tail j + maskWeight h (profiles j)

def coreSquares {t : ℕ} (h : ℕ) (tail : AdjMatrix t) (profiles : Fin t → ℕ) : ℕ :=
  (∑ i : Fin h, innerDegree profiles i ^ 2) +
    ∑ j : Fin t, outerDegree h tail profiles j ^ 2

def maskPenalty (h mask : ℕ) : ℕ :=
  min (maskWeight h mask) (h - maskWeight h mask)

def corePenalty {t : ℕ} (h : ℕ) (profiles : Fin t → ℕ) : ℕ :=
  ∑ j, maskPenalty h (profiles j)

def maxCoreSquares (e : ℕ) : ℕ := 240 + 10 * (e - 26)

def tightCoreCap (e : ℕ) : ℕ := if e = 26 then 208 else 226

def tightDegreeCap (e : ℕ) : ℕ := if e = 26 then 4 else 5

structure SharpAssignment {t : ℕ} (h : ℕ) (tail : AdjMatrix t) (e K : ℕ)
    (profiles : Fin t → ℕ) : Prop where
  profileBound : ∀ j, profiles j < 2^h
  compatible : compatibleProfiles h tail profiles
  ordered : columnsOrdered h (List.ofFn profiles)
  cross_eq : (∑ j, maskWeight h (profiles j)) = K
  outerBound : ∀ j, outerDegree h tail profiles j ≤ 9
  innerBound : ∀ i : Fin h, innerDegree profiles i ≤ 9
  squares : coreSquares h tail profiles ≤ maxCoreSquares e
  sharp : ¬ slopeInequality e (coreSquares h tail profiles) 3 2 h (corePenalty h profiles)

private def squaredBounds {α : Type*} (s : Finset α) (lower upper : α → ℕ) (total : ℕ) : ℕ :=
  minimumSquares s.card total +
    ∑ x ∈ s, intervalSquareCorrection (total / s.card) (lower x) (upper x)

private theorem squaredBounds_le {α : Type*} (s : Finset α) (lower upper actual : α → ℕ)
    (total : ℕ) (eq_total : (∑ x ∈ s, actual x) = total)
    (hl : ∀ x ∈ s, lower x ≤ actual x) (hu : ∀ x ∈ s, actual x ≤ upper x) :
    squaredBounds s lower upper total ≤ ∑ x ∈ s, actual x ^ 2 := by
  simpa only [squaredBounds, eq_total] using minimumSquares_box_le s actual lower upper hl hu

private def seen (t length : ℕ) : Finset (Fin t) :=
  univ.filter (fun j => j.val < length)

private theorem mem_seen {t length : ℕ} (j : Fin t) :
    j ∈ seen t length ↔ j.val < length := by simp [seen]

private def availableCount {t : ℕ} (h : ℕ) (tail : AdjMatrix t)
    (current : List ℕ) (j : Fin t) : ℕ :=
  min (9 - degree tail j) (maskWeight h (availableBits h tail current j))

private def seenCross (h t : ℕ) (current : List ℕ) : ℕ :=
  ∑ j ∈ seen t current.length, maskWeight h (listProfile current j.val)

private def unseenCross (h t : ℕ)
    (K : ℕ) (current : List ℕ) : ℕ :=
  K - seenCross h t current

private def prefixInner (t : ℕ) {h : ℕ} (current : List ℕ) (i : Fin h) : ℕ :=
  innerDegree (fun j : Fin t => listProfile current j.val) i

private def squaresLower {t : ℕ} (h : ℕ) (tail : AdjMatrix t)
    (K : ℕ) (current : List ℕ) : ℕ :=
  let S := seen t current.length
  let U := Sᶜ
  let inner := prefixInner t current
  let base := degree tail
  let available := availableCount h tail current
  let assigned :=
    ∑ j ∈ S, (base j + maskWeight h (listProfile current j.val)) ^ 2
  let unassigned := squaredBounds U base (fun j => base j + available j)
    ((∑ j ∈ U, base j) + unseenCross h t K current)
  squaredBounds (univ : Finset (Fin h)) inner (fun i => min 9 (inner i + U.card)) K +
    (assigned + unassigned)

private def penaltyUpper {t : ℕ} (h : ℕ) (tail : AdjMatrix t)
    (K : ℕ) (current : List ℕ) : ℕ :=
  let S := seen t current.length
  let assigned := ∑ j ∈ S, maskPenalty h (listProfile current j.val)
  let remaining := unseenCross h t K current
  let possible := ∑ j ∈ Sᶜ, min (availableCount h tail current j) (h / 2)
  assigned + min remaining (2 * possible - remaining)

/-- Check the remaining cross incidences, the square bound, and the sharp penalty bound. -/
def keepCorePrefix {t : ℕ} (h : ℕ) (tail : AdjMatrix t) (e K : ℕ)
    (current : List ℕ) : Bool :=
  decide (seenCross h t current ≤ K ∧
    unseenCross h t K current ≤
      (∑ j ∈ (seen t current.length)ᶜ, availableCount h tail current j) ∧
    squaresLower h tail K current ≤ maxCoreSquares e ∧
    ¬ slopeInequality e (squaresLower h tail K current) 3 2 h (penaltyUpper h tail K current))

/-- Candidate profiles for the sharp core census on one prescribed tail. -/
def sharpAssignments {t : ℕ} (h : ℕ) (tail : AdjMatrix t) (e K : ℕ) : List (List ℕ) :=
  generateProfiles (tailChoices h tail) (keepCorePrefix h tail e K) t []

private theorem tail_available_of_sharp {t h e K : ℕ} {tail : AdjMatrix t}
    {profiles : Fin t → ℕ} (sharp : SharpAssignment h tail e K profiles) (k : ℕ) (j : Fin t) :
    maskWeight h (profiles j) ≤ availableCount h tail ((List.ofFn profiles).take k) j := by
  unfold availableCount
  apply le_min
  · have h := sharp.outerBound j
    change degree tail j + maskWeight _ (profiles j) ≤ 9 at h
    omega
  · exact maskWeight_le_of_bits (profile_bits_available sharp.compatible k j)

theorem sum_innerDegree {t h : ℕ} (profiles : Fin t → ℕ) :
    (∑ i : Fin h, innerDegree profiles i) = ∑ j, maskWeight h (profiles j) := by
  simp only [innerDegree, maskWeight_eq]
  exact sum_comm

private theorem part_innerDegree {t h k : ℕ} (profiles : Fin t → ℕ) (i : Fin h) :
    prefixInner t ((List.ofFn profiles).take k) i =
      ∑ j ∈ seen t k, ((profiles j).testBit i.val).toNat := by
  let current := (List.ofFn profiles).take k
  let S := seen t k
  let f (j : Fin t) := ((listProfile current j.val).testBit i.val).toNat
  have out : ∑ j ∈ Sᶜ, f j = 0 := by
    apply sum_eq_zero
    intro j hj
    have past : k ≤ j.val := by simpa [S, mem_seen] using (mem_compl.mp hj)
    simp [f, current, listProfile_take_of_le profiles j past]
  change (∑ j, f j) = _
  rw [← sum_add_sum_compl S f, out, add_zero]
  apply sum_congr rfl
  intro j hj
  have past : j.val < k := (mem_seen j).mp hj
  simp [f, current, listProfile_take_of_lt profiles j past]

private theorem sharp_prefix_checks {t h e K : ℕ} {tail : AdjMatrix t} {profiles : Fin t → ℕ}
    (hh : h % 2 = 0) (sharp : SharpAssignment h tail e K profiles)
    (k : ℕ) (hk : k ≤ t) :
    keepCorePrefix h tail e K ((List.ofFn profiles).take k) = true ∧
      squaresLower h tail K ((List.ofFn profiles).take k) ≤ coreSquares h tail profiles := by
  let current := (List.ofFn profiles).take k
  let S := seen t current.length
  let U := Sᶜ
  let weight (j : Fin t) := maskWeight h (profiles j)
  let avail := availableCount h tail current
  let partDegree := prefixInner t (h := h) current
  have len : current.length = k := by simp [current, List.length_take, Nat.min_eq_left hk]
  have agree (f : Fin t → ℕ → ℕ) :
      (∑ j ∈ S, f j (listProfile current j.val)) = ∑ j ∈ S, f j (profiles j) := by
    apply sum_congr rfl
    intro j hj
    have old : j.val < k := by
      rw [← len]
      exact (mem_seen j).mp hj
    rw [show listProfile current j.val = profiles j from listProfile_take_of_lt profiles j old]
  have seenEq : seenCross h t current = ∑ j ∈ S, weight j := agree (fun _ => maskWeight h)
  have cross := sum_add_sum_compl S weight
  rw [sharp.cross_eq] at cross
  change (∑ j ∈ S, weight j) + (∑ j ∈ U, weight j) = K at cross
  have crossSmall : seenCross h t current ≤ K := by rw [seenEq]; omega
  have remEq : unseenCross h t K current = ∑ j ∈ U, weight j := by
    rw [unseenCross, seenEq]
    omega
  have allowed (j : Fin t) : weight j ≤ avail j := tail_available_of_sharp sharp k j
  have enough : unseenCross h t K current ≤ ∑ j ∈ U, avail j := by
    rw [remEq]
    exact sum_le_sum fun j _ => allowed j
  have partEq (i : Fin h) : partDegree i = ∑ j ∈ S, ((profiles j).testBit i.val).toNat := by
    simpa only [S, len] using part_innerDegree (k := k) profiles i
  have itsSum : (∑ i : Fin h, innerDegree profiles i) = K :=
    (sum_innerDegree profiles).trans sharp.cross_eq
  have inside (i : Fin h) :
      partDegree i ≤ innerDegree profiles i ∧
        innerDegree profiles i ≤ min 9 (partDegree i + U.card) := by
    have split := sum_add_sum_compl S (fun j => ((profiles j).testBit i.val).toNat)
    change _ + (∑ j ∈ U, ((profiles j).testBit i.val).toNat) = innerDegree profiles i at split
    rw [← partEq i] at split
    have cap : ∑ j ∈ U, ((profiles j).testBit i.val).toNat ≤ U.card := by
      calc
        _ ≤ ∑ _j ∈ U, 1 := sum_le_sum (fun j _ => by cases (profiles j).testBit i.val <;> decide)
        _ = _ := by simp
    exact ⟨by omega, le_min (sharp.innerBound i) (by omega)⟩
  have innerSq := squaredBounds_le univ partDegree (fun i => min 9 (partDegree i + U.card))
    (innerDegree profiles) K itsSum (fun i _ => (inside i).1) (fun i _ => (inside i).2)
  have outerTotal : (∑ j ∈ U, outerDegree h tail profiles j) =
      (∑ j ∈ U, degree tail j) + unseenCross h t K current := by
    simp only [outerDegree, sum_add_distrib, remEq]
    rfl
  have outerSq := squaredBounds_le U (degree tail) (fun j => degree tail j + avail j)
    (outerDegree h tail profiles) _ outerTotal (fun j _ => Nat.le_add_right _ _)
    (fun j _ => Nat.add_le_add_left (allowed j) _)
  have sq : squaresLower h tail K current ≤ coreSquares h tail profiles := by
    unfold squaresLower coreSquares
    dsimp only
    rw [agree (fun j mask => (degree tail j + maskWeight h mask)^2),
      ← sum_add_sum_compl S (fun j => outerDegree h tail profiles j ^ 2)]
    exact Nat.add_le_add innerSq (Nat.add_le_add_left outerSq _)
  have cut : corePenalty h profiles ≤ penaltyUpper h tail K current := by
    have rest := remainingPenalty_le U h hh weight avail
      (fun j _ => maskWeight_le_width h (profiles j)) (fun j _ => allowed j)
    unfold corePenalty penaltyUpper
    dsimp only
    rw [agree (fun _ mask => maskPenalty h mask), ← sum_add_sum_compl S,
      remEq]
    exact Nat.add_le_add_left rest _
  refine ⟨?_, sq⟩
  change keepCorePrefix h tail e K current = true
  unfold keepCorePrefix
  apply decide_eq_true
  refine ⟨crossSmall, enough, sq.trans sharp.squares, ?_⟩
  intro contradicts
  apply sharp.sharp
  unfold slopeInequality at contradicts ⊢
  omega

theorem sharp_prefix_kept {t h e K : ℕ} {tail : AdjMatrix t} {profiles : Fin t → ℕ}
    (hh : h % 2 = 0) (sharp : SharpAssignment h tail e K profiles) (k : ℕ) (hk : k ≤ t) :
    keepCorePrefix h tail e K ((List.ofFn profiles).take k) = true :=
  (sharp_prefix_checks hh sharp k hk).1

theorem sharpAssignment_mem {t h e K : ℕ} {tail : AdjMatrix t} {profiles : Fin t → ℕ}
    (hh : h % 2 = 0) (sharp : SharpAssignment h tail e K profiles) :
    List.ofFn profiles ∈ sharpAssignments h tail e K := by
  unfold sharpAssignments
  suffices found : [] ++ List.ofFn profiles ∈
      generateProfiles (tailChoices h tail) (keepCorePrefix h tail e K) (List.ofFn profiles).length [] by
    simpa only [List.length_ofFn, List.nil_append] using found
  apply mem_generateProfiles
  · intro k hk
    simpa only [List.nil_append] using sharp_prefix_kept hh sharp k (by simpa using hk)
  · intro j hj
    have jlt : j < t := by simpa using hj
    simpa only [List.nil_append, List.getElem_ofFn] using
      profile_mem_tailChoices sharp.profileBound sharp.compatible sharp.ordered sharp.outerBound ⟨j, jlt⟩

private def listSum {α : Type*} (rows : List α) (f : α → ℕ) : ℕ :=
  (rows.map f).sum

private theorem listSum_eq {α : Type*} [DecidableEq α] {rows : List α}
    (nd : rows.Nodup) (f : α → ℕ) : listSum rows f = ∑ j ∈ rows.toFinset, f j :=
  (List.sum_toFinset f nd).symm

private def earlyRows (t k : ℕ) : List (Fin t) :=
  (List.finRange t).filter (fun j => decide (j.val < k))

private def lateRows (t k : ℕ) : List (Fin t) :=
  (List.finRange t).filter (fun j => decide (k ≤ j.val))

private theorem earlyRows_toFinset (t k : ℕ) :
    (earlyRows t k).toFinset = seen t k := by
  simp [earlyRows, seen, List.toFinset_filter]

private theorem lateRows_toFinset (t k : ℕ) :
    (lateRows t k).toFinset = (seen t k)ᶜ := by
  ext j
  simp [lateRows, seen]

private theorem earlyRows_nodup (t k : ℕ) :
    (earlyRows t k).Nodup := (List.nodup_finRange t).filter _

private theorem lateRows_nodup (t k : ℕ) :
    (lateRows t k).Nodup := (List.nodup_finRange t).filter _

private theorem listDegree_eq {t : ℕ} (tail : AdjMatrix t) (j : Fin t) :
    listSum (List.finRange t) (fun k => (tail j k).toNat) = degree tail j := by
  rw [listSum_eq (List.nodup_finRange _), List.toFinset_finRange]
  unfold degree
  apply sum_congr rfl
  intro k _
  cases tail j k <;> rfl

private def listSquareLower {α : Type*} (rows : List α) (lower upper : α → ℕ) (total : ℕ) : ℕ :=
  minimumSquares rows.length total +
    listSum rows (fun x => intervalSquareCorrection (total / rows.length) (lower x) (upper x))

private theorem listSquareLower_eq {α : Type*} [DecidableEq α] {rows : List α}
    (nd : rows.Nodup) (lower upper : α → ℕ) (total : ℕ) :
    listSquareLower rows lower upper total = squaredBounds rows.toFinset lower upper total := by
  unfold listSquareLower squaredBounds
  rw [listSum_eq nd, List.toFinset_card_of_nodup nd]

/-- Evaluate the prefix checks using cached degrees and lists of rows. -/
def keepCorePrefixDegrees {t : ℕ} (h : ℕ) (tail : AdjMatrix t) (base : Fin t → ℕ) (e K : ℕ)
    (current : List ℕ) : Bool :=
  let early := earlyRows t current.length
  let late := lateRows t current.length
  let inner := List.finRange h
  let weight (j : Fin t) := maskWeightFast h (listProfile current j.val)
  let occupied (j : Fin t) :=
    (early.map fun k => if tail j k then listProfile current k.val else 0).foldr (· ||| ·) 0
  let count (j : Fin t) :=
    min (9 - base j) (maskWeightFast h ((2^h - 1) ^^^ occupied j))
  let cross := listSum early weight
  let remaining := K - cross
  decide (cross ≤ K) && decide (remaining ≤ listSum late count) &&
    (let partDegree (i : Fin h) :=
       listSum early (fun j => ((listProfile current j.val).testBit i.val).toNat)
     let inside := listSquareLower inner partDegree (fun i => min 9 (partDegree i + late.length)) K
     let assigned := listSum early (fun j => (base j + weight j) ^ 2)
     let outside := listSquareLower late base (fun j => base j + count j)
       (listSum late base + remaining)
     let lower := inside + (assigned + outside)
     decide (lower ≤ maxCoreSquares e) &&
       (let fixed := listSum early (fun j => min (weight j) (h - weight j))
        let possible := listSum late (fun j => min (count j) (h / 2))
        let upper := fixed + min remaining (2 * possible - remaining)
        decide (¬ slopeInequality e lower 3 2 h upper)))

private theorem occupied_earlyRows {t : ℕ} (tail : AdjMatrix t) (current : List ℕ)
    (j : Fin t) :
    ((earlyRows t current.length).map fun k =>
      if tail j k then listProfile current k.val else 0).foldr (· ||| ·) 0 =
        occupiedBits tail current j := by
  have zero (k : Fin t) (past : current.length ≤ k.val) : listProfile current k.val = 0 := by
    simp [listProfile, List.getElem?_eq_none past]
  unfold occupiedBits earlyRows
  generalize List.finRange t = rows
  induction rows with
  | nil => rfl
  | cons k rows ih =>
    by_cases prior : k.val < current.length
    · simp [prior, ih]
    · have eq := zero k (by omega)
      simp [prior, eq, ih]

private theorem partial_earlyRows {t h : ℕ} (current : List ℕ) (i : Fin h) :
    listSum (earlyRows t current.length)
        (fun j => ((listProfile current j.val).testBit i.val).toNat) =
      prefixInner t current i := by
  rw [listSum_eq (earlyRows_nodup _ _), earlyRows_toFinset]
  unfold prefixInner innerDegree
  rw [← sum_add_sum_compl (seen t current.length)]
  have zero : (∑ j ∈ (seen t current.length)ᶜ,
      ((listProfile current j.val).testBit i.val).toNat) = 0 := by
    apply sum_eq_zero
    intro j hj
    have past : current.length ≤ j.val := by simpa [seen] using hj
    simp [listProfile, List.getElem?_eq_none past]
  rw [zero, add_zero]

theorem keepCorePrefixDegrees_eq {t : ℕ} (h : ℕ) (tail : AdjMatrix t) (base : Fin t → ℕ)
    (cached : ∀ j, base j = degree tail j) (e K : ℕ) (current : List ℕ) :
    keepCorePrefixDegrees h tail base e K current = keepCorePrefix h tail e K current := by
  have baseEq : base = degree tail := funext cached
  subst base
  have lateCard : (lateRows t current.length).length = ((seen t current.length)ᶜ).card := by
    rw [← lateRows_toFinset, List.toFinset_card_of_nodup (lateRows_nodup _ _)]
  have part (i : Fin h) :
      (∑ j ∈ seen t current.length, ((listProfile current j.val).testBit i.val).toNat) =
        prefixInner t current i := by
    rw [← earlyRows_toFinset, ← listSum_eq (earlyRows_nodup _ _), partial_earlyRows]
  have mask : 2 ^ h - 1 = encodeMask h (fun _ => true) := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp [Nat.testBit_two_pow_sub_one, testBit_encodeMask]
  apply Bool.eq_iff_iff.mpr
  unfold keepCorePrefixDegrees keepCorePrefix squaresLower penaltyUpper unseenCross seenCross
  dsimp only
  simp only [listSquareLower_eq (List.nodup_finRange _), listSquareLower_eq (lateRows_nodup _ _),
    List.toFinset_finRange, lateCard, occupied_earlyRows,
    listSum_eq (earlyRows_nodup _ _), listSum_eq (lateRows_nodup _ _),
    earlyRows_toFinset, lateRows_toFinset, availableCount, availableBits, part, mask,
    maskWeightFast_eq, maskPenalty,
    Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  exact Eq.to_iff decide_eq_true_eq.symm

/-- Evaluate the prefix checks by traversing lists of rows. -/
def keepCorePrefixList {t : ℕ} (h : ℕ) (tail : AdjMatrix t) (e K : ℕ)
    (current : List ℕ) : Bool :=
  keepCorePrefixDegrees h tail
    (fun j => listSum (List.finRange t) (fun k => (tail j k).toNat)) e K current

theorem keepCorePrefixList_eq {t : ℕ} (h : ℕ) (tail : AdjMatrix t) (e K : ℕ)
    (current : List ℕ) : keepCorePrefixList h tail e K current = keepCorePrefix h tail e K current :=
  keepCorePrefixDegrees_eq h tail _ (listDegree_eq tail) e K current

/-- Add an upper bound for the square sum to the sharp layout search. -/
def keepCappedPrefix {t : ℕ} (h : ℕ) (tail : AdjMatrix t) (e K cap : ℕ)
    (current : List ℕ) : Bool :=
  decide (squaresLower h tail K current ≤ cap) && keepCorePrefixList h tail e K current

def cappedAssignments {t : ℕ} (h : ℕ) (tail : AdjMatrix t) (e K cap : ℕ) : List (List ℕ) :=
  generateProfiles (tailChoicesList h tail) (keepCappedPrefix h tail e K cap) t []

theorem sharpAssignment_mem_capped {t h e K cap : ℕ} {tail : AdjMatrix t} {profiles : Fin t → ℕ}
    (hh : h % 2 = 0) (sharp : SharpAssignment h tail e K profiles)
    (squares : coreSquares h tail profiles ≤ cap) :
    List.ofFn profiles ∈ cappedAssignments h tail e K cap := by
  unfold cappedAssignments
  suffices found : [] ++ List.ofFn profiles ∈
      generateProfiles (tailChoicesList h tail) (keepCappedPrefix h tail e K cap)
        (List.ofFn profiles).length [] by
    simpa only [List.length_ofFn, List.nil_append] using found
  apply mem_generateProfiles
  · intro k hk
    have hk' : k ≤ t := by simpa using hk
    obtain ⟨kept, bound⟩ := sharp_prefix_checks hh sharp k hk'
    simp only [List.nil_append, keepCappedPrefix, keepCorePrefixList_eq, kept,
      Bool.and_true, decide_eq_true_eq]
    exact bound.trans squares
  · intro j hj
    have jlt : j < t := by simpa using hj
    simpa only [List.nil_append, List.getElem_ofFn, tailChoicesList_eq] using
      profile_mem_tailChoices sharp.profileBound sharp.compatible sharp.ordered sharp.outerBound ⟨j, jlt⟩

def tightChoices {t : ℕ} (tail : AdjMatrix t) (e : ℕ) (current : List ℕ) : List ℕ :=
  if fit : current.length < t then
    let base := degree tail ⟨current.length, fit⟩
    (tailChoicesList 4 tail current).filter fun row =>
      let weight := maskWeightFast 4 row
      decide (weight ≤ 2 ∧ 4 ≤ base + weight ∧ base + weight ≤ tightDegreeCap e)
  else []

/-- In the tight cases only the remaining cross incidences and inner degrees need tracking. -/
def tightPrefix (t e K : ℕ) (current : List ℕ) : Bool :=
  let early := earlyRows t current.length
  let remaining := (lateRows t current.length).length
  let cross := listSum early (fun j => maskWeightFast 4 (listProfile current j.val))
  decide (cross ≤ K ∧ K ≤ cross + 2*remaining) &&
    (List.finRange 4).all fun i =>
      let degree := listSum early (fun j => ((listProfile current j.val).testBit i.val).toNat)
      decide (degree ≤ tightDegreeCap e ∧ 4 ≤ degree + remaining)

def tightAssignments {t : ℕ} (tail : AdjMatrix t) (e K : ℕ) : List (List ℕ) :=
  generateProfiles (tightChoices tail e) (tightPrefix t e K) t []

private theorem tightPrefix_of_assignment {t e K : ℕ} {tail : AdjMatrix t} {profiles : Fin t → ℕ}
    (sharp : SharpAssignment 4 tail e K profiles) (width : ∀ j, maskWeight 4 (profiles j) ≤ 2)
    (inner : ∀ i : Fin 4, 4 ≤ innerDegree profiles i ∧ innerDegree profiles i ≤ tightDegreeCap e)
    (k : ℕ) (hk : k ≤ t) : tightPrefix t e K ((List.ofFn profiles).take k) = true := by
  let current := (List.ofFn profiles).take k
  let S := seen t current.length
  let U := Sᶜ
  have len : current.length = k := by simp [current, Nat.min_eq_left hk]
  have lateCard : (lateRows t current.length).length = U.card := by
    change (lateRows t current.length).length = ((seen t current.length)ᶜ).card
    rw [← lateRows_toFinset, List.toFinset_card_of_nodup (lateRows_nodup _ _)]
  have agree (f : Fin t → ℕ → ℕ) : listSum (earlyRows t current.length)
        (fun j => f j (listProfile current j.val)) = ∑ j ∈ S, f j (profiles j) := by
    rw [listSum_eq (earlyRows_nodup _ _), earlyRows_toFinset]
    apply sum_congr rfl
    intro j hj
    have past : j.val < k := by
      rw [← len]
      exact (mem_seen j).mp hj
    rw [show listProfile current j.val = profiles j from listProfile_take_of_lt profiles j past]
  change tightPrefix t e K current = true
  unfold tightPrefix
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, maskWeightFast_eq, agree, lateCard]
  constructor
  · have split := sum_add_sum_compl S (fun j => maskWeight 4 (profiles j))
    rw [sharp.cross_eq] at split
    have bound : ∑ j ∈ U, maskWeight 4 (profiles j) ≤ 2*U.card := by
      calc
        _ ≤ ∑ _j ∈ U, 2 := sum_le_sum (fun j _ => width j)
        _ = _ := by simp [Nat.mul_comm]
    change (∑ j ∈ S, maskWeight 4 (profiles j)) + (∑ j ∈ U, maskWeight 4 (profiles j)) = K at split
    omega
  · intro i _
    let count (j : Fin t) := ((profiles j).testBit i.val).toNat
    have sumEarly : listSum (earlyRows t current.length)
        (fun j => ((listProfile current j.val).testBit i.val).toNat) = ∑ j ∈ S, count j :=
      agree (fun _ word => (word.testBit i.val).toNat)
    rw [sumEarly]
    have split := sum_add_sum_compl S count
    change (∑ j ∈ S, count j) + (∑ j ∈ U, count j) = innerDegree profiles i at split
    have bound : ∑ j ∈ U, count j ≤ U.card := by
      calc
        _ ≤ ∑ _j ∈ U, 1 := sum_le_sum (fun j _ => by dsimp [count]; cases (profiles j).testBit i.val <;> decide)
        _ = _ := by simp
    obtain ⟨lo, hi⟩ := inner i
    change (∑ j ∈ S, count j) ≤ tightDegreeCap e ∧ 4 ≤ (∑ j ∈ S, count j) + U.card
    omega

theorem sharpAssignment_mem_tight {t e K : ℕ} {tail : AdjMatrix t} {profiles : Fin t → ℕ}
    (sharp : SharpAssignment 4 tail e K profiles)
    (width : ∀ j, maskWeight 4 (profiles j) ≤ 2)
    (inner : ∀ i : Fin 4, 4 ≤ innerDegree profiles i ∧ innerDegree profiles i ≤ tightDegreeCap e)
    (low : ∀ j, 4 ≤ outerDegree 4 tail profiles j)
    (high : ∀ j, outerDegree 4 tail profiles j ≤ tightDegreeCap e) :
    List.ofFn profiles ∈ tightAssignments tail e K := by
  unfold tightAssignments
  suffices found : [] ++ List.ofFn profiles ∈
      generateProfiles (tightChoices tail e) (tightPrefix t e K)
        (List.ofFn profiles).length [] by
    simpa only [List.length_ofFn, List.nil_append] using found
  apply mem_generateProfiles
  · intro k hk
    simpa only [List.nil_append] using tightPrefix_of_assignment sharp width inner k (by simpa using hk)
  · intro j hj
    have jlt : j < t := by simpa using hj
    let i : Fin t := ⟨j, jlt⟩
    have len : ((List.ofFn profiles).take j).length = j := by simp [List.length_take, jlt.le]
    have fits : ((List.ofFn profiles).take j).length < t := by rwa [len]
    have same : (⟨((List.ofFn profiles).take j).length, fits⟩ : Fin t) = i := Fin.ext len
    simp only [List.nil_append, List.getElem_ofFn, tightChoices, dif_pos fits, List.mem_filter,
      decide_eq_true_eq, maskWeightFast_eq, same]
    exact ⟨by simpa only [tailChoicesList_eq] using
        profile_mem_tailChoices sharp.profileBound sharp.compatible sharp.ordered sharp.outerBound i,
      width i, low i, high i⟩

end Erdos23Enumeration.IndependentCoreLayout
