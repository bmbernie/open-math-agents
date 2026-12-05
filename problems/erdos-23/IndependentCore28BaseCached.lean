import IndependentCore28BaseReplay

/-! Evaluate the pair signs from precomputed single-profile coefficients. -/

namespace N5Reduction.Core28Histograms

structure BaseEntry where
  counts : List ℕ
  size : ℕ
  countsBySize : List ℤ
  moment : ℤ
  cut : ℕ
deriving DecidableEq

def BaseEntry.ofDual (d : BaseDual) (q : List ℕ) : BaseEntry :=
  ⟨q,q.sum,(List.range 5).map (fun z => d.pairCounts q (4+z)),d.pairMoments q,d.cutWeights q⟩

def BaseEntry.literal (word h : ℕ) (countsBySize : List ℤ) (moment : ℤ) (cut : ℕ) : BaseEntry :=
  ⟨unpack 24 word,h,countsBySize,moment,cut⟩

def pack : List ℕ → ℕ
  | [] => 0
  | d::ds => d+16*pack ds

def BaseEntry.direction (a b : BaseEntry) (p : ℕ) : ℤ :=
  a.countsBySize[b.size-4]! + a.moment*p + (a.cut : ℤ)*(2*p-b.size : ℕ)

def BaseEntry.score (a b : BaseEntry) (p rectangles : ℕ) : ℤ :=
  a.direction b p + b.direction a p - (rectangles : ℤ)*p.choose 2

theorem BaseEntry.direction_ofDual (d : BaseDual) (a b : List ℕ) (p : ℕ)
    (h₁ : 4 ≤ b.sum) (h₂ : b.sum ≤ 8) :
    (BaseEntry.ofDual d a).direction (BaseEntry.ofDual d b) p = pairDirectional d a b p := by
  have valid : b.sum-4 < ((List.range 5).map (fun z => d.pairCounts a (4+z))).length := by
    simp
    omega
  simp only [BaseEntry.direction, BaseEntry.ofDual, pairDirectional]
  rw [getElem!_pos ((List.range 5).map (fun z => d.pairCounts a (4+z))) (b.sum-4) valid,
    List.getElem_map, List.getElem_range]
  rw [Nat.add_sub_of_le h₁]

theorem BaseEntry.score_ofDual (d : BaseDual) (a b : List ℕ) (p : ℕ)
    (a₁ : 4 ≤ a.sum) (a₂ : a.sum ≤ 8) (b₁ : 4 ≤ b.sum) (b₂ : b.sum ≤ 8) :
    (BaseEntry.ofDual d a).score (BaseEntry.ofDual d b) p d.rectangles = pairCoefficient d a b p := by
  simp only [BaseEntry.score, pairCoefficient, BaseEntry.direction_ofDual _ _ _ _ a₁ a₂,
    BaseEntry.direction_ofDual _ _ _ _ b₁ b₂]

def BaseEntry.checkPair (core : List ℕ) (a b : BaseEntry) (rectangles : ℕ) (offset : ℤ) : Bool :=
  let low := max 1 (overlapLower core a.counts b.counts)
  let sub := if a.size = b.size then 0 else 1
  let high := min (overlapUpper a.counts b.counts) (min a.size b.size-sub)
  (List.range (high+1-low)).all fun j => decide (0 ≤ a.score b (j+low) rectangles+offset)

def checkEntryRows (core : List ℕ) (qs rs : List BaseEntry) (rectangles : ℕ) (offset : ℤ) : Bool :=
  qs.all fun a => rs.all fun b => a.checkPair core b rectangles offset

def checkEntries (core : List ℕ) (qs : List BaseEntry) (rectangles : ℕ) (offset : ℤ) : Bool :=
  checkEntryRows core qs qs rectangles offset

theorem checkEntryRows_append (core : List ℕ) (a b target : List BaseEntry)
    (rectangles : ℕ) (offset : ℤ) :
    checkEntryRows core (a++b) target rectangles offset =
      (checkEntryRows core a target rectangles offset && checkEntryRows core b target rectangles offset) := by
  simp [checkEntryRows]

theorem checkEntryRows_nil (core : List ℕ) (target : List BaseEntry) (rectangles : ℕ) (offset : ℤ) :
    checkEntryRows core [] target rectangles offset = true := rfl

private theorem checkedEntryOf (d : BaseDual) (core a b : List ℕ) {p : ℕ} {off : ℤ}
    (allow : allowsPair core a b p = true)
    (checked : (BaseEntry.ofDual d a).checkPair core (BaseEntry.ofDual d b) d.rectangles off = true)
    (a₁ : 4 ≤ a.sum) (a₂ : a.sum ≤ 8) (b₁ : 4 ≤ b.sum) (b₂ : b.sum ≤ 8) :
    0 ≤ pairCoefficient d a b p+off := by
  let low := max 1 (overlapLower core a b)
  let sub := if a.sum = b.sum then 0 else 1
  let high := min (overlapUpper a b) (min a.sum b.sum-sub)
  change (List.range (high+1-low)).all (fun j =>
    decide (0 ≤ (BaseEntry.ofDual d a).score (BaseEntry.ofDual d b) (j+low) d.rectangles+off)) = true at checked
  simp only [allowsPair,decide_eq_true_eq] at allow
  obtain ⟨lo,up,mid,strict⟩ := allow
  have hs : p ≤ min a.sum b.sum-sub := by
    by_cases eq : a.sum = b.sum
    · simp only [sub,if_pos eq,Nat.sub_zero]
      exact mid
    · simp only [sub,if_neg eq]
      have := strict.resolve_right eq
      omega
  have hi : p ≤ high := le_min up hs
  have member : p-low ∈ List.range (high+1-low) := List.mem_range.mpr (by
    change low ≤ p at lo
    omega)
  have eval := of_decide_eq_true (List.all_eq_true.mp checked (p-low) member)
  change low ≤ p at lo
  rw [Nat.sub_add_cancel lo, BaseEntry.score_ofDual d a b p a₁ a₂ b₁ b₂] at eval
  exact eval

def checkedCachedWitness (core profiles : List ℕ) (d : BaseDual) (offset : ℤ) (entries : List BaseEntry)
    (eq : (possibleProfiles core profiles).map (BaseEntry.ofDual d) = entries)
    (h : checkProfileSigns core profiles d offset = true)
    (p : checkEntries core entries d.rectangles offset = true)
    (n : dualBound d core profiles+66*offset < 0) : BaseWitness core profiles := by
  refine ⟨d,offset,?_,?_,n⟩
  · intro q hq
    exact of_decide_eq_true (List.all_eq_true.mp h q hq)
  · intro q hq r hr k hk
    rw [← eq] at p
    have qMem : BaseEntry.ofDual d q ∈ (possibleProfiles core profiles).map (BaseEntry.ofDual d) :=
      List.mem_map.mpr ⟨q,hq,rfl⟩
    have rMem : BaseEntry.ofDual d r ∈ (possibleProfiles core profiles).map (BaseEntry.ofDual d) :=
      List.mem_map.mpr ⟨r,hr,rfl⟩
    have proof := List.all_eq_true.mp (List.all_eq_true.mp p _ qMem) _ rMem
    have qBounds := possibleProfile_member_bounds hq
    have rBounds := possibleProfile_member_bounds hr
    exact checkedEntryOf d core q r hk proof qBounds.1 qBounds.2.1 rBounds.1 rBounds.2.1

end N5Reduction.Core28Histograms
