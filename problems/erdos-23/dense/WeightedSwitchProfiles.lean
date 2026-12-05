import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

/-! Enumerate profiles of positive-gain vertices together with the cheapest remaining degree mass. -/

namespace Erdos23SwitchSat

open Finset
open scoped Classical

structure PositiveCounts where
  ones : ℕ
  twos : ℕ
  threes : ℕ

def PositiveCounts.total (p : PositiveCounts) : ℕ := p.ones+p.twos+p.threes

def PositiveCounts.cross (p : PositiveCounts) : ℕ := p.ones+2*p.twos+3*p.threes

def PositiveCounts.mixed (p : PositiveCounts) (d : ℕ) : ℕ :=
  d*p.ones+2*(d-2)*p.twos+3*(d-4)*p.threes

def PositiveCounts.threshold (p : PositiveCounts) (d t : ℕ) : ℕ :=
  (if t ≤ d-2 then p.ones else 0)+(if t ≤ d-4 then p.twos else 0)+
    (if t ≤ d-6 then p.threes else 0)

def groupPairs (size first : ℕ) : List PositiveCounts :=
  (List.range (size-first+1)).map fun second => ⟨first,second,0⟩

def groupTriples (size first : ℕ) : List PositiveCounts :=
  (List.range (size-first+1)).flatMap fun second =>
    (List.range (size-first-second+1)).map fun third => ⟨first,second,third⟩

theorem groupPairs_mem (p : PositiveCounts) {size : ℕ} (h : p.total ≤ size) (third : p.threes = 0) :
    p ∈ groupPairs size p.ones := by
  obtain ⟨a,b,c⟩ := p
  change c = 0 at third
  subst c
  have positive : a+b ≤ size := by simpa [PositiveCounts.total] using h
  exact List.mem_map.mpr ⟨b,List.mem_range.mpr (by change b < size-a+1; omega),rfl⟩

theorem groupTriples_mem (p : PositiveCounts) {size : ℕ} (h : p.total ≤ size) :
    p ∈ groupTriples size p.ones := by
  obtain ⟨a,b,c⟩ := p
  change a+b+c ≤ size at h
  exact List.mem_flatMap.mpr
    ⟨b,List.mem_range.mpr (by change b < size-a+1; omega),
      List.mem_map.mpr ⟨c,List.mem_range.mpr (by change c < size-a-b+1; omega),rfl⟩⟩

structure CoreCounts where
  six : ℕ
  seven : ℕ
  eight : ℕ
deriving DecidableEq

structure SwitchProfiles where
  six : PositiveCounts
  seven : PositiveCounts
  eight : PositiveCounts

def SwitchProfiles.capacity (p : SwitchProfiles) (t : ℕ) : ℕ :=
  p.six.threshold 6 t+p.seven.threshold 7 t+p.eight.threshold 8 t

def SwitchProfiles.cross (p : SwitchProfiles) : ℕ := p.six.cross+p.seven.cross+p.eight.cross
def SwitchProfiles.mixed (p : SwitchProfiles) : ℕ := p.six.mixed 6+p.seven.mixed 7+p.eight.mixed 8

def SwitchProfiles.left (p : SwitchProfiles) (core : CoreCounts) : CoreCounts :=
  ⟨core.six-p.six.total,core.seven-p.seven.total,core.eight-p.eight.total⟩

def SwitchProfiles.minCross (p : SwitchProfiles) (core : CoreCounts) : ℕ :=
  let left := p.left core
  p.cross+3*left.six+4*left.seven+4*left.eight

def SwitchProfiles.maxCredit (p : SwitchProfiles) (core : CoreCounts) (H : ℕ) : ℕ :=
  let left := p.left core
  let slots := H-8-p.minCross core
  2*min slots left.eight+2*min slots (left.eight+left.six)+4*min slots (left.eight+left.six+left.seven)

def SwitchProfiles.baseMixed (p : SwitchProfiles) (core : CoreCounts) : ℕ :=
  let left := p.left core
  p.mixed+6*left.six+4*left.seven+8*left.eight

def SwitchProfiles.fits (p : SwitchProfiles) (core : CoreCounts) (H : ℕ) : Prop :=
  p.minCross core ≤ H-8 ∧
  H-8 ≤ p.cross+8*((p.left core).six+(p.left core).seven+(p.left core).eight) ∧
  p.baseMixed core ≤ 520-7*H+p.maxCredit core H ∧ p.capacity (66-H) = 0

/-- Profile feasibility at a specified mixed-cut bound and maximum single gain. -/
def SwitchProfiles.fitsWithBudget (p : SwitchProfiles) (core : CoreCounts)
    (H mixedBound excludedGain : ℕ) : Prop :=
  p.minCross core ≤ H-8 ∧
  H-8 ≤ p.cross+8*((p.left core).six+(p.left core).seven+(p.left core).eight) ∧
  p.baseMixed core ≤ mixedBound+p.maxCredit core H ∧ p.capacity excludedGain = 0

instance (p : SwitchProfiles) (core : CoreCounts) (H : ℕ) : Decidable (p.fits core H) :=
  by unfold SwitchProfiles.fits; infer_instance

def coversWeights (p : SwitchProfiles) (w : List ℕ) : Bool :=
  (List.range 7).all fun t =>
    decide ((w.filter (fun k => decide (t ≤ k))).length ≤ p.capacity t)

theorem coversWeights_sound (p : SwitchProfiles) (w : List ℕ) (bounded : ∀ a ∈ w, a ≤ 6)
    (hc : coversWeights p w = true) (t : ℕ) :
    (w.filter (fun k => decide (t ≤ k))).length ≤ p.capacity t := by
  by_cases small : t < 7
  · exact of_decide_eq_true (List.all_eq_true.mp hc t (List.mem_range.mpr small))
  · have empty : w.filter (fun k => decide (t ≤ k)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨inside,lo⟩ := List.mem_filter.mp ha
      have lower : t ≤ a := of_decide_eq_true lo
      have upper := bounded a inside
      omega
    simp [empty]

def checkProfileSlice (H : ℕ) (core : CoreCounts) (a b : ℕ) (seeds : List (List ℕ)) : Bool :=
  (groupPairs core.six a).all fun six =>
    (groupTriples core.seven b).all fun seven =>
      (List.range (core.eight+1)).all fun c =>
        (groupTriples core.eight c).all fun eight =>
          let p : SwitchProfiles := ⟨six,seven,eight⟩
          !decide (p.fits core H) || seeds.any (coversWeights p)

theorem checkProfileSlice_sound {H : ℕ} {core : CoreCounts} {p : SwitchProfiles}
    {seeds : List (List ℕ)}
    (h : checkProfileSlice H core p.six.ones p.seven.ones seeds = true)
    (c6 : p.six.total ≤ core.six) (c7 : p.seven.total ≤ core.seven)
    (c8 : p.eight.total ≤ core.eight) (third : p.six.threes = 0)
    (fit : p.fits core H) :
    ∃ w ∈ seeds, coversWeights p w = true := by
  have high : p.eight.ones ≤ core.eight := by
    unfold PositiveCounts.total at c8
    omega
  have a := List.all_eq_true.mp h _ (groupPairs_mem p.six c6 third)
  have b := List.all_eq_true.mp a _ (groupTriples_mem p.seven c7)
  have c := List.all_eq_true.mp b _ (List.mem_range.mpr (by omega : p.eight.ones < core.eight+1))
  have d := List.all_eq_true.mp c _ (groupTriples_mem p.eight c8)
  simp only [fit,decide_true,Bool.not_true,Bool.false_or] at d
  exact List.any_eq_true.mp d

structure SwitchMode where
  mass : ℕ
  core : CoreCounts
deriving DecidableEq

def candidateModes : List SwitchMode :=
  (List.range 4).flatMap fun k =>
    let n6 := 6+k
    let n7 := 18-2*n6
    let n8 := 7+n6
    (List.range (n6+1)).flatMap fun s6 =>
      (List.range (n7+1)).filterMap fun s7 =>
        let s8 := 8-s6-s7
        let H := 6*s6+7*s7+8*s8
        if s6+s7 ≤ 8 ∧ s8 < n8 ∧ 56 ≤ H ∧ H ≤ 59 ∧
            (8 ≤ n6 → 57 ≤ H) ∧ (n6 = 9 → 58 ≤ H) then
          some ⟨H,⟨n6-s6,n7-s7,n8-s8-1⟩⟩
        else none

theorem candidateModes_mem (n6 s6 s7 s8 H : ℕ)
    (low : 6 ≤ n6) (high : n6 ≤ 9) (sLow : s6 ≤ n6) (sMid : s7 ≤ 18-2*n6)
    (sHigh : s8 < 7+n6) (size : s6+s7+s8 = 8) (mass : H = 6*s6+7*s7+8*s8)
    (lower : 56 ≤ H) (upper : H ≤ 59) (high8 : 8 ≤ n6 → 57 ≤ H) (high9 : n6 = 9 → 58 ≤ H) :
    ⟨H,⟨n6-s6,18-2*n6-s7,7+n6-s8-1⟩⟩ ∈ candidateModes := by
  apply List.mem_flatMap.mpr
  refine ⟨n6-6,List.mem_range.mpr (by omega),?_⟩
  rw [show 6+(n6-6) = n6 by omega]
  apply List.mem_flatMap.mpr
  refine ⟨s6,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨s7,List.mem_range.mpr (by omega),?_⟩
  rw [show 8-s6-s7 = s8 by omega]
  dsimp only
  rw [← mass]
  exact if_pos ⟨by omega,sHigh,lower,upper,high8,high9⟩

def allCandidateModes : List SwitchMode :=
  (List.range 9).flatMap fun k =>
    let n6 := k+1
    let n7 := 18-2*n6
    let n8 := 7+n6
    (List.range (n6+1)).flatMap fun s6 =>
      (List.range (n7+1)).filterMap fun s7 =>
        let s8 := 8-s6-s7
        let H := 6*s6+7*s7+8*s8
        if s6+s7 ≤ 8 ∧ s8 < n8 ∧ 56 ≤ H ∧ H ≤ 59 ∧
            (5 ≤ n6 → 57 ≤ H) ∧ (n6 = 9 → 58 ≤ H) then
          some ⟨H,⟨n6-s6,n7-s7,n8-s8-1⟩⟩
        else none

theorem allCandidateModes_mem (n6 s6 s7 s8 H : ℕ)
    (low : 1 ≤ n6) (high : n6 ≤ 9) (sLow : s6 ≤ n6) (sMid : s7 ≤ 18-2*n6)
    (sHigh : s8 < 7+n6) (size : s6+s7+s8 = 8) (mass : H = 6*s6+7*s7+8*s8)
    (lower : 56 ≤ H) (upper : H ≤ 59) (high5 : 5 ≤ n6 → 57 ≤ H) (high9 : n6 = 9 → 58 ≤ H) :
    ⟨H,⟨n6-s6,18-2*n6-s7,7+n6-s8-1⟩⟩ ∈ allCandidateModes := by
  apply List.mem_flatMap.mpr
  refine ⟨n6-1,List.mem_range.mpr (by omega),?_⟩
  rw [show n6-1+1 = n6 by omega]
  apply List.mem_flatMap.mpr
  refine ⟨s6,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨s7,List.mem_range.mpr (by omega),?_⟩
  rw [show 8-s6-s7 = s8 by omega]
  dsimp only
  rw [← mass]
  exact if_pos ⟨by omega,sHigh,lower,upper,high5,high9⟩

end Erdos23SwitchSat

