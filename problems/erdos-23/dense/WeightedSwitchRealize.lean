import WeightedSwitchProfiles
import IndependentCore28Enumerate

/-! Realize the finite profile bounds from a complementary core of degree six through eight. -/

namespace Erdos23SwitchSat

open Finset SimpleGraph N5Reduction N5Reduction.Core28Histograms
open scoped Classical

private def tags : List TypeCode :=
  [(6,1),(6,2),(6,3),(6,4),(7,1),(7,2),(7,3),(7,4),(7,5),
    (8,1),(8,2),(8,3),(8,4),(8,5)]

private def projected (d x : ℕ) : TypeCode :=
  (d,min x (if d = 6 then 4 else 5))

private def getPositive (counts : List ℕ) : SwitchProfiles :=
  ⟨⟨counts[0]!,counts[1]!,0⟩,⟨counts[4]!,counts[5]!,counts[6]!⟩,
    ⟨counts[9]!,counts[10]!,counts[11]!⟩⟩

noncomputable def actualCoreCounts (G : SimpleGraph V) (R : Finset V) : CoreCounts :=
  ⟨(R.filter fun a => G.degree a = 6).card,
    (R.filter fun a => G.degree a = 7).card,
    (R.filter fun a => G.degree a = 8).card⟩

noncomputable def actualSwitchProfiles (G : SimpleGraph V) (S R : Finset V) : SwitchProfiles :=
  getPositive (histogram tags R fun a => projected (G.degree a) (degreeOn G S a))

private theorem tags_complete (d x : ℕ) (dlo : 6 ≤ d) (dhi : d ≤ 8) (xlo : 1 ≤ x) :
    projected d x ∈ tags := by
  have finite : ∀ (i : Fin 9) (j : Fin 9), 6 ≤ i.val ∧ 1 ≤ j.val → projected i.val j.val ∈ tags := by
    decide +kernel
  have small : min x 8 < 9 := by omega
  have positive : 1 ≤ min x 8 := le_min xlo (by decide)
  have equal : projected d (min x 8) = projected d x := by
    unfold projected
    by_cases h : d = 6 <;> simp [h,min_assoc]
  rw [← equal]
  exact finite ⟨d,by omega⟩ ⟨min x 8,small⟩ ⟨dlo,positive⟩

private theorem saving_bound (B₆ B₇ B₈ t₆ t₇ t₈ room : ℕ)
    (lo₆ : t₆ ≤ B₆) (lo₇ : t₇ ≤ B₇) (lo₈ : t₈ ≤ B₈) (total : t₆+t₇+t₈ ≤ room) :
    6*t₆+4*t₇+8*t₈ ≤ 2*min room B₈+2*min room (B₈+B₆)+4*min room (B₈+B₆+B₇) := by
  have a : t₈ ≤ min room B₈ := le_min (by omega) lo₈
  have b : t₈+t₆ ≤ min room (B₈+B₆) := le_min (by omega) (by omega)
  have c : t₈+t₆+t₇ ≤ min room (B₈+B₆+B₇) := le_min (by omega) (by omega)
  omega

set_option maxHeartbeats 1200000 in
theorem actual_profiles_fit (G : SimpleGraph V) (S R : Finset V) (H : ℕ)
    (minimum : ∀ a ∈ R, 6 ≤ G.degree a) (maximum : ∀ a ∈ R, G.degree a ≤ 8)
    (xlo : ∀ a ∈ R, 1 ≤ degreeOn G S a)
    (cross : (∑ a ∈ R, degreeOn G S a) = H-8)
    (mixed : (∑ a ∈ R, degreeOn G S a*coreMixedGain G S a) ≤ 520-7*H)
    (singleton : ∀ a ∈ R, G.degree a < 66-H+2*degreeOn G S a)
    (massBound : H ≤ 59) :
    let p := actualSwitchProfiles G S R
    let core := actualCoreCounts G R
    let available := R.filter (fun a => 2*degreeOn G S a < G.degree a)
    p.six.total ≤ core.six ∧ p.seven.total ≤ core.seven ∧ p.eight.total ≤ core.eight ∧
      p.six.threes = 0 ∧ p.fits core H ∧
      ∀ t, p.capacity t = (available.filter (fun a => t ≤ G.degree a-2*degreeOn G S a)).card := by
  let x := degreeOn G S
  let code (a : V) := projected (G.degree a) (x a)
  let counts := histogram tags R code
  let p := getPositive counts
  let core := actualCoreCounts G R
  let available := R.filter (fun a => 2*x a < G.degree a)
  have valid (a : V) (ha : a ∈ R) : code a ∈ tags := tags_complete _ _ (minimum a ha) (maximum a ha) (xlo a ha)
  have nodup : tags.Nodup := by decide +kernel
  have group (d : ℕ) :
      Core28Histograms.weight (fun t => if t.1 = d then 1 else 0) tags counts =
        (R.filter (fun a => G.degree a = d)).card := by
    rw [weight_histogram _ _ _ nodup valid,card_filter]
    rfl
  have s6 : p.six.total+counts[2]!+counts[3]! = core.six := by
    have eq := group 6
    simpa [tags,counts,p,core,actualCoreCounts,histogram,Core28Histograms.weight,getPositive,PositiveCounts.total,add_assoc] using eq
  have s7 : p.seven.total+counts[7]!+counts[8]! = core.seven := by
    have eq := group 7
    simpa [tags,counts,p,core,actualCoreCounts,histogram,Core28Histograms.weight,getPositive,PositiveCounts.total,add_assoc] using eq
  have s8 : p.eight.total+counts[12]!+counts[13]! = core.eight := by
    have eq := group 8
    simpa [tags,counts,p,core,actualCoreCounts,histogram,Core28Histograms.weight,getPositive,PositiveCounts.total,add_assoc] using eq
  have left6 : (p.left core).six = counts[2]!+counts[3]! := by
    change core.six-p.six.total = _
    omega
  have left7 : (p.left core).seven = counts[7]!+counts[8]! := by
    change core.seven-p.seven.total = _
    omega
  have left8 : (p.left core).eight = counts[12]!+counts[13]! := by
    change core.eight-p.eight.total = _
    omega
  have xlower : p.minCross core+counts[3]!+counts[8]!+counts[13]! ≤ H-8 := by
    have reduced := weight_histogram tags R code nodup valid Prod.snd
    have point (a : V) (_ : a ∈ R) : (code a).2 ≤ x a := min_le_left .. 
    have lower := sum_le_sum point
    change (∑ a ∈ R, x a) = H-8 at cross
    rw [← reduced,cross] at lower
    simp only [SwitchProfiles.minCross,SwitchProfiles.cross,left6,left7,left8,PositiveCounts.cross]
    simp [p,getPositive,counts,tags,histogram,Core28Histograms.weight] at lower ⊢
    omega
  have fexact : (∑ a ∈ R, x a*coreMixedGain G S a) =
      p.mixed+6*counts[2]!+4*counts[7]!+8*counts[12]! := by
    have reduced := weight_histogram tags R code nodup valid (fun t => t.2*(t.1+2-2*t.2))
    have point (a : V) (ha : a ∈ R) :
        x a*coreMixedGain G S a = (code a).2*((code a).1+2-2*(code a).2) := by
      have split := degreeOn_parts G S a
      have eq : coreMixedGain G S a = G.degree a+2-2*x a := by
        change degreeOn G Sᶜ a+2-x a = G.degree a+2-2*x a
        change x a+degreeOn G Sᶜ a = G.degree a at split
        omega
      rw [eq]
      let bound := if G.degree a = 6 then 4 else 5
      change x a*(G.degree a+2-2*x a) = min (x a) bound*(G.degree a+2-2*min (x a) bound)
      by_cases h : x a ≤ bound
      · rw [min_eq_left h]
      · have hi := maximum a ha
        have cap : G.degree a+2 ≤ 2*bound := by
          simp only [bound]
          split <;> omega
        rw [min_eq_right (by omega),Nat.sub_eq_zero_of_le cap,Nat.sub_eq_zero_of_le (by omega : G.degree a+2 ≤ 2*x a)]
        simp
    rw [sum_congr rfl point,← reduced]
    simp [SwitchProfiles.mixed,PositiveCounts.mixed,tags,counts,p,histogram,Core28Histograms.weight,getPositive] <;> omega
  have xub : H-8 ≤ p.cross+8*((p.left core).six+(p.left core).seven+(p.left core).eight) := by
    let val (t : TypeCode) := if 2*t.2 < t.1 then t.2 else 8
    have e := weight_histogram tags R code nodup valid val
    have point (a : V) (_ : a ∈ R) : x a ≤ val (code a) := by
      have da := maximum a (by assumption)
      have split := degreeOn_parts G S a
      change x a + degreeOn G Sᶜ a = G.degree a at split
      let bound := if G.degree a = 6 then 4 else 5
      change x a ≤ if 2*min (x a) bound < G.degree a then min (x a) bound else 8
      by_cases h : x a ≤ bound
      · rw [min_eq_left h]
        split <;> omega
      · rw [min_eq_right (by omega)]
        have limit : G.degree a ≤ 2*bound := by simp only [bound]; split <;> omega
        rw [if_neg (by omega)]
        omega
    have bound := sum_le_sum point
    change (∑ a ∈ R, x a) = H-8 at cross
    rw [cross,← e] at bound
    simp only [left6,left7,left8,SwitchProfiles.cross,PositiveCounts.cross]
    simp [val,tags,counts,p,histogram,Core28Histograms.weight,getPositive] at bound ⊢
    omega
  have thresholds (t : ℕ) :
      p.capacity t = (available.filter (fun a => t ≤ G.degree a-2*x a)).card := by
    let val (d : TypeCode) := if 2*d.2 < d.1 ∧ t ≤ d.1-2*d.2 then 1 else 0
    have e := weight_histogram tags R code nodup valid val
    have point (a : V) (ha : a ∈ R) :
        val (code a) = if 2*x a < G.degree a ∧ t ≤ G.degree a-2*x a then 1 else 0 := by
      let bound := if G.degree a = 6 then 4 else 5
      change (if 2*min (x a) bound < G.degree a ∧ t ≤ G.degree a-2*min (x a) bound then 1 else 0) = _
      by_cases h : x a ≤ bound
      · rw [min_eq_left h]
      · rw [min_eq_right (by omega)]
        have cap : G.degree a ≤ 2*bound := by
          have := maximum a ha
          simp only [bound]
          split <;> omega
        rw [if_neg (by omega),if_neg (by omega)]
    have fold : available.filter (fun a => t ≤ G.degree a-2*x a) =
        R.filter (fun a => 2*x a < G.degree a ∧ t ≤ G.degree a-2*x a) := by
      ext a
      simp [available,mem_filter,and_assoc]
    rw [fold,card_filter,← sum_congr rfl point,← e]
    simp [SwitchProfiles.capacity,PositiveCounts.threshold,val,tags,counts,p,histogram,Core28Histograms.weight,getPositive]
    omega
  have noBig : p.capacity (66-H) = 0 := by
    rw [thresholds]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨ha',large⟩ := mem_filter.mp ha
    obtain ⟨haR,pos⟩ := mem_filter.mp ha'
    have low : G.degree a < 66-H+2*x a := singleton a haR
    omega
  have r₆ : counts[3]! ≤ (p.left core).six := by rw [left6]; omega
  have r₇ : counts[8]! ≤ (p.left core).seven := by rw [left7]; omega
  have r₈ : counts[13]! ≤ (p.left core).eight := by rw [left8]; omega
  have room : counts[3]!+counts[8]!+counts[13]! ≤ H-8-p.minCross core := by omega
  have saved := saving_bound _ _ _ _ _ _ _ r₆ r₇ r₈ room
  change 6*counts[3]!+4*counts[8]!+8*counts[13]! ≤ p.maxCredit core H at saved
  have cap : p.baseMixed core ≤ 520-7*H+p.maxCredit core H := by
    change (∑ a ∈ R, x a*coreMixedGain G S a) ≤ _ at mixed
    rw [fexact] at mixed
    simp only [SwitchProfiles.baseMixed,left6,left7,left8]
    omega
  have size6 : p.six.total ≤ core.six := by omega
  have size7 : p.seven.total ≤ core.seven := by omega
  have size8 : p.eight.total ≤ core.eight := by omega
  have lower : p.minCross core ≤ H-8 := by omega
  exact ⟨size6,size7,size8,rfl,⟨lower,xub,cap,noBig⟩,thresholds⟩

set_option maxHeartbeats 1200000 in
theorem actual_profiles_fit_with_budget (G : SimpleGraph V) (S R : Finset V) (H mixedBound excludedGain : ℕ)
    (minimum : ∀ a ∈ R, 6 ≤ G.degree a) (maximum : ∀ a ∈ R, G.degree a ≤ 8)
    (xlo : ∀ a ∈ R, 1 ≤ degreeOn G S a)
    (cross : (∑ a ∈ R, degreeOn G S a) = H-8)
    (mixed : (∑ a ∈ R, degreeOn G S a*coreMixedGain G S a) ≤ mixedBound)
    (singleton : ∀ a ∈ R, G.degree a < excludedGain+2*degreeOn G S a)
    :
    let p := actualSwitchProfiles G S R
    let core := actualCoreCounts G R
    let available := R.filter (fun a => 2*degreeOn G S a < G.degree a)
    p.six.total ≤ core.six ∧ p.seven.total ≤ core.seven ∧ p.eight.total ≤ core.eight ∧
      p.six.threes = 0 ∧ p.fitsWithBudget core H mixedBound excludedGain ∧
      ∀ t, p.capacity t = (available.filter (fun a => t ≤ G.degree a-2*degreeOn G S a)).card := by
  let x := degreeOn G S
  let code (a : V) := projected (G.degree a) (x a)
  let counts := histogram tags R code
  let p := getPositive counts
  let core := actualCoreCounts G R
  let available := R.filter (fun a => 2*x a < G.degree a)
  have valid (a : V) (ha : a ∈ R) : code a ∈ tags := tags_complete _ _ (minimum a ha) (maximum a ha) (xlo a ha)
  have nodup : tags.Nodup := by decide +kernel
  have group (d : ℕ) :
      Core28Histograms.weight (fun t => if t.1 = d then 1 else 0) tags counts =
        (R.filter (fun a => G.degree a = d)).card := by
    rw [weight_histogram _ _ _ nodup valid,card_filter]
    rfl
  have s6 : p.six.total+counts[2]!+counts[3]! = core.six := by
    have eq := group 6
    simpa [tags,counts,p,core,actualCoreCounts,histogram,Core28Histograms.weight,getPositive,PositiveCounts.total,add_assoc] using eq
  have s7 : p.seven.total+counts[7]!+counts[8]! = core.seven := by
    have eq := group 7
    simpa [tags,counts,p,core,actualCoreCounts,histogram,Core28Histograms.weight,getPositive,PositiveCounts.total,add_assoc] using eq
  have s8 : p.eight.total+counts[12]!+counts[13]! = core.eight := by
    have eq := group 8
    simpa [tags,counts,p,core,actualCoreCounts,histogram,Core28Histograms.weight,getPositive,PositiveCounts.total,add_assoc] using eq
  have left6 : (p.left core).six = counts[2]!+counts[3]! := by
    change core.six-p.six.total = _
    omega
  have left7 : (p.left core).seven = counts[7]!+counts[8]! := by
    change core.seven-p.seven.total = _
    omega
  have left8 : (p.left core).eight = counts[12]!+counts[13]! := by
    change core.eight-p.eight.total = _
    omega
  have xlower : p.minCross core+counts[3]!+counts[8]!+counts[13]! ≤ H-8 := by
    have reduced := weight_histogram tags R code nodup valid Prod.snd
    have point (a : V) (_ : a ∈ R) : (code a).2 ≤ x a := min_le_left .. 
    have lower := sum_le_sum point
    change (∑ a ∈ R, x a) = H-8 at cross
    rw [← reduced,cross] at lower
    simp only [SwitchProfiles.minCross,SwitchProfiles.cross,left6,left7,left8,PositiveCounts.cross]
    simp [p,getPositive,counts,tags,histogram,Core28Histograms.weight] at lower ⊢
    omega
  have fexact : (∑ a ∈ R, x a*coreMixedGain G S a) =
      p.mixed+6*counts[2]!+4*counts[7]!+8*counts[12]! := by
    have reduced := weight_histogram tags R code nodup valid (fun t => t.2*(t.1+2-2*t.2))
    have point (a : V) (ha : a ∈ R) :
        x a*coreMixedGain G S a = (code a).2*((code a).1+2-2*(code a).2) := by
      have split := degreeOn_parts G S a
      have eq : coreMixedGain G S a = G.degree a+2-2*x a := by
        change degreeOn G Sᶜ a+2-x a = G.degree a+2-2*x a
        change x a+degreeOn G Sᶜ a = G.degree a at split
        omega
      rw [eq]
      let bound := if G.degree a = 6 then 4 else 5
      change x a*(G.degree a+2-2*x a) = min (x a) bound*(G.degree a+2-2*min (x a) bound)
      by_cases h : x a ≤ bound
      · rw [min_eq_left h]
      · have hi := maximum a ha
        have cap : G.degree a+2 ≤ 2*bound := by
          simp only [bound]
          split <;> omega
        rw [min_eq_right (by omega),Nat.sub_eq_zero_of_le cap,Nat.sub_eq_zero_of_le (by omega : G.degree a+2 ≤ 2*x a)]
        simp
    rw [sum_congr rfl point,← reduced]
    simp [SwitchProfiles.mixed,PositiveCounts.mixed,tags,counts,p,histogram,Core28Histograms.weight,getPositive] <;> omega
  have xub : H-8 ≤ p.cross+8*((p.left core).six+(p.left core).seven+(p.left core).eight) := by
    let val (t : TypeCode) := if 2*t.2 < t.1 then t.2 else 8
    have e := weight_histogram tags R code nodup valid val
    have point (a : V) (_ : a ∈ R) : x a ≤ val (code a) := by
      have da := maximum a (by assumption)
      have split := degreeOn_parts G S a
      change x a + degreeOn G Sᶜ a = G.degree a at split
      let bound := if G.degree a = 6 then 4 else 5
      change x a ≤ if 2*min (x a) bound < G.degree a then min (x a) bound else 8
      by_cases h : x a ≤ bound
      · rw [min_eq_left h]
        split <;> omega
      · rw [min_eq_right (by omega)]
        have limit : G.degree a ≤ 2*bound := by simp only [bound]; split <;> omega
        rw [if_neg (by omega)]
        omega
    have bound := sum_le_sum point
    change (∑ a ∈ R, x a) = H-8 at cross
    rw [cross,← e] at bound
    simp only [left6,left7,left8,SwitchProfiles.cross,PositiveCounts.cross]
    simp [val,tags,counts,p,histogram,Core28Histograms.weight,getPositive] at bound ⊢
    omega
  have thresholds (t : ℕ) :
      p.capacity t = (available.filter (fun a => t ≤ G.degree a-2*x a)).card := by
    let val (d : TypeCode) := if 2*d.2 < d.1 ∧ t ≤ d.1-2*d.2 then 1 else 0
    have e := weight_histogram tags R code nodup valid val
    have point (a : V) (ha : a ∈ R) :
        val (code a) = if 2*x a < G.degree a ∧ t ≤ G.degree a-2*x a then 1 else 0 := by
      let bound := if G.degree a = 6 then 4 else 5
      change (if 2*min (x a) bound < G.degree a ∧ t ≤ G.degree a-2*min (x a) bound then 1 else 0) = _
      by_cases h : x a ≤ bound
      · rw [min_eq_left h]
      · rw [min_eq_right (by omega)]
        have cap : G.degree a ≤ 2*bound := by
          have := maximum a ha
          simp only [bound]
          split <;> omega
        rw [if_neg (by omega),if_neg (by omega)]
    have fold : available.filter (fun a => t ≤ G.degree a-2*x a) =
        R.filter (fun a => 2*x a < G.degree a ∧ t ≤ G.degree a-2*x a) := by
      ext a
      simp [available,mem_filter,and_assoc]
    rw [fold,card_filter,← sum_congr rfl point,← e]
    simp [SwitchProfiles.capacity,PositiveCounts.threshold,val,tags,counts,p,histogram,Core28Histograms.weight,getPositive]
    omega
  have noBig : p.capacity (excludedGain) = 0 := by
    rw [thresholds]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨ha',large⟩ := mem_filter.mp ha
    obtain ⟨haR,pos⟩ := mem_filter.mp ha'
    have low : G.degree a < excludedGain+2*x a := singleton a haR
    omega
  have r₆ : counts[3]! ≤ (p.left core).six := by rw [left6]; omega
  have r₇ : counts[8]! ≤ (p.left core).seven := by rw [left7]; omega
  have r₈ : counts[13]! ≤ (p.left core).eight := by rw [left8]; omega
  have room : counts[3]!+counts[8]!+counts[13]! ≤ H-8-p.minCross core := by omega
  have saved := saving_bound _ _ _ _ _ _ _ r₆ r₇ r₈ room
  change 6*counts[3]!+4*counts[8]!+8*counts[13]! ≤ p.maxCredit core H at saved
  have cap : p.baseMixed core ≤ mixedBound+p.maxCredit core H := by
    change (∑ a ∈ R, x a*coreMixedGain G S a) ≤ _ at mixed
    rw [fexact] at mixed
    simp only [SwitchProfiles.baseMixed,left6,left7,left8]
    omega
  have size6 : p.six.total ≤ core.six := by omega
  have size7 : p.seven.total ≤ core.seven := by omega
  have size8 : p.eight.total ≤ core.eight := by omega
  have lower : p.minCross core ≤ H-8 := by omega
  exact ⟨size6,size7,size8,rfl,⟨lower,xub,cap,noBig⟩,thresholds⟩


end Erdos23SwitchSat

