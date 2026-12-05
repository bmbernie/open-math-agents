import WeightedSwitchMinFiveLinear

namespace Erdos23SwitchSat.MinFive
def candidateModes (a : ℕ) : List Mode :=
  (List.range 10).flatMap fun b =>
    if 3*a+2*b ≤ 18 then
      let c := 18-3*a-2*b
      let d := 7+2*a+b
      (List.range (a+1)).flatMap fun s5 =>
        (List.range (b+1)).flatMap fun s6 =>
          (List.range (c+1)).filterMap fun s7 =>
            let s8 := 8-s5-s6-s7
            let H := 5*s5+6*s6+7*s7+8*s8
            if s5+s6+s7 ≤ 8 ∧ s8 < d ∧
                (64-H)*d ≤ 65+10*a+6*b ∧ (64-H)*d ≤ 126-6*a-2*b then
              some ⟨H,⟨a-s5,b-s6,c-s7,d-s8-1⟩⟩
            else none
    else []

theorem candidate_mode_mem (a b s5 s6 s7 s8 H : ℕ)
    (total : 3*a+2*b ≤ 18) (slo : s5 ≤ a) (smid : s6 ≤ b)
    (shi : s7 ≤ 18-3*a-2*b) (sup : s8 < 7+2*a+b)
    (size : s5+s6+s7+s8 = 8) (mass : H = 5*s5+6*s6+7*s7+8*s8)
    (fromcut : (64-H)*(7+2*a+b) ≤ 65+10*a+6*b)
    (fromsum : (64-H)*(7+2*a+b) ≤ 126-6*a-2*b) :
    ⟨H,⟨a-s5,b-s6,18-3*a-2*b-s7,7+2*a+b-s8-1⟩⟩ ∈ candidateModes a := by
  apply List.mem_flatMap.mpr
  refine ⟨b,List.mem_range.mpr (by omega),?_⟩
  rw [if_pos total]
  apply List.mem_flatMap.mpr
  refine ⟨s5,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨s6,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨s7,List.mem_range.mpr (by omega),?_⟩
  rw [show 8-s5-s6-s7 = s8 by omega]
  dsimp only
  rw [← mass]
  exact if_pos ⟨by omega,sup,fromcut,fromsum⟩

end Erdos23SwitchSat.MinFive
