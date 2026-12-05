import Erdos23Certificate101To102H8CorePack35Data
import FlagReplayPackedCoefficientProof

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration Erdos23RegularEight

def packInput35 : List Int := [0x36f20000000000000000000066bffffffffffffffffffca3a0000000000000000000019afffffffffffffffffffe5000000000000000000002bcdfffffffffffffffffffca3a00000000000000000007555fffffffffffffffffffb967ffffffffffffffffffeb46400000000000000000034577ffffffffffffffffffad190000000000000000000d15dfffffffffffffffffff1a80000000000000000000014afffffffffffffffffff9410fffffffffffffffffffe13bfffffffffffffffffffbf67fffffffffffffffffff84efffffffffffffffffffefd9fffffffffffffffffffc241fffffffffffffffffffbfdc0000000000000000003d6900000000000000000007a0e, 0x20b340000000000000000003a2afffffffffffffffffff7d32ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc5d4fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9acbffffffffffffffffffcb2a0000000000000000000194d0000000000000000000d357fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4f37ffffffffffffffffffd7aa40000000000000000002c320000000000000000000a1570000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

theorem inputAt35 (i : Fin 2) : packInput35[i.val]?.getD 0 =
    ((vectors35.map fun (_,a) => packRow ((2 : Int) ^ 91) (fun j : Fin 24 => a[j.val]?.getD 0))[i.val]?).getD 0 := by
  fin_cases i <;> decide +kernel

theorem inputOK35 : packInput35 = vectors35.map (fun (_,a) =>
    packRow ((2 : Int) ^ 91) (fun j : Fin 24 => a[j.val]?.getD 0)) := by
  apply List.ext_getElem (by rfl)
  intro i left right
  have h := inputAt35 ⟨i,left⟩
  simpa only [List.getElem?_eq_getElem left, List.getElem?_eq_getElem right, Option.getD_some] using h

theorem biasOK35 : packRow ((2 : Int) ^ 91) (fun _ : Fin 24 => (638021776652175928029696000 : Int)) = 0x41f84bba2499126030aa00083f09774493224c0615400107e12ee892644980c2a80020fc25dd124c8930185500041f84bba2499126030aa00083f09774493224c0615400107e12ee892644980c2a80020fc25dd124c8930185500041f84bba2499126030aa00083f09774493224c0615400107e12ee892644980c2a80020fc25dd124c8930185500041f84bba2499126030aa00083f09774493224c0615400107e12ee892644980c2a80020fc25dd124c8930185500041f84bba2499126030aa00083f09774493224c0615400107e12ee892644980c2a80020fc25dd124c8930185500041f84bba2499126030aa00083f09774493224c0615400107e12ee892644980c2a80020fc25dd124c89301855000 := by
  decide +kernel

theorem sourceBound35 : gramVectorBounds 24 44856 vectors35 = true := by decide +kernel

theorem sourceSized35 (v) (mem : v ∈ vectors35) : v.2.size = 24 := by
  have check : vectors35.all (fun v => decide (v.2.size = 24)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check v mem)

theorem dotBound35 : ((vectors35.map fun row => (row.1 : Int)).sum) * (44856*44856) ≤ 638021776652175928029696000 := by decide +kernel

end Erdos23Certificate101To102H8Core
