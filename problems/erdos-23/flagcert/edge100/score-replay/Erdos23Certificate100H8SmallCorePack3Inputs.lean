import Erdos23Certificate100H8SmallCorePack3Data
import FlagReplayPackedCoefficientProof

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration Erdos23RegularEight

def packInput3 : List Int := [0x29c2ffffffffffffffffffffffcc4cffffffffffffffffffffff9a10ffffffffffffffffffffffcc4d000000000000000000000003710000000000000000000000616dffffffffffffffffffffff9a110000000000000000000000824dffffffffffffffffffffffeb4cffffffffffffffffffffffe9c0000000000000000000000050b9ffffffffffffffffffffffe9c0000000000000000000000050b9ffffffffffffffffffffffc79dfffffffffffffffffffffff155ffffffffffffffffffffff4ba7ffffffffffffffffffffffc751ffffffffffffffffffffffff01ffffffffffffffffffffffc751ffffffffffffffffffffffff01ffffffffffffffffffffffc74e0000000000000000000000468a0000000000000000000000615700000000000000000000009a2c, 0x1f3cffffffffffffffffffffff58d0ffffffffffffffffffffffe0c300000000000000000000000000000000000000000000000000000000000000000000000000a72f0000000000000000000000000000000000000000000000000000000000000000000000000000d10000000000000000000000364effffffffffffffffffffffff2effffffffffffffffffffffc9b100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fad0000000000000000000000a7aeffffffffffffffffffffff8052ffffffffffffffffffffff585100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

theorem inputAt3 (i : Fin 2) : packInput3[i.val]?.getD 0 =
    ((vectors3.map fun (_,a) => packRow ((2 : Int) ^ 104) (fun j : Fin 24 => a[j.val]?.getD 0))[i.val]?).getD 0 := by
  fin_cases i <;> decide +kernel

theorem inputOK3 : packInput3 = vectors3.map (fun (_,a) =>
    packRow ((2 : Int) ^ 104) (fun j : Fin 24 => a[j.val]?.getD 0)) := by
  apply List.ext_getElem (by rfl)
  intro i left right
  have h := inputAt3 ⟨i,left⟩
  simpa only [List.getElem?_eq_getElem left, List.getElem?_eq_getElem right, Option.getD_some] using h

theorem biasOK3 : packRow ((2 : Int) ^ 104) (fun _ : Fin 24 => (8933260527119344492738347724800 : Int)) = 0x70c0ebea3816fc78cd27c6f00070c0ebea3816fc78cd27c6f00070c0ebea3816fc78cd27c6f00070c0ebea3816fc78cd27c6f00070c0ebea3816fc78cd27c6f00070c0ebea3816fc78cd27c6f00070c0ebea3816fc78cd27c6f00070c0ebea3816fc78cd27c6f00070c0ebea3816fc78cd27c6f00070c0ebea3816fc78cd27c6f00070c0ebea3816fc78cd27c6f00070c0ebea3816fc78cd27c6f00070c0ebea3816fc78cd27c6f00070c0ebea3816fc78cd27c6f00070c0ebea3816fc78cd27c6f00070c0ebea3816fc78cd27c6f00070c0ebea3816fc78cd27c6f00070c0ebea3816fc78cd27c6f00070c0ebea3816fc78cd27c6f00070c0ebea3816fc78cd27c6f00070c0ebea3816fc78cd27c6f00070c0ebea3816fc78cd27c6f00070c0ebea3816fc78cd27c6f00070c0ebea3816fc78cd27c6f000 := by
  decide +kernel

theorem sourceBound3 : gramVectorBounds 24 46168 vectors3 = true := by decide +kernel

theorem sourceSized3 (v) (mem : v ∈ vectors3) : v.2.size = 24 := by
  have check : vectors3.all (fun v => decide (v.2.size = 24)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check v mem)

theorem dotBound3 : ((vectors3.map fun row => (row.1 : Int)).sum) * (46168*46168) ≤ 8933260527119344492738347724800 := by decide +kernel

end Erdos23Certificate100H8SmallCore
