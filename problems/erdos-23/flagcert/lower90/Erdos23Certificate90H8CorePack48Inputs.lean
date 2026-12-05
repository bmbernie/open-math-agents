import Erdos23Certificate90H8CorePack48Data
import FlagReplayPackedCoefficientProof

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration Erdos23RegularEight

def packInput48 : List Int := [-0xf79efffffffffffffffffffff5ceffffffffffffffffffff0861000000000000000000000a30ffffffffffffffffffffbc0dffffffffffffffffffffc6230000000000000000000043f20000000000000000000039dd000000000000000000002495ffffffffffffffffffffb55affffffffffffffffffffdb6a000000000000000000004aa5, 0xe4f7000000000000000000000572ffffffffffffffffffff1b08fffffffffffffffffffffa8cffffffffffffffffffffcfdfffffffffffffffffffffe6ba00000000000000000000302000000000000000000000194600000000000000000000300bffffffffffffffffffff77b3ffffffffffffffffffffcff400000000000000000000884c, -0x21b0ffffffffffffffffffff2c6cffffffffffffffffffffde4f00000000000000000000d3930000000000000000000055b9fffffffffffffffffffff7f4ffffffffffffffffffffaa4600000000000000000000080b0000000000000000000054c7000000000000000000007dabffffffffffffffffffffab38ffffffffffffffffffff8254, 0xce530000000000000000000049e4ffffffffffffffffffff31acffffffffffffffffffffb61affffffffffffffffffffb329ffffffffffffffffffffecbd000000000000000000004cd6000000000000000000001342ffffffffffffffffffffe640ffffffffffffffffffff6df70000000000000000000019bf000000000000000000009209]

theorem inputAt48 (i : Fin 4) : packInput48[i.val]?.getD 0 =
    ((vectors48.map fun (_,a) => packRow ((2 : Int) ^ 96) (fun j : Fin 12 => a[j.val]?.getD 0))[i.val]?).getD 0 := by
  rw [List.getElem?_map]
  fin_cases i <;> decide +kernel

theorem inputOK48 : packInput48 = vectors48.map (fun (_,a) =>
    packRow ((2 : Int) ^ 96) (fun j : Fin 12 => a[j.val]?.getD 0)) := by
  apply List.ext_getElem (by rfl)
  intro i left right
  have h := inputAt48 ⟨i,left⟩
  simpa only [List.getElem?_eq_getElem left, List.getElem?_eq_getElem right, Option.getD_some] using h

theorem biasOK48 : packRow ((2 : Int) ^ 96) (fun _ : Fin 12 => (20901595773437892002593684800 : Int)) = 0x438965114c7b88eb7468bd40438965114c7b88eb7468bd40438965114c7b88eb7468bd40438965114c7b88eb7468bd40438965114c7b88eb7468bd40438965114c7b88eb7468bd40438965114c7b88eb7468bd40438965114c7b88eb7468bd40438965114c7b88eb7468bd40438965114c7b88eb7468bd40438965114c7b88eb7468bd40438965114c7b88eb7468bd40 := by
  decide +kernel

private theorem sourceBoundAt48 (i : Fin 4) :
    (List.range 12).all (fun j => decide (|(vectors48[i.val]'i.isLt).2[j]?.getD 0| ≤ (63391 : Int))) =
      true := by
  fin_cases i <;> decide +kernel

theorem sourceBound48 : gramVectorBounds 12 63391 vectors48 = true := by
  apply List.all_eq_true.2
  intro v mem
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
  exact sourceBoundAt48 ⟨i, hi⟩

theorem sourceSized48 (v) (mem : v ∈ vectors48) : v.2.size = 12 := by
  have check : vectors48.all (fun v => decide (v.2.size = 12)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check v mem)

theorem dotBound48 : ((vectors48.map fun row => (row.1 : Int)).sum) * (63391*63391) ≤ 20901595773437892002593684800 := by decide +kernel

end Erdos23Certificate90H8Core
