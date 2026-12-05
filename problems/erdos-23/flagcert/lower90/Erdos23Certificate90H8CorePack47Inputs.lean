import Erdos23Certificate90H8CorePack47Input000
import Erdos23Certificate90H8CorePack47Input002
import Erdos23Certificate90H8CorePack47Input004
import Erdos23Certificate90H8CorePack47Input006
import Erdos23Certificate90H8CorePack47Input008
import Erdos23Certificate90H8CorePack47Input010
import Erdos23Certificate90H8CorePack47Input012
import Erdos23Certificate90H8CorePack47Input014
import Erdos23Certificate90H8CorePack47Input016
import Erdos23Certificate90H8CorePack47Input018
import Erdos23Certificate90H8CorePack47Input020

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration Erdos23RegularEight

def packInput47 : List Int := packedPart47_0 ++ packedPart47_2 ++ packedPart47_4 ++ packedPart47_6 ++ packedPart47_8 ++ packedPart47_10 ++ packedPart47_12 ++ packedPart47_14 ++ packedPart47_16 ++ packedPart47_18 ++ packedPart47_20

private theorem vectorParts47 : vectors47 = inputVectors47_0 ++ inputVectors47_2 ++ inputVectors47_4 ++ inputVectors47_6 ++ inputVectors47_8 ++ inputVectors47_10 ++ inputVectors47_12 ++ inputVectors47_14 ++ inputVectors47_16 ++ inputVectors47_18 ++ inputVectors47_20 := rfl

theorem inputOK47 : packInput47 = vectors47.map (fun (_,a) =>
    packRow ((2 : Int) ^ 100) (fun j : Fin 67 => a[j.val]?.getD 0)) := by
  rw [vectorParts47]
  unfold packInput47
  simp only [List.map_append, packedPartOK47_0, packedPartOK47_2, packedPartOK47_4, packedPartOK47_6, packedPartOK47_8, packedPartOK47_10, packedPartOK47_12, packedPartOK47_14, packedPartOK47_16, packedPartOK47_18, packedPartOK47_20]

theorem biasOK47 : packRow ((2 : Int) ^ 100) (fun _ : Fin 67 => (329100547142341215367055576064 : Int)) = 0x427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00427619798e50cbe1c1e988c00 := by
  decide +kernel

theorem sourceBound47 : gramVectorBounds 67 57466 vectors47 = true := by
  rw [vectorParts47]
  simp only [gramVectorBounds_append, packedPartBound47_0, packedPartBound47_2, packedPartBound47_4, packedPartBound47_6, packedPartBound47_8, packedPartBound47_10, packedPartBound47_12, packedPartBound47_14, packedPartBound47_16, packedPartBound47_18, packedPartBound47_20, Bool.and_self]

theorem sourceSized47 (v) (mem : v ∈ vectors47) : v.2.size = 67 := by
  have check : vectors47.all (fun v => decide (v.2.size = 67)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check v mem)

theorem dotBound47 : ((vectors47.map fun row => (row.1 : Int)).sum) * (57466*57466) ≤ 329100547142341215367055576064 := by decide +kernel

end Erdos23Certificate90H8Core
