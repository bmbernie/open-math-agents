import Erdos23Certificate90H8CorePack46Input000
import Erdos23Certificate90H8CorePack46Input002
import Erdos23Certificate90H8CorePack46Input004
import Erdos23Certificate90H8CorePack46Input006
import Erdos23Certificate90H8CorePack46Input008
import Erdos23Certificate90H8CorePack46Input010
import Erdos23Certificate90H8CorePack46Input012
import Erdos23Certificate90H8CorePack46Input014
import Erdos23Certificate90H8CorePack46Input016
import Erdos23Certificate90H8CorePack46Input018
import Erdos23Certificate90H8CorePack46Input020
import Erdos23Certificate90H8CorePack46Input022
import Erdos23Certificate90H8CorePack46Input024
import Erdos23Certificate90H8CorePack46Input026
import Erdos23Certificate90H8CorePack46Input028
import Erdos23Certificate90H8CorePack46Input030
import Erdos23Certificate90H8CorePack46Input032
import Erdos23Certificate90H8CorePack46Input034
import Erdos23Certificate90H8CorePack46Input036
import Erdos23Certificate90H8CorePack46Input038
import Erdos23Certificate90H8CorePack46Input040
import Erdos23Certificate90H8CorePack46Input042
import Erdos23Certificate90H8CorePack46Input044
import Erdos23Certificate90H8CorePack46Input046
import Erdos23Certificate90H8CorePack46Input048

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration Erdos23RegularEight

def packInput46 : List Int := packedPart46_0 ++ packedPart46_2 ++ packedPart46_4 ++ packedPart46_6 ++ packedPart46_8 ++ packedPart46_10 ++ packedPart46_12 ++ packedPart46_14 ++ packedPart46_16 ++ packedPart46_18 ++ packedPart46_20 ++ packedPart46_22 ++ packedPart46_24 ++ packedPart46_26 ++ packedPart46_28 ++ packedPart46_30 ++ packedPart46_32 ++ packedPart46_34 ++ packedPart46_36 ++ packedPart46_38 ++ packedPart46_40 ++ packedPart46_42 ++ packedPart46_44 ++ packedPart46_46 ++ packedPart46_48

private theorem vectorParts46 : vectors46 = inputVectors46_0 ++ inputVectors46_2 ++ inputVectors46_4 ++ inputVectors46_6 ++ inputVectors46_8 ++ inputVectors46_10 ++ inputVectors46_12 ++ inputVectors46_14 ++ inputVectors46_16 ++ inputVectors46_18 ++ inputVectors46_20 ++ inputVectors46_22 ++ inputVectors46_24 ++ inputVectors46_26 ++ inputVectors46_28 ++ inputVectors46_30 ++ inputVectors46_32 ++ inputVectors46_34 ++ inputVectors46_36 ++ inputVectors46_38 ++ inputVectors46_40 ++ inputVectors46_42 ++ inputVectors46_44 ++ inputVectors46_46 ++ inputVectors46_48 := rfl

theorem inputOK46 : packInput46 = vectors46.map (fun (_,a) =>
    packRow ((2 : Int) ^ 102) (fun j : Fin 81 => a[j.val]?.getD 0)) := by
  rw [vectorParts46]
  unfold packInput46
  simp only [List.map_append, packedPartOK46_0, packedPartOK46_2, packedPartOK46_4, packedPartOK46_6, packedPartOK46_8, packedPartOK46_10, packedPartOK46_12, packedPartOK46_14, packedPartOK46_16, packedPartOK46_18, packedPartOK46_20, packedPartOK46_22, packedPartOK46_24, packedPartOK46_26, packedPartOK46_28, packedPartOK46_30, packedPartOK46_32, packedPartOK46_34, packedPartOK46_36, packedPartOK46_38, packedPartOK46_40, packedPartOK46_42, packedPartOK46_44, packedPartOK46_46, packedPartOK46_48]

theorem biasOK46 : packRow ((2 : Int) ^ 102) (fun _ : Fin 81 => (1437107206567727315510061211776 : Int)) = 0x12238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080488e2ce0b30f97afbf3c4282012238b382cc3e5ebefcf10a080 := by
  decide +kernel

theorem sourceBound46 : gramVectorBounds 81 51293 vectors46 = true := by
  rw [vectorParts46]
  simp only [gramVectorBounds_append, packedPartBound46_0, packedPartBound46_2, packedPartBound46_4, packedPartBound46_6, packedPartBound46_8, packedPartBound46_10, packedPartBound46_12, packedPartBound46_14, packedPartBound46_16, packedPartBound46_18, packedPartBound46_20, packedPartBound46_22, packedPartBound46_24, packedPartBound46_26, packedPartBound46_28, packedPartBound46_30, packedPartBound46_32, packedPartBound46_34, packedPartBound46_36, packedPartBound46_38, packedPartBound46_40, packedPartBound46_42, packedPartBound46_44, packedPartBound46_46, packedPartBound46_48, Bool.and_self]

theorem sourceSized46 (v) (mem : v ∈ vectors46) : v.2.size = 81 := by
  have check : vectors46.all (fun v => decide (v.2.size = 81)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check v mem)

theorem dotBound46 : ((vectors46.map fun row => (row.1 : Int)).sum) * (51293*51293) ≤ 1437107206567727315510061211776 := by decide +kernel

end Erdos23Certificate90H8Core
