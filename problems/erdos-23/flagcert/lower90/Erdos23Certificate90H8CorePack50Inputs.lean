import Erdos23Certificate90H8CorePack50Input000
import Erdos23Certificate90H8CorePack50Input002
import Erdos23Certificate90H8CorePack50Input004
import Erdos23Certificate90H8CorePack50Input006
import Erdos23Certificate90H8CorePack50Input008
import Erdos23Certificate90H8CorePack50Input010
import Erdos23Certificate90H8CorePack50Input012
import Erdos23Certificate90H8CorePack50Input014
import Erdos23Certificate90H8CorePack50Input016
import Erdos23Certificate90H8CorePack50Input018
import Erdos23Certificate90H8CorePack50Input020
import Erdos23Certificate90H8CorePack50Input022
import Erdos23Certificate90H8CorePack50Input024
import Erdos23Certificate90H8CorePack50Input026
import Erdos23Certificate90H8CorePack50Input028
import Erdos23Certificate90H8CorePack50Input030
import Erdos23Certificate90H8CorePack50Input032
import Erdos23Certificate90H8CorePack50Input034
import Erdos23Certificate90H8CorePack50Input036

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration Erdos23RegularEight

def packInput50 : List Int := packedPart50_0 ++ packedPart50_2 ++ packedPart50_4 ++ packedPart50_6 ++ packedPart50_8 ++ packedPart50_10 ++ packedPart50_12 ++ packedPart50_14 ++ packedPart50_16 ++ packedPart50_18 ++ packedPart50_20 ++ packedPart50_22 ++ packedPart50_24 ++ packedPart50_26 ++ packedPart50_28 ++ packedPart50_30 ++ packedPart50_32 ++ packedPart50_34 ++ packedPart50_36

private theorem vectorParts50 : vectors50 = inputVectors50_0 ++ inputVectors50_2 ++ inputVectors50_4 ++ inputVectors50_6 ++ inputVectors50_8 ++ inputVectors50_10 ++ inputVectors50_12 ++ inputVectors50_14 ++ inputVectors50_16 ++ inputVectors50_18 ++ inputVectors50_20 ++ inputVectors50_22 ++ inputVectors50_24 ++ inputVectors50_26 ++ inputVectors50_28 ++ inputVectors50_30 ++ inputVectors50_32 ++ inputVectors50_34 ++ inputVectors50_36 := rfl

theorem inputOK50 : packInput50 = vectors50.map (fun (_,a) =>
    packRow ((2 : Int) ^ 101) (fun j : Fin 57 => a[j.val]?.getD 0)) := by
  rw [vectorParts50]
  unfold packInput50
  simp only [List.map_append, packedPartOK50_0, packedPartOK50_2, packedPartOK50_4, packedPartOK50_6, packedPartOK50_8, packedPartOK50_10, packedPartOK50_12, packedPartOK50_14, packedPartOK50_16, packedPartOK50_18, packedPartOK50_20, packedPartOK50_22, packedPartOK50_24, packedPartOK50_26, packedPartOK50_28, packedPartOK50_30, packedPartOK50_32, packedPartOK50_34, packedPartOK50_36]

theorem biasOK50 : packRow ((2 : Int) ^ 101) (fun _ : Fin 57 => (1178325010504853740012371074880 : Int)) = 0xedf5f9a9e2b19d561cc0a5f4076fafcd4f158ceab0e6052fa03b7d7e6a78ac67558730297d01dbebf353c5633aac39814be80edf5f9a9e2b19d561cc0a5f4076fafcd4f158ceab0e6052fa03b7d7e6a78ac67558730297d01dbebf353c5633aac39814be80edf5f9a9e2b19d561cc0a5f4076fafcd4f158ceab0e6052fa03b7d7e6a78ac67558730297d01dbebf353c5633aac39814be80edf5f9a9e2b19d561cc0a5f4076fafcd4f158ceab0e6052fa03b7d7e6a78ac67558730297d01dbebf353c5633aac39814be80edf5f9a9e2b19d561cc0a5f4076fafcd4f158ceab0e6052fa03b7d7e6a78ac67558730297d01dbebf353c5633aac39814be80edf5f9a9e2b19d561cc0a5f4076fafcd4f158ceab0e6052fa03b7d7e6a78ac67558730297d01dbebf353c5633aac39814be80edf5f9a9e2b19d561cc0a5f4076fafcd4f158ceab0e6052fa03b7d7e6a78ac67558730297d01dbebf353c5633aac39814be80edf5f9a9e2b19d561cc0a5f4076fafcd4f158ceab0e6052fa03b7d7e6a78ac67558730297d01dbebf353c5633aac39814be80edf5f9a9e2b19d561cc0a5f4076fafcd4f158ceab0e6052fa03b7d7e6a78ac67558730297d01dbebf353c5633aac39814be80edf5f9a9e2b19d561cc0a5f4076fafcd4f158ceab0e6052fa03b7d7e6a78ac67558730297d01dbebf353c5633aac39814be80edf5f9a9e2b19d561cc0a5f4076fafcd4f158ceab0e6052fa03b7d7e6a78ac67558730297d01dbebf353c5633aac39814be80edf5f9a9e2b19d561cc0a5f4076fafcd4f158ceab0e6052fa03b7d7e6a78ac67558730297d01dbebf353c5633aac39814be80edf5f9a9e2b19d561cc0a5f4076fafcd4f158ceab0e6052fa03b7d7e6a78ac67558730297d01dbebf353c5633aac39814be80edf5f9a9e2b19d561cc0a5f4076fafcd4f158ceab0e6052fa03b7d7e6a78ac67558730297d01dbebf353c5633aac39814be80edf5f9a9e2b19d561cc0a5f40 := by
  decide +kernel

theorem sourceBound50 : gramVectorBounds 57 51569 vectors50 = true := by
  rw [vectorParts50]
  simp only [gramVectorBounds_append, packedPartBound50_0, packedPartBound50_2, packedPartBound50_4, packedPartBound50_6, packedPartBound50_8, packedPartBound50_10, packedPartBound50_12, packedPartBound50_14, packedPartBound50_16, packedPartBound50_18, packedPartBound50_20, packedPartBound50_22, packedPartBound50_24, packedPartBound50_26, packedPartBound50_28, packedPartBound50_30, packedPartBound50_32, packedPartBound50_34, packedPartBound50_36, Bool.and_self]

theorem sourceSized50 (v) (mem : v ∈ vectors50) : v.2.size = 57 := by
  have check : vectors50.all (fun v => decide (v.2.size = 57)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check v mem)

theorem dotBound50 : ((vectors50.map fun row => (row.1 : Int)).sum) * (51569*51569) ≤ 1178325010504853740012371074880 := by decide +kernel

end Erdos23Certificate90H8Core
