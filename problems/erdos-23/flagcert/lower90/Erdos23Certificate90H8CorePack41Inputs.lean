import Erdos23Certificate90H8CorePack41Input000
import Erdos23Certificate90H8CorePack41Input002
import Erdos23Certificate90H8CorePack41Input004
import Erdos23Certificate90H8CorePack41Input006
import Erdos23Certificate90H8CorePack41Input008
import Erdos23Certificate90H8CorePack41Input010
import Erdos23Certificate90H8CorePack41Input012
import Erdos23Certificate90H8CorePack41Input014
import Erdos23Certificate90H8CorePack41Input016
import Erdos23Certificate90H8CorePack41Input018
import Erdos23Certificate90H8CorePack41Input020
import Erdos23Certificate90H8CorePack41Input022
import Erdos23Certificate90H8CorePack41Input024
import Erdos23Certificate90H8CorePack41Input026
import Erdos23Certificate90H8CorePack41Input028
import Erdos23Certificate90H8CorePack41Input030
import Erdos23Certificate90H8CorePack41Input032
import Erdos23Certificate90H8CorePack41Input034
import Erdos23Certificate90H8CorePack41Input036
import Erdos23Certificate90H8CorePack41Input038

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration Erdos23RegularEight

def packInput41 : List Int := packedPart41_0 ++ packedPart41_2 ++ packedPart41_4 ++ packedPart41_6 ++ packedPart41_8 ++ packedPart41_10 ++ packedPart41_12 ++ packedPart41_14 ++ packedPart41_16 ++ packedPart41_18 ++ packedPart41_20 ++ packedPart41_22 ++ packedPart41_24 ++ packedPart41_26 ++ packedPart41_28 ++ packedPart41_30 ++ packedPart41_32 ++ packedPart41_34 ++ packedPart41_36 ++ packedPart41_38

private theorem vectorParts41 : vectors41 = inputVectors41_0 ++ inputVectors41_2 ++ inputVectors41_4 ++ inputVectors41_6 ++ inputVectors41_8 ++ inputVectors41_10 ++ inputVectors41_12 ++ inputVectors41_14 ++ inputVectors41_16 ++ inputVectors41_18 ++ inputVectors41_20 ++ inputVectors41_22 ++ inputVectors41_24 ++ inputVectors41_26 ++ inputVectors41_28 ++ inputVectors41_30 ++ inputVectors41_32 ++ inputVectors41_34 ++ inputVectors41_36 ++ inputVectors41_38 := rfl

theorem inputOK41 : packInput41 = vectors41.map (fun (_,a) =>
    packRow ((2 : Int) ^ 101) (fun j : Fin 70 => a[j.val]?.getD 0)) := by
  rw [vectorParts41]
  unfold packInput41
  simp only [List.map_append, packedPartOK41_0, packedPartOK41_2, packedPartOK41_4, packedPartOK41_6, packedPartOK41_8, packedPartOK41_10, packedPartOK41_12, packedPartOK41_14, packedPartOK41_16, packedPartOK41_18, packedPartOK41_20, packedPartOK41_22, packedPartOK41_24, packedPartOK41_26, packedPartOK41_28, packedPartOK41_30, packedPartOK41_32, packedPartOK41_34, packedPartOK41_36, packedPartOK41_38]

theorem biasOK41 : packRow ((2 : Int) ^ 101) (fun _ : Fin 70 => (1059405810464593004509398061056 : Int)) = 0x1abe3fe4fcf2a4e015aac0a000d5f1ff27e7952700ad56050006af8ff93f3ca938056ab02800357c7fc9f9e549c02b55814001abe3fe4fcf2a4e015aac0a000d5f1ff27e7952700ad56050006af8ff93f3ca938056ab02800357c7fc9f9e549c02b55814001abe3fe4fcf2a4e015aac0a000d5f1ff27e7952700ad56050006af8ff93f3ca938056ab02800357c7fc9f9e549c02b55814001abe3fe4fcf2a4e015aac0a000d5f1ff27e7952700ad56050006af8ff93f3ca938056ab02800357c7fc9f9e549c02b55814001abe3fe4fcf2a4e015aac0a000d5f1ff27e7952700ad56050006af8ff93f3ca938056ab02800357c7fc9f9e549c02b55814001abe3fe4fcf2a4e015aac0a000d5f1ff27e7952700ad56050006af8ff93f3ca938056ab02800357c7fc9f9e549c02b55814001abe3fe4fcf2a4e015aac0a000d5f1ff27e7952700ad56050006af8ff93f3ca938056ab02800357c7fc9f9e549c02b55814001abe3fe4fcf2a4e015aac0a000d5f1ff27e7952700ad56050006af8ff93f3ca938056ab02800357c7fc9f9e549c02b55814001abe3fe4fcf2a4e015aac0a000d5f1ff27e7952700ad56050006af8ff93f3ca938056ab02800357c7fc9f9e549c02b55814001abe3fe4fcf2a4e015aac0a000d5f1ff27e7952700ad56050006af8ff93f3ca938056ab02800357c7fc9f9e549c02b55814001abe3fe4fcf2a4e015aac0a000d5f1ff27e7952700ad56050006af8ff93f3ca938056ab02800357c7fc9f9e549c02b55814001abe3fe4fcf2a4e015aac0a000d5f1ff27e7952700ad56050006af8ff93f3ca938056ab02800357c7fc9f9e549c02b55814001abe3fe4fcf2a4e015aac0a000d5f1ff27e7952700ad56050006af8ff93f3ca938056ab02800357c7fc9f9e549c02b55814001abe3fe4fcf2a4e015aac0a000d5f1ff27e7952700ad56050006af8ff93f3ca938056ab02800357c7fc9f9e549c02b55814001abe3fe4fcf2a4e015aac0a000d5f1ff27e7952700ad56050006af8ff93f3ca938056ab02800357c7fc9f9e549c02b55814001abe3fe4fcf2a4e015aac0a000d5f1ff27e7952700ad56050006af8ff93f3ca938056ab02800357c7fc9f9e549c02b55814001abe3fe4fcf2a4e015aac0a000d5f1ff27e7952700ad56050006af8ff93f3ca938056ab02800357c7fc9f9e549c02b55814001abe3fe4fcf2a4e015aac0a000d5f1ff27e7952700ad5605000 := by
  decide +kernel

theorem sourceBound41 : gramVectorBounds 70 61552 vectors41 = true := by
  rw [vectorParts41]
  simp only [gramVectorBounds_append, packedPartBound41_0, packedPartBound41_2, packedPartBound41_4, packedPartBound41_6, packedPartBound41_8, packedPartBound41_10, packedPartBound41_12, packedPartBound41_14, packedPartBound41_16, packedPartBound41_18, packedPartBound41_20, packedPartBound41_22, packedPartBound41_24, packedPartBound41_26, packedPartBound41_28, packedPartBound41_30, packedPartBound41_32, packedPartBound41_34, packedPartBound41_36, packedPartBound41_38, Bool.and_self]

theorem sourceSized41 (v) (mem : v ∈ vectors41) : v.2.size = 70 := by
  have check : vectors41.all (fun v => decide (v.2.size = 70)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check v mem)

theorem dotBound41 : ((vectors41.map fun row => (row.1 : Int)).sum) * (61552*61552) ≤ 1059405810464593004509398061056 := by decide +kernel

end Erdos23Certificate90H8Core
