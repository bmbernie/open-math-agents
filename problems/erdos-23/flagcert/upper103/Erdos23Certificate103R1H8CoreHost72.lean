import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged72

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource72_4 : Erdos23Certificate103R1H8.RootTagSource host72 4 models4 :=
    ⟨tags72_4, tagsOK72_4, tagLabelsOK72_4⟩

private def tagSource72_5 : Erdos23Certificate103R1H8.RootTagSource host72 5 models5 :=
    ⟨tags72_5, tagsOK72_5, tagLabelsOK72_5⟩

private def tagSource72_6 : Erdos23Certificate103R1H8.RootTagSource host72 6 models6 :=
    ⟨tags72_6, tagsOK72_6, tagLabelsOK72_6⟩

theorem value72_0 : b0 host72 = -34374883697280000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host72 tagSource72_4 tagSource72_5 tagSource72_6).symm.trans valueTagged72_0

private theorem fastScore72_1 : Erdos23Certificate103R1H8.footprintUpperScore host72 = 2290449973248000000000000 := by decide +kernel
theorem value72_1 : b1 host72 = 2290449973248000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host72).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host72).trans fastScore72_1)

theorem value72_2 : b2 host72 = -592179998688000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host72 tagSource72_4 tagSource72_5 tagSource72_6).symm.trans valueTagged72_2

theorem value72_3 : b3 host72 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host72 tagSource72_4 tagSource72_5 tagSource72_6).symm.trans valueTagged72_3

private theorem fastScore72_4 : Erdos23Certificate103R1H8.markedEmptyScore host72 = -688371781440000000000000 := by decide +kernel
theorem value72_4 : b4 host72 = -688371781440000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host72).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host72).trans fastScore72_4)

theorem value72_5 : b5 host72 = 3262688220722045138611200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host72 tagSource72_4 tagSource72_5 tagSource72_6).symm.trans valueTagged72_5

theorem value72_6 : b6 host72 = 4227559079618771445196800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host72 tagSource72_4 tagSource72_5 tagSource72_6).symm.trans valueTagged72_6

theorem value72_7 : b7 host72 = 7201783698440350528627200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host72 tagSource72_4 tagSource72_5 tagSource72_6).symm.trans valueTagged72_7

theorem value72_8 : b8 host72 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host72 tagSource72_4 tagSource72_5 tagSource72_6).symm.trans valueTagged72_8

theorem value72_9 : b9 host72 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host72 tagSource72_4 tagSource72_5 tagSource72_6).symm.trans valueTagged72_9

theorem value72_10 : b10 host72 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host72 tagSource72_4 tagSource72_5 tagSource72_6).symm.trans valueTagged72_10

theorem value72_11 : b11 host72 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host72 tagSource72_4 tagSource72_5 tagSource72_6).symm.trans valueTagged72_11

theorem value72_12 : b12 host72 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host72 tagSource72_4 tagSource72_5 tagSource72_6).symm.trans valueTagged72_12

theorem value72_13 : b13 host72 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host72 tagSource72_4 tagSource72_5 tagSource72_6).symm.trans valueTagged72_13

theorem value72_14 : b14 host72 = 10296882945336637022083200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host72 tagSource72_4 tagSource72_5 tagSource72_6).symm.trans valueTagged72_14

theorem value72_15 : b15 host72 = 2083558999423779753825600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host72 tagSource72_4 tagSource72_5 tagSource72_6).symm.trans valueTagged72_15

theorem value72_16 : b16 host72 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host72 tagSource72_4 tagSource72_5 tagSource72_6).symm.trans valueTagged72_16

theorem value72_17 : b17 host72 = 189355142013093749637120 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host72 tagSource72_4 tagSource72_5 tagSource72_6).symm.trans valueTagged72_17

theorem value72_18 : b18 host72 = 2410786569273928471627200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host72 tagSource72_4 tagSource72_5 tagSource72_6).symm.trans valueTagged72_18

theorem value72_19 : b19 host72 = 3634210014458484045404160 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host72 tagSource72_4 tagSource72_5 tagSource72_6).symm.trans valueTagged72_19

end Erdos23Certificate103R1H8Core
