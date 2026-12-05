import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged224

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource224_4 : Erdos23Certificate103R1H8.RootTagSource host224 4 models4 :=
    ⟨tags224_4, tagsOK224_4, tagLabelsOK224_4⟩

private def tagSource224_5 : Erdos23Certificate103R1H8.RootTagSource host224 5 models5 :=
    ⟨tags224_5, tagsOK224_5, tagLabelsOK224_5⟩

private def tagSource224_6 : Erdos23Certificate103R1H8.RootTagSource host224 6 models6 :=
    ⟨tags224_6, tagsOK224_6, tagLabelsOK224_6⟩

theorem value224_0 : b0 host224 = -4073022255052800000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host224 tagSource224_4 tagSource224_5 tagSource224_6).symm.trans valueTagged224_0

private theorem fastScore224_1 : Erdos23Certificate103R1H8.footprintUpperScore host224 = -1025311899648000000000000 := by decide +kernel
theorem value224_1 : b1 host224 = -1025311899648000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host224).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host224).trans fastScore224_1)

theorem value224_2 : b2 host224 = 568945264704000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host224 tagSource224_4 tagSource224_5 tagSource224_6).symm.trans valueTagged224_2

theorem value224_3 : b3 host224 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host224 tagSource224_4 tagSource224_5 tagSource224_6).symm.trans valueTagged224_3

private theorem fastScore224_4 : Erdos23Certificate103R1H8.markedEmptyScore host224 = -1424192132160000000000000 := by decide +kernel
theorem value224_4 : b4 host224 = -1424192132160000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host224).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host224).trans fastScore224_4)

theorem value224_5 : b5 host224 = -9626538919980017770214400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host224 tagSource224_4 tagSource224_5 tagSource224_6).symm.trans valueTagged224_5

theorem value224_6 : b6 host224 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host224 tagSource224_4 tagSource224_5 tagSource224_6).symm.trans valueTagged224_6

theorem value224_7 : b7 host224 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host224 tagSource224_4 tagSource224_5 tagSource224_6).symm.trans valueTagged224_7

theorem value224_8 : b8 host224 = 10283995109488743796377600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host224 tagSource224_4 tagSource224_5 tagSource224_6).symm.trans valueTagged224_8

theorem value224_9 : b9 host224 = -2724517884395796966374400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host224 tagSource224_4 tagSource224_5 tagSource224_6).symm.trans valueTagged224_9

theorem value224_10 : b10 host224 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host224 tagSource224_4 tagSource224_5 tagSource224_6).symm.trans valueTagged224_10

theorem value224_11 : b11 host224 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host224 tagSource224_4 tagSource224_5 tagSource224_6).symm.trans valueTagged224_11

theorem value224_12 : b12 host224 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host224 tagSource224_4 tagSource224_5 tagSource224_6).symm.trans valueTagged224_12

theorem value224_13 : b13 host224 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host224 tagSource224_4 tagSource224_5 tagSource224_6).symm.trans valueTagged224_13

theorem value224_14 : b14 host224 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host224 tagSource224_4 tagSource224_5 tagSource224_6).symm.trans valueTagged224_14

theorem value224_15 : b15 host224 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host224 tagSource224_4 tagSource224_5 tagSource224_6).symm.trans valueTagged224_15

theorem value224_16 : b16 host224 = 5112578984214030228633600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host224 tagSource224_4 tagSource224_5 tagSource224_6).symm.trans valueTagged224_16

theorem value224_17 : b17 host224 = -274919153854724914187520 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host224 tagSource224_4 tagSource224_5 tagSource224_6).symm.trans valueTagged224_17

theorem value224_18 : b18 host224 = 378185768054986722151680 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host224 tagSource224_4 tagSource224_5 tagSource224_6).symm.trans valueTagged224_18

theorem value224_19 : b19 host224 = 2746617674951138814950400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host224 tagSource224_4 tagSource224_5 tagSource224_6).symm.trans valueTagged224_19

end Erdos23Certificate103R1H8Core
