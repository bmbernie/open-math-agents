import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged198

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource198_4 : Erdos23Certificate103R1H8.RootTagSource host198 4 models4 :=
    ⟨tags198_4, tagsOK198_4, tagLabelsOK198_4⟩

private def tagSource198_5 : Erdos23Certificate103R1H8.RootTagSource host198 5 models5 :=
    ⟨tags198_5, tagsOK198_5, tagLabelsOK198_5⟩

private def tagSource198_6 : Erdos23Certificate103R1H8.RootTagSource host198 6 models6 :=
    ⟨tags198_6, tagsOK198_6, tagLabelsOK198_6⟩

theorem value198_0 : b0 host198 = -27713417971507200000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host198 tagSource198_4 tagSource198_5 tagSource198_6).symm.trans valueTagged198_0

private theorem fastScore198_1 : Erdos23Certificate103R1H8.footprintUpperScore host198 = 3053933297664000000000000 := by decide +kernel
theorem value198_1 : b1 host198 = 3053933297664000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host198).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host198).trans fastScore198_1)

theorem value198_2 : b2 host198 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host198 tagSource198_4 tagSource198_5 tagSource198_6).symm.trans valueTagged198_2

theorem value198_3 : b3 host198 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host198 tagSource198_4 tagSource198_5 tagSource198_6).symm.trans valueTagged198_3

private theorem fastScore198_4 : Erdos23Certificate103R1H8.markedEmptyScore host198 = -1376743562880000000000000 := by decide +kernel
theorem value198_4 : b4 host198 = -1376743562880000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host198).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host198).trans fastScore198_4)

theorem value198_5 : b5 host198 = -18312085521188839862323200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host198 tagSource198_4 tagSource198_5 tagSource198_6).symm.trans valueTagged198_5

theorem value198_6 : b6 host198 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host198 tagSource198_4 tagSource198_5 tagSource198_6).symm.trans valueTagged198_6

theorem value198_7 : b7 host198 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host198 tagSource198_4 tagSource198_5 tagSource198_6).symm.trans valueTagged198_7

theorem value198_8 : b8 host198 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host198 tagSource198_4 tagSource198_5 tagSource198_6).symm.trans valueTagged198_8

theorem value198_9 : b9 host198 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host198 tagSource198_4 tagSource198_5 tagSource198_6).symm.trans valueTagged198_9

theorem value198_10 : b10 host198 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host198 tagSource198_4 tagSource198_5 tagSource198_6).symm.trans valueTagged198_10

theorem value198_11 : b11 host198 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host198 tagSource198_4 tagSource198_5 tagSource198_6).symm.trans valueTagged198_11

theorem value198_12 : b12 host198 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host198 tagSource198_4 tagSource198_5 tagSource198_6).symm.trans valueTagged198_12

theorem value198_13 : b13 host198 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host198 tagSource198_4 tagSource198_5 tagSource198_6).symm.trans valueTagged198_13

theorem value198_14 : b14 host198 = 16714753116272861181004800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host198 tagSource198_4 tagSource198_5 tagSource198_6).symm.trans valueTagged198_14

theorem value198_15 : b15 host198 = 5766768508381837774848000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host198 tagSource198_4 tagSource198_5 tagSource198_6).symm.trans valueTagged198_15

theorem value198_16 : b16 host198 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host198 tagSource198_4 tagSource198_5 tagSource198_6).symm.trans valueTagged198_16

theorem value198_17 : b17 host198 = -3204692313443058717818880 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host198 tagSource198_4 tagSource198_5 tagSource198_6).symm.trans valueTagged198_17

theorem value198_18 : b18 host198 = 25013225972782341496166400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host198 tagSource198_4 tagSource198_5 tagSource198_6).symm.trans valueTagged198_18

theorem value198_19 : b19 host198 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host198 tagSource198_4 tagSource198_5 tagSource198_6).symm.trans valueTagged198_19

end Erdos23Certificate103R1H8Core
