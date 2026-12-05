import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged315

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource315_4 : Erdos23Certificate103R1H8.RootTagSource host315 4 models4 :=
    ⟨tags315_4, tagsOK315_4, tagLabelsOK315_4⟩

private def tagSource315_5 : Erdos23Certificate103R1H8.RootTagSource host315 5 models5 :=
    ⟨tags315_5, tagsOK315_5, tagLabelsOK315_5⟩

private def tagSource315_6 : Erdos23Certificate103R1H8.RootTagSource host315 6 models6 :=
    ⟨tags315_6, tagsOK315_6, tagLabelsOK315_6⟩

theorem value315_0 : b0 host315 = -4561858498406400000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host315 tagSource315_4 tagSource315_5 tagSource315_6).symm.trans valueTagged315_0

private theorem fastScore315_1 : Erdos23Certificate103R1H8.footprintUpperScore host315 = -387242262528000000000000 := by decide +kernel
theorem value315_1 : b1 host315 = -387242262528000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host315).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host315).trans fastScore315_1)

theorem value315_2 : b2 host315 = 703656359712000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host315 tagSource315_4 tagSource315_5 tagSource315_6).symm.trans valueTagged315_2

theorem value315_3 : b3 host315 = 1913435256853805964906720 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host315 tagSource315_4 tagSource315_5 tagSource315_6).symm.trans valueTagged315_3

private theorem fastScore315_4 : Erdos23Certificate103R1H8.markedEmptyScore host315 = -1416395259936000000000000 := by decide +kernel
theorem value315_4 : b4 host315 = -1416395259936000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host315).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host315).trans fastScore315_4)

theorem value315_5 : b5 host315 = -10944252474888964702838400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host315 tagSource315_4 tagSource315_5 tagSource315_6).symm.trans valueTagged315_5

theorem value315_6 : b6 host315 = 6044741628516402823987200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host315 tagSource315_4 tagSource315_5 tagSource315_6).symm.trans valueTagged315_6

theorem value315_7 : b7 host315 = -450346078976288784307200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host315 tagSource315_4 tagSource315_5 tagSource315_6).symm.trans valueTagged315_7

theorem value315_8 : b8 host315 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host315 tagSource315_4 tagSource315_5 tagSource315_6).symm.trans valueTagged315_8

theorem value315_9 : b9 host315 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host315 tagSource315_4 tagSource315_5 tagSource315_6).symm.trans valueTagged315_9

theorem value315_10 : b10 host315 = -1539627862262639355187200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host315 tagSource315_4 tagSource315_5 tagSource315_6).symm.trans valueTagged315_10

theorem value315_11 : b11 host315 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host315 tagSource315_4 tagSource315_5 tagSource315_6).symm.trans valueTagged315_11

theorem value315_12 : b12 host315 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host315 tagSource315_4 tagSource315_5 tagSource315_6).symm.trans valueTagged315_12

theorem value315_13 : b13 host315 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host315 tagSource315_4 tagSource315_5 tagSource315_6).symm.trans valueTagged315_13

theorem value315_14 : b14 host315 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host315 tagSource315_4 tagSource315_5 tagSource315_6).symm.trans valueTagged315_14

theorem value315_15 : b15 host315 = 2499146006813967157660800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host315 tagSource315_4 tagSource315_5 tagSource315_6).symm.trans valueTagged315_15

theorem value315_16 : b16 host315 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host315 tagSource315_4 tagSource315_5 tagSource315_6).symm.trans valueTagged315_16

theorem value315_17 : b17 host315 = 1223715634604401312788480 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host315 tagSource315_4 tagSource315_5 tagSource315_6).symm.trans valueTagged315_17

theorem value315_18 : b18 host315 = 3586156387515668781648000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host315 tagSource315_4 tagSource315_5 tagSource315_6).symm.trans valueTagged315_18

theorem value315_19 : b19 host315 = 3270612585038966426994240 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host315 tagSource315_4 tagSource315_5 tagSource315_6).symm.trans valueTagged315_19

end Erdos23Certificate103R1H8Core
