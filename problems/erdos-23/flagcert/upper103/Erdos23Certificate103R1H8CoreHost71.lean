import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged71

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource71_4 : Erdos23Certificate103R1H8.RootTagSource host71 4 models4 :=
    ⟨tags71_4, tagsOK71_4, tagLabelsOK71_4⟩

private def tagSource71_5 : Erdos23Certificate103R1H8.RootTagSource host71 5 models5 :=
    ⟨tags71_5, tagsOK71_5, tagLabelsOK71_5⟩

private def tagSource71_6 : Erdos23Certificate103R1H8.RootTagSource host71 6 models6 :=
    ⟨tags71_6, tagsOK71_6, tagLabelsOK71_6⟩

theorem value71_0 : b0 host71 = -36716663171174400000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host71 tagSource71_4 tagSource71_5 tagSource71_6).symm.trans valueTagged71_0

private theorem fastScore71_1 : Erdos23Certificate103R1H8.footprintUpperScore host71 = 5025348452352000000000000 := by decide +kernel
theorem value71_1 : b1 host71 = 5025348452352000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host71).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host71).trans fastScore71_1)

theorem value71_2 : b2 host71 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host71 tagSource71_4 tagSource71_5 tagSource71_6).symm.trans valueTagged71_2

theorem value71_3 : b3 host71 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host71 tagSource71_4 tagSource71_5 tagSource71_6).symm.trans valueTagged71_3

private theorem fastScore71_4 : Erdos23Certificate103R1H8.markedEmptyScore host71 = 8042904940992000000000000 := by decide +kernel
theorem value71_4 : b4 host71 = 8042904940992000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host71).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host71).trans fastScore71_4)

theorem value71_5 : b5 host71 = -13494865438184348841753600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host71 tagSource71_4 tagSource71_5 tagSource71_6).symm.trans valueTagged71_5

theorem value71_6 : b6 host71 = 26766520330054605533913600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host71 tagSource71_4 tagSource71_5 tagSource71_6).symm.trans valueTagged71_6

theorem value71_7 : b7 host71 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host71 tagSource71_4 tagSource71_5 tagSource71_6).symm.trans valueTagged71_7

theorem value71_8 : b8 host71 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host71 tagSource71_4 tagSource71_5 tagSource71_6).symm.trans valueTagged71_8

theorem value71_9 : b9 host71 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host71 tagSource71_4 tagSource71_5 tagSource71_6).symm.trans valueTagged71_9

theorem value71_10 : b10 host71 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host71 tagSource71_4 tagSource71_5 tagSource71_6).symm.trans valueTagged71_10

theorem value71_11 : b11 host71 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host71 tagSource71_4 tagSource71_5 tagSource71_6).symm.trans valueTagged71_11

theorem value71_12 : b12 host71 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host71 tagSource71_4 tagSource71_5 tagSource71_6).symm.trans valueTagged71_12

theorem value71_13 : b13 host71 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host71 tagSource71_4 tagSource71_5 tagSource71_6).symm.trans valueTagged71_13

theorem value71_14 : b14 host71 = 4842485291879968780512000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host71 tagSource71_4 tagSource71_5 tagSource71_6).symm.trans valueTagged71_14

theorem value71_15 : b15 host71 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host71 tagSource71_4 tagSource71_5 tagSource71_6).symm.trans valueTagged71_15

theorem value71_16 : b16 host71 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host71 tagSource71_4 tagSource71_5 tagSource71_6).symm.trans valueTagged71_16

theorem value71_17 : b17 host71 = -693633172974842724433920 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host71 tagSource71_4 tagSource71_5 tagSource71_6).symm.trans valueTagged71_17

theorem value71_18 : b18 host71 = 1189223640189783647827200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host71 tagSource71_4 tagSource71_5 tagSource71_6).symm.trans valueTagged71_18

theorem value71_19 : b19 host71 = 4980488101030480125542400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host71 tagSource71_4 tagSource71_5 tagSource71_6).symm.trans valueTagged71_19

end Erdos23Certificate103R1H8Core
