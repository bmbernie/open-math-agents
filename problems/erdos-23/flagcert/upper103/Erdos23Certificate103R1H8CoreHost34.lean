import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged34

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource34_4 : Erdos23Certificate103R1H8.RootTagSource host34 4 models4 :=
    ⟨tags34_4, tagsOK34_4, tagLabelsOK34_4⟩

private def tagSource34_5 : Erdos23Certificate103R1H8.RootTagSource host34 5 models5 :=
    ⟨tags34_5, tagsOK34_5, tagLabelsOK34_5⟩

private def tagSource34_6 : Erdos23Certificate103R1H8.RootTagSource host34 6 models6 :=
    ⟨tags34_6, tagsOK34_6, tagLabelsOK34_6⟩

theorem value34_0 : b0 host34 = 6140563006464000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host34 tagSource34_4 tagSource34_5 tagSource34_6).symm.trans valueTagged34_0

private theorem fastScore34_1 : Erdos23Certificate103R1H8.footprintUpperScore host34 = -4732716515328000000000000 := by decide +kernel
theorem value34_1 : b1 host34 = -4732716515328000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host34).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host34).trans fastScore34_1)

theorem value34_2 : b2 host34 = 11445549648480000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host34 tagSource34_4 tagSource34_5 tagSource34_6).symm.trans valueTagged34_2

theorem value34_3 : b3 host34 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host34 tagSource34_4 tagSource34_5 tagSource34_6).symm.trans valueTagged34_3

private theorem fastScore34_4 : Erdos23Certificate103R1H8.markedEmptyScore host34 = -10655469680832000000000000 := by decide +kernel
theorem value34_4 : b4 host34 = -10655469680832000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host34).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host34).trans fastScore34_4)

theorem value34_5 : b5 host34 = 3935113842439028216448000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host34 tagSource34_4 tagSource34_5 tagSource34_6).symm.trans valueTagged34_5

theorem value34_6 : b6 host34 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host34 tagSource34_4 tagSource34_5 tagSource34_6).symm.trans valueTagged34_6

theorem value34_7 : b7 host34 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host34 tagSource34_4 tagSource34_5 tagSource34_6).symm.trans valueTagged34_7

theorem value34_8 : b8 host34 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host34 tagSource34_4 tagSource34_5 tagSource34_6).symm.trans valueTagged34_8

theorem value34_9 : b9 host34 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host34 tagSource34_4 tagSource34_5 tagSource34_6).symm.trans valueTagged34_9

theorem value34_10 : b10 host34 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host34 tagSource34_4 tagSource34_5 tagSource34_6).symm.trans valueTagged34_10

theorem value34_11 : b11 host34 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host34 tagSource34_4 tagSource34_5 tagSource34_6).symm.trans valueTagged34_11

theorem value34_12 : b12 host34 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host34 tagSource34_4 tagSource34_5 tagSource34_6).symm.trans valueTagged34_12

theorem value34_13 : b13 host34 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host34 tagSource34_4 tagSource34_5 tagSource34_6).symm.trans valueTagged34_13

theorem value34_14 : b14 host34 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host34 tagSource34_4 tagSource34_5 tagSource34_6).symm.trans valueTagged34_14

theorem value34_15 : b15 host34 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host34 tagSource34_4 tagSource34_5 tagSource34_6).symm.trans valueTagged34_15

theorem value34_16 : b16 host34 = -6437797121664000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host34 tagSource34_4 tagSource34_5 tagSource34_6).symm.trans valueTagged34_16

theorem value34_17 : b17 host34 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host34 tagSource34_4 tagSource34_5 tagSource34_6).symm.trans valueTagged34_17

theorem value34_18 : b18 host34 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host34 tagSource34_4 tagSource34_5 tagSource34_6).symm.trans valueTagged34_18

theorem value34_19 : b19 host34 = 246472986145281638400000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host34 tagSource34_4 tagSource34_5 tagSource34_6).symm.trans valueTagged34_19

end Erdos23Certificate103R1H8Core
