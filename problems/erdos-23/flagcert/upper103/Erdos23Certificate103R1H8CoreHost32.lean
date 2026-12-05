import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged32

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource32_4 : Erdos23Certificate103R1H8.RootTagSource host32 4 models4 :=
    ⟨tags32_4, tagsOK32_4, tagLabelsOK32_4⟩

private def tagSource32_5 : Erdos23Certificate103R1H8.RootTagSource host32 5 models5 :=
    ⟨tags32_5, tagsOK32_5, tagLabelsOK32_5⟩

private def tagSource32_6 : Erdos23Certificate103R1H8.RootTagSource host32 6 models6 :=
    ⟨tags32_6, tagsOK32_6, tagLabelsOK32_6⟩

theorem value32_0 : b0 host32 = -20611482830899200000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host32 tagSource32_4 tagSource32_5 tagSource32_6).symm.trans valueTagged32_0

private theorem fastScore32_1 : Erdos23Certificate103R1H8.footprintUpperScore host32 = 1603975053312000000000000 := by decide +kernel
theorem value32_1 : b1 host32 = 1603975053312000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host32).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host32).trans fastScore32_1)

theorem value32_2 : b2 host32 = 881797210272000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host32 tagSource32_4 tagSource32_5 tagSource32_6).symm.trans valueTagged32_2

theorem value32_3 : b3 host32 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host32 tagSource32_4 tagSource32_5 tagSource32_6).symm.trans valueTagged32_3

private theorem fastScore32_4 : Erdos23Certificate103R1H8.markedEmptyScore host32 = -10281219814080000000000000 := by decide +kernel
theorem value32_4 : b4 host32 = -10281219814080000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host32).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host32).trans fastScore32_4)

theorem value32_5 : b5 host32 = 13186910763753042980678400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host32 tagSource32_4 tagSource32_5 tagSource32_6).symm.trans valueTagged32_5

theorem value32_6 : b6 host32 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host32 tagSource32_4 tagSource32_5 tagSource32_6).symm.trans valueTagged32_6

theorem value32_7 : b7 host32 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host32 tagSource32_4 tagSource32_5 tagSource32_6).symm.trans valueTagged32_7

theorem value32_8 : b8 host32 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host32 tagSource32_4 tagSource32_5 tagSource32_6).symm.trans valueTagged32_8

theorem value32_9 : b9 host32 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host32 tagSource32_4 tagSource32_5 tagSource32_6).symm.trans valueTagged32_9

theorem value32_10 : b10 host32 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host32 tagSource32_4 tagSource32_5 tagSource32_6).symm.trans valueTagged32_10

theorem value32_11 : b11 host32 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host32 tagSource32_4 tagSource32_5 tagSource32_6).symm.trans valueTagged32_11

theorem value32_12 : b12 host32 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host32 tagSource32_4 tagSource32_5 tagSource32_6).symm.trans valueTagged32_12

theorem value32_13 : b13 host32 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host32 tagSource32_4 tagSource32_5 tagSource32_6).symm.trans valueTagged32_13

theorem value32_14 : b14 host32 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host32 tagSource32_4 tagSource32_5 tagSource32_6).symm.trans valueTagged32_14

theorem value32_15 : b15 host32 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host32 tagSource32_4 tagSource32_5 tagSource32_6).symm.trans valueTagged32_15

theorem value32_16 : b16 host32 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host32 tagSource32_4 tagSource32_5 tagSource32_6).symm.trans valueTagged32_16

theorem value32_17 : b17 host32 = 2827669688332110633369600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host32 tagSource32_4 tagSource32_5 tagSource32_6).symm.trans valueTagged32_17

theorem value32_18 : b18 host32 = 5580444721147197905289600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host32 tagSource32_4 tagSource32_5 tagSource32_6).symm.trans valueTagged32_18

theorem value32_19 : b19 host32 = 6753635066887342973418240 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host32 tagSource32_4 tagSource32_5 tagSource32_6).symm.trans valueTagged32_19

end Erdos23Certificate103R1H8Core
