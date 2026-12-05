import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged33

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource33_4 : Erdos23Certificate103R1H8.RootTagSource host33 4 models4 :=
    ⟨tags33_4, tagsOK33_4, tagLabelsOK33_4⟩

private def tagSource33_5 : Erdos23Certificate103R1H8.RootTagSource host33 5 models5 :=
    ⟨tags33_5, tagsOK33_5, tagLabelsOK33_5⟩

private def tagSource33_6 : Erdos23Certificate103R1H8.RootTagSource host33 6 models6 :=
    ⟨tags33_6, tagsOK33_6, tagLabelsOK33_6⟩

theorem value33_0 : b0 host33 = -7116450736896000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host33 tagSource33_4 tagSource33_5 tagSource33_6).symm.trans valueTagged33_0

private theorem fastScore33_1 : Erdos23Certificate103R1H8.footprintUpperScore host33 = -1564370731008000000000000 := by decide +kernel
theorem value33_1 : b1 host33 = -1564370731008000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host33).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host33).trans fastScore33_1)

theorem value33_2 : b2 host33 = 4112084633760000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host33 tagSource33_4 tagSource33_5 tagSource33_6).symm.trans valueTagged33_2

theorem value33_3 : b3 host33 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host33 tagSource33_4 tagSource33_5 tagSource33_6).symm.trans valueTagged33_3

private theorem fastScore33_4 : Erdos23Certificate103R1H8.markedEmptyScore host33 = -10468344747456000000000000 := by decide +kernel
theorem value33_4 : b4 host33 = -10468344747456000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host33).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host33).trans fastScore33_4)

theorem value33_5 : b5 host33 = 9357787095208812388512000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host33 tagSource33_4 tagSource33_5 tagSource33_6).symm.trans valueTagged33_5

theorem value33_6 : b6 host33 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host33 tagSource33_4 tagSource33_5 tagSource33_6).symm.trans valueTagged33_6

theorem value33_7 : b7 host33 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host33 tagSource33_4 tagSource33_5 tagSource33_6).symm.trans valueTagged33_7

theorem value33_8 : b8 host33 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host33 tagSource33_4 tagSource33_5 tagSource33_6).symm.trans valueTagged33_8

theorem value33_9 : b9 host33 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host33 tagSource33_4 tagSource33_5 tagSource33_6).symm.trans valueTagged33_9

theorem value33_10 : b10 host33 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host33 tagSource33_4 tagSource33_5 tagSource33_6).symm.trans valueTagged33_10

theorem value33_11 : b11 host33 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host33 tagSource33_4 tagSource33_5 tagSource33_6).symm.trans valueTagged33_11

theorem value33_12 : b12 host33 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host33 tagSource33_4 tagSource33_5 tagSource33_6).symm.trans valueTagged33_12

theorem value33_13 : b13 host33 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host33 tagSource33_4 tagSource33_5 tagSource33_6).symm.trans valueTagged33_13

theorem value33_14 : b14 host33 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host33 tagSource33_4 tagSource33_5 tagSource33_6).symm.trans valueTagged33_14

theorem value33_15 : b15 host33 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host33 tagSource33_4 tagSource33_5 tagSource33_6).symm.trans valueTagged33_15

theorem value33_16 : b16 host33 = -1072966186944000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host33 tagSource33_4 tagSource33_5 tagSource33_6).symm.trans valueTagged33_16

theorem value33_17 : b17 host33 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host33 tagSource33_4 tagSource33_5 tagSource33_6).symm.trans valueTagged33_17

theorem value33_18 : b18 host33 = 4503240376938130864320000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host33 tagSource33_4 tagSource33_5 tagSource33_6).symm.trans valueTagged33_18

theorem value33_19 : b19 host33 = 2190767081395358836742400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host33 tagSource33_4 tagSource33_5 tagSource33_6).symm.trans valueTagged33_19

end Erdos23Certificate103R1H8Core
