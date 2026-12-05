import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged38

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource38_4 : Erdos23Certificate103R1H8.RootTagSource host38 4 models4 :=
    ⟨tags38_4, tagsOK38_4, tagLabelsOK38_4⟩

private def tagSource38_5 : Erdos23Certificate103R1H8.RootTagSource host38 5 models5 :=
    ⟨tags38_5, tagsOK38_5, tagLabelsOK38_5⟩

private def tagSource38_6 : Erdos23Certificate103R1H8.RootTagSource host38 6 models6 :=
    ⟨tags38_6, tagsOK38_6, tagLabelsOK38_6⟩

theorem value38_0 : b0 host38 = -4807273714790400000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host38 tagSource38_4 tagSource38_5 tagSource38_6).symm.trans valueTagged38_0

private theorem fastScore38_1 : Erdos23Certificate103R1H8.footprintUpperScore host38 = -1885605789696000000000000 := by decide +kernel
theorem value38_1 : b1 host38 = -1885605789696000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host38).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host38).trans fastScore38_1)

theorem value38_2 : b2 host38 = 2508816978720000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host38 tagSource38_4 tagSource38_5 tagSource38_6).symm.trans valueTagged38_2

theorem value38_3 : b3 host38 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host38 tagSource38_4 tagSource38_5 tagSource38_6).symm.trans valueTagged38_3

private theorem fastScore38_4 : Erdos23Certificate103R1H8.markedEmptyScore host38 = 5145070099584000000000000 := by decide +kernel
theorem value38_4 : b4 host38 = 5145070099584000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host38).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host38).trans fastScore38_4)

theorem value38_5 : b5 host38 = 5609048912926805566771200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host38 tagSource38_4 tagSource38_5 tagSource38_6).symm.trans valueTagged38_5

theorem value38_6 : b6 host38 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host38 tagSource38_4 tagSource38_5 tagSource38_6).symm.trans valueTagged38_6

theorem value38_7 : b7 host38 = -7087939989092352033408000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host38 tagSource38_4 tagSource38_5 tagSource38_6).symm.trans valueTagged38_7

theorem value38_8 : b8 host38 = -3952387874710245774067200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host38 tagSource38_4 tagSource38_5 tagSource38_6).symm.trans valueTagged38_8

theorem value38_9 : b9 host38 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host38 tagSource38_4 tagSource38_5 tagSource38_6).symm.trans valueTagged38_9

theorem value38_10 : b10 host38 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host38 tagSource38_4 tagSource38_5 tagSource38_6).symm.trans valueTagged38_10

theorem value38_11 : b11 host38 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host38 tagSource38_4 tagSource38_5 tagSource38_6).symm.trans valueTagged38_11

theorem value38_12 : b12 host38 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host38 tagSource38_4 tagSource38_5 tagSource38_6).symm.trans valueTagged38_12

theorem value38_13 : b13 host38 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host38 tagSource38_4 tagSource38_5 tagSource38_6).symm.trans valueTagged38_13

theorem value38_14 : b14 host38 = 1254534383421514421280000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host38 tagSource38_4 tagSource38_5 tagSource38_6).symm.trans valueTagged38_14

theorem value38_15 : b15 host38 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host38 tagSource38_4 tagSource38_5 tagSource38_6).symm.trans valueTagged38_15

theorem value38_16 : b16 host38 = -608535724608000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host38 tagSource38_4 tagSource38_5 tagSource38_6).symm.trans valueTagged38_16

theorem value38_17 : b17 host38 = 3297721719874009131187200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host38 tagSource38_4 tagSource38_5 tagSource38_6).symm.trans valueTagged38_17

theorem value38_18 : b18 host38 = 3180418671827378243088000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host38 tagSource38_4 tagSource38_5 tagSource38_6).symm.trans valueTagged38_18

theorem value38_19 : b19 host38 = -2712182738222308543111680 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host38 tagSource38_4 tagSource38_5 tagSource38_6).symm.trans valueTagged38_19

end Erdos23Certificate103R1H8Core
