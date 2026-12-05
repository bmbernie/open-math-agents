import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged20

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource20_4 : Erdos23Certificate103R1H8.RootTagSource host20 4 models4 :=
    ⟨tags20_4, tagsOK20_4, tagLabelsOK20_4⟩

private def tagSource20_5 : Erdos23Certificate103R1H8.RootTagSource host20 5 models5 :=
    ⟨tags20_5, tagsOK20_5, tagLabelsOK20_5⟩

private def tagSource20_6 : Erdos23Certificate103R1H8.RootTagSource host20 6 models6 :=
    ⟨tags20_6, tagsOK20_6, tagLabelsOK20_6⟩

theorem value20_0 : b0 host20 = -26079682785177600000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host20 tagSource20_4 tagSource20_5 tagSource20_6).symm.trans valueTagged20_0

private theorem fastScore20_1 : Erdos23Certificate103R1H8.footprintUpperScore host20 = 1348747198464000000000000 := by decide +kernel
theorem value20_1 : b1 host20 = 1348747198464000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host20).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host20).trans fastScore20_1)

theorem value20_2 : b2 host20 = 2706224451264000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host20 tagSource20_4 tagSource20_5 tagSource20_6).symm.trans valueTagged20_2

theorem value20_3 : b3 host20 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host20 tagSource20_4 tagSource20_5 tagSource20_6).symm.trans valueTagged20_3

private theorem fastScore20_4 : Erdos23Certificate103R1H8.markedEmptyScore host20 = -1048485084576000000000000 := by decide +kernel
theorem value20_4 : b4 host20 = -1048485084576000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host20).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host20).trans fastScore20_4)

theorem value20_5 : b5 host20 = 13550815095517405641052800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host20 tagSource20_4 tagSource20_5 tagSource20_6).symm.trans valueTagged20_5

theorem value20_6 : b6 host20 = 5412485463879084757689600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host20 tagSource20_4 tagSource20_5 tagSource20_6).symm.trans valueTagged20_6

theorem value20_7 : b7 host20 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host20 tagSource20_4 tagSource20_5 tagSource20_6).symm.trans valueTagged20_7

theorem value20_8 : b8 host20 = -7357025511580897403913600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host20 tagSource20_4 tagSource20_5 tagSource20_6).symm.trans valueTagged20_8

theorem value20_9 : b9 host20 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host20 tagSource20_4 tagSource20_5 tagSource20_6).symm.trans valueTagged20_9

theorem value20_10 : b10 host20 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host20 tagSource20_4 tagSource20_5 tagSource20_6).symm.trans valueTagged20_10

theorem value20_11 : b11 host20 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host20 tagSource20_4 tagSource20_5 tagSource20_6).symm.trans valueTagged20_11

theorem value20_12 : b12 host20 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host20 tagSource20_4 tagSource20_5 tagSource20_6).symm.trans valueTagged20_12

theorem value20_13 : b13 host20 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host20 tagSource20_4 tagSource20_5 tagSource20_6).symm.trans valueTagged20_13

theorem value20_14 : b14 host20 = -1699247395915145948534400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host20 tagSource20_4 tagSource20_5 tagSource20_6).symm.trans valueTagged20_14

theorem value20_15 : b15 host20 = 8336700568527326970969600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host20 tagSource20_4 tagSource20_5 tagSource20_6).symm.trans valueTagged20_15

theorem value20_16 : b16 host20 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host20 tagSource20_4 tagSource20_5 tagSource20_6).symm.trans valueTagged20_16

theorem value20_17 : b17 host20 = 836518949464916062371840 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host20 tagSource20_4 tagSource20_5 tagSource20_6).symm.trans valueTagged20_17

theorem value20_18 : b18 host20 = 2146461554979767083507200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host20 tagSource20_4 tagSource20_5 tagSource20_6).symm.trans valueTagged20_18

theorem value20_19 : b19 host20 = 1788453066704698280007360 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host20 tagSource20_4 tagSource20_5 tagSource20_6).symm.trans valueTagged20_19

end Erdos23Certificate103R1H8Core
