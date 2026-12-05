import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged320

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource320_4 : Erdos23Certificate103R1H8.RootTagSource host320 4 models4 :=
    ⟨tags320_4, tagsOK320_4, tagLabelsOK320_4⟩

private def tagSource320_5 : Erdos23Certificate103R1H8.RootTagSource host320 5 models5 :=
    ⟨tags320_5, tagsOK320_5, tagLabelsOK320_5⟩

private def tagSource320_6 : Erdos23Certificate103R1H8.RootTagSource host320 6 models6 :=
    ⟨tags320_6, tagsOK320_6, tagLabelsOK320_6⟩

theorem value320_0 : b0 host320 = -2420464036608000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host320 tagSource320_4 tagSource320_5 tagSource320_6).symm.trans valueTagged320_0

private theorem fastScore320_1 : Erdos23Certificate103R1H8.footprintUpperScore host320 = -1025311899648000000000000 := by decide +kernel
theorem value320_1 : b1 host320 = -1025311899648000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host320).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host320).trans fastScore320_1)

theorem value320_2 : b2 host320 = 141737599008000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host320 tagSource320_4 tagSource320_5 tagSource320_6).symm.trans valueTagged320_2

theorem value320_3 : b3 host320 = 1722939820342496660577120 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host320 tagSource320_4 tagSource320_5 tagSource320_6).symm.trans valueTagged320_3

private theorem fastScore320_4 : Erdos23Certificate103R1H8.markedEmptyScore host320 = -1424192132160000000000000 := by decide +kernel
theorem value320_4 : b4 host320 = -1424192132160000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host320).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host320).trans fastScore320_4)

theorem value320_5 : b5 host320 = -14721508818698254716038400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host320 tagSource320_4 tagSource320_5 tagSource320_6).symm.trans valueTagged320_5

theorem value320_6 : b6 host320 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host320 tagSource320_4 tagSource320_5 tagSource320_6).symm.trans valueTagged320_6

theorem value320_7 : b7 host320 = 13171276155330410743353600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host320 tagSource320_4 tagSource320_5 tagSource320_6).symm.trans valueTagged320_7

theorem value320_8 : b8 host320 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host320 tagSource320_4 tagSource320_5 tagSource320_6).symm.trans valueTagged320_8

theorem value320_9 : b9 host320 = 294083053056000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host320 tagSource320_4 tagSource320_5 tagSource320_6).symm.trans valueTagged320_9

theorem value320_10 : b10 host320 = 1477884172607048914387200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host320 tagSource320_4 tagSource320_5 tagSource320_6).symm.trans valueTagged320_10

theorem value320_11 : b11 host320 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host320 tagSource320_4 tagSource320_5 tagSource320_6).symm.trans valueTagged320_11

theorem value320_12 : b12 host320 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host320 tagSource320_4 tagSource320_5 tagSource320_6).symm.trans valueTagged320_12

theorem value320_13 : b13 host320 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host320 tagSource320_4 tagSource320_5 tagSource320_6).symm.trans valueTagged320_13

theorem value320_14 : b14 host320 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host320 tagSource320_4 tagSource320_5 tagSource320_6).symm.trans valueTagged320_14

theorem value320_15 : b15 host320 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host320 tagSource320_4 tagSource320_5 tagSource320_6).symm.trans valueTagged320_15

theorem value320_16 : b16 host320 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host320 tagSource320_4 tagSource320_5 tagSource320_6).symm.trans valueTagged320_16

theorem value320_17 : b17 host320 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host320 tagSource320_4 tagSource320_5 tagSource320_6).symm.trans valueTagged320_17

theorem value320_18 : b18 host320 = 2540017240934035961001600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host320 tagSource320_4 tagSource320_5 tagSource320_6).symm.trans valueTagged320_18

theorem value320_19 : b19 host320 = 185313389942630733406080 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host320 tagSource320_4 tagSource320_5 tagSource320_6).symm.trans valueTagged320_19

end Erdos23Certificate103R1H8Core
