import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged318

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource318_4 : Erdos23Certificate103R1H8.RootTagSource host318 4 models4 :=
    ⟨tags318_4, tagsOK318_4, tagLabelsOK318_4⟩

private def tagSource318_5 : Erdos23Certificate103R1H8.RootTagSource host318 5 models5 :=
    ⟨tags318_5, tagsOK318_5, tagLabelsOK318_5⟩

private def tagSource318_6 : Erdos23Certificate103R1H8.RootTagSource host318 6 models6 :=
    ⟨tags318_6, tagsOK318_6, tagLabelsOK318_6⟩

theorem value318_0 : b0 host318 = 168074377689600000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host318 tagSource318_4 tagSource318_5 tagSource318_6).symm.trans valueTagged318_0

private theorem fastScore318_1 : Erdos23Certificate103R1H8.footprintUpperScore host318 = -1663381536768000000000000 := by decide +kernel
theorem value318_1 : b1 host318 = -1663381536768000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host318).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host318).trans fastScore318_1)

theorem value318_2 : b2 host318 = -1245601723968000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host318 tagSource318_4 tagSource318_5 tagSource318_6).symm.trans valueTagged318_2

theorem value318_3 : b3 host318 = 1581312894193732767091200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host318 tagSource318_4 tagSource318_5 tagSource318_6).symm.trans valueTagged318_3

private theorem fastScore318_4 : Erdos23Certificate103R1H8.markedEmptyScore host318 = -1431989004384000000000000 := by decide +kernel
theorem value318_4 : b4 host318 = -1431989004384000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host318).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host318).trans fastScore318_4)

theorem value318_5 : b5 host318 = -6782345522284342785148800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host318 tagSource318_4 tagSource318_5 tagSource318_6).symm.trans valueTagged318_5

theorem value318_6 : b6 host318 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host318 tagSource318_4 tagSource318_5 tagSource318_6).symm.trans valueTagged318_6

theorem value318_7 : b7 host318 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host318 tagSource318_4 tagSource318_5 tagSource318_6).symm.trans valueTagged318_7

theorem value318_8 : b8 host318 = 1589199193846106043955200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host318 tagSource318_4 tagSource318_5 tagSource318_6).symm.trans valueTagged318_8

theorem value318_9 : b9 host318 = 654028812174167513222400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host318 tagSource318_4 tagSource318_5 tagSource318_6).symm.trans valueTagged318_9

theorem value318_10 : b10 host318 = 3814173582912000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host318 tagSource318_4 tagSource318_5 tagSource318_6).symm.trans valueTagged318_10

theorem value318_11 : b11 host318 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host318 tagSource318_4 tagSource318_5 tagSource318_6).symm.trans valueTagged318_11

theorem value318_12 : b12 host318 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host318 tagSource318_4 tagSource318_5 tagSource318_6).symm.trans valueTagged318_12

theorem value318_13 : b13 host318 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host318 tagSource318_4 tagSource318_5 tagSource318_6).symm.trans valueTagged318_13

theorem value318_14 : b14 host318 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host318 tagSource318_4 tagSource318_5 tagSource318_6).symm.trans valueTagged318_14

theorem value318_15 : b15 host318 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host318 tagSource318_4 tagSource318_5 tagSource318_6).symm.trans valueTagged318_15

theorem value318_16 : b16 host318 = 5002437109366039056537600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host318 tagSource318_4 tagSource318_5 tagSource318_6).symm.trans valueTagged318_16

theorem value318_17 : b17 host318 = 256106922554819538020160 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host318 tagSource318_4 tagSource318_5 tagSource318_6).symm.trans valueTagged318_17

theorem value318_18 : b18 host318 = -889351822400678073656640 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host318 tagSource318_4 tagSource318_5 tagSource318_6).symm.trans valueTagged318_18

theorem value318_19 : b19 host318 = -1110942463810584681564480 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host318 tagSource318_4 tagSource318_5 tagSource318_6).symm.trans valueTagged318_19

end Erdos23Certificate103R1H8Core
