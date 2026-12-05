import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged332

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource332_4 : Erdos23Certificate103R1H8.RootTagSource host332 4 models4 :=
    ⟨tags332_4, tagsOK332_4, tagLabelsOK332_4⟩

private def tagSource332_5 : Erdos23Certificate103R1H8.RootTagSource host332 5 models5 :=
    ⟨tags332_5, tagsOK332_5, tagLabelsOK332_5⟩

private def tagSource332_6 : Erdos23Certificate103R1H8.RootTagSource host332 6 models6 :=
    ⟨tags332_6, tagsOK332_6, tagLabelsOK332_6⟩

theorem value332_0 : b0 host332 = 2221891477862400000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host332 tagSource332_4 tagSource332_5 tagSource332_6).symm.trans valueTagged332_0

private theorem fastScore332_1 : Erdos23Certificate103R1H8.footprintUpperScore host332 = -1663381536768000000000000 := by decide +kernel
theorem value332_1 : b1 host332 = -1663381536768000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host332).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host332).trans fastScore332_1)

theorem value332_2 : b2 host332 = 985712706432000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host332 tagSource332_4 tagSource332_5 tagSource332_6).symm.trans valueTagged332_2

theorem value332_3 : b3 host332 = 6214567400123869813656960 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host332 tagSource332_4 tagSource332_5 tagSource332_6).symm.trans valueTagged332_3

private theorem fastScore332_4 : Erdos23Certificate103R1H8.markedEmptyScore host332 = -1431989004384000000000000 := by decide +kernel
theorem value332_4 : b4 host332 = -1431989004384000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host332).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host332).trans fastScore332_4)

theorem value332_5 : b5 host332 = -15607796638101168754627200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host332 tagSource332_4 tagSource332_5 tagSource332_6).symm.trans valueTagged332_5

theorem value332_6 : b6 host332 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host332 tagSource332_4 tagSource332_5 tagSource332_6).symm.trans valueTagged332_6

theorem value332_7 : b7 host332 = 11259387106572739193740800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host332 tagSource332_4 tagSource332_5 tagSource332_6).symm.trans valueTagged332_7

theorem value332_8 : b8 host332 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host332 tagSource332_4 tagSource332_5 tagSource332_6).symm.trans valueTagged332_8

theorem value332_9 : b9 host332 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host332 tagSource332_4 tagSource332_5 tagSource332_6).symm.trans valueTagged332_9

theorem value332_10 : b10 host332 = -3449487960406149179558400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host332 tagSource332_4 tagSource332_5 tagSource332_6).symm.trans valueTagged332_10

theorem value332_11 : b11 host332 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host332 tagSource332_4 tagSource332_5 tagSource332_6).symm.trans valueTagged332_11

theorem value332_12 : b12 host332 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host332 tagSource332_4 tagSource332_5 tagSource332_6).symm.trans valueTagged332_12

theorem value332_13 : b13 host332 = 621993488727325239417600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host332 tagSource332_4 tagSource332_5 tagSource332_6).symm.trans valueTagged332_13

theorem value332_14 : b14 host332 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host332 tagSource332_4 tagSource332_5 tagSource332_6).symm.trans valueTagged332_14

theorem value332_15 : b15 host332 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host332 tagSource332_4 tagSource332_5 tagSource332_6).symm.trans valueTagged332_15

theorem value332_16 : b16 host332 = -939987538444800000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host332 tagSource332_4 tagSource332_5 tagSource332_6).symm.trans valueTagged332_16

theorem value332_17 : b17 host332 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host332 tagSource332_4 tagSource332_5 tagSource332_6).symm.trans valueTagged332_17

theorem value332_18 : b18 host332 = 1599916057398189154828800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host332 tagSource332_4 tagSource332_5 tagSource332_6).symm.trans valueTagged332_18

theorem value332_19 : b19 host332 = 130902980288174839958400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host332 tagSource332_4 tagSource332_5 tagSource332_6).symm.trans valueTagged332_19

end Erdos23Certificate103R1H8Core
