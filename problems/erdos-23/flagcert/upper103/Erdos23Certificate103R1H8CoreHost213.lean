import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged213

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource213_4 : Erdos23Certificate103R1H8.RootTagSource host213 4 models4 :=
    ⟨tags213_4, tagsOK213_4, tagLabelsOK213_4⟩

private def tagSource213_5 : Erdos23Certificate103R1H8.RootTagSource host213 5 models5 :=
    ⟨tags213_5, tagsOK213_5, tagLabelsOK213_5⟩

private def tagSource213_6 : Erdos23Certificate103R1H8.RootTagSource host213 6 models6 :=
    ⟨tags213_6, tagsOK213_6, tagLabelsOK213_6⟩

theorem value213_0 : b0 host213 = 9030681107251200000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host213 tagSource213_4 tagSource213_5 tagSource213_6).symm.trans valueTagged213_0

private theorem fastScore213_1 : Erdos23Certificate103R1H8.footprintUpperScore host213 = -1445557764096000000000000 := by decide +kernel
theorem value213_1 : b1 host213 = -1445557764096000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host213).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host213).trans fastScore213_1)

theorem value213_2 : b2 host213 = 4616817043680000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host213 tagSource213_4 tagSource213_5 tagSource213_6).symm.trans valueTagged213_2

theorem value213_3 : b3 host213 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host213 tagSource213_4 tagSource213_5 tagSource213_6).symm.trans valueTagged213_3

private theorem fastScore213_4 : Erdos23Certificate103R1H8.markedEmptyScore host213 = -1071875701248000000000000 := by decide +kernel
theorem value213_4 : b4 host213 = -1071875701248000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host213).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host213).trans fastScore213_4)

theorem value213_5 : b5 host213 = -9514182914872642392595200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host213 tagSource213_4 tagSource213_5 tagSource213_6).symm.trans valueTagged213_5

theorem value213_6 : b6 host213 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host213 tagSource213_4 tagSource213_5 tagSource213_6).symm.trans valueTagged213_6

theorem value213_7 : b7 host213 = -7623498027004966597248000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host213 tagSource213_4 tagSource213_5 tagSource213_6).symm.trans valueTagged213_7

theorem value213_8 : b8 host213 = 4792705145564747188608000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host213 tagSource213_4 tagSource213_5 tagSource213_6).symm.trans valueTagged213_8

theorem value213_9 : b9 host213 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host213 tagSource213_4 tagSource213_5 tagSource213_6).symm.trans valueTagged213_9

theorem value213_10 : b10 host213 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host213 tagSource213_4 tagSource213_5 tagSource213_6).symm.trans valueTagged213_10

theorem value213_11 : b11 host213 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host213 tagSource213_4 tagSource213_5 tagSource213_6).symm.trans valueTagged213_11

theorem value213_12 : b12 host213 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host213 tagSource213_4 tagSource213_5 tagSource213_6).symm.trans valueTagged213_12

theorem value213_13 : b13 host213 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host213 tagSource213_4 tagSource213_5 tagSource213_6).symm.trans valueTagged213_13

theorem value213_14 : b14 host213 = -4714136463305183705568000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host213 tagSource213_4 tagSource213_5 tagSource213_6).symm.trans valueTagged213_14

theorem value213_15 : b15 host213 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host213 tagSource213_4 tagSource213_5 tagSource213_6).symm.trans valueTagged213_15

theorem value213_16 : b16 host213 = 3849146796211200000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host213 tagSource213_4 tagSource213_5 tagSource213_6).symm.trans valueTagged213_16

theorem value213_17 : b17 host213 = 3302944672043435758137600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host213 tagSource213_4 tagSource213_5 tagSource213_6).symm.trans valueTagged213_17

theorem value213_18 : b18 host213 = -2496624285948124877769600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host213 tagSource213_4 tagSource213_5 tagSource213_6).symm.trans valueTagged213_18

theorem value213_19 : b19 host213 = 1215293243718663090078720 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host213 tagSource213_4 tagSource213_5 tagSource213_6).symm.trans valueTagged213_19

end Erdos23Certificate103R1H8Core
