import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged42

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource42_4 : Erdos23Certificate103R1H8.RootTagSource host42 4 models4 :=
    ⟨tags42_4, tagsOK42_4, tagLabelsOK42_4⟩

private def tagSource42_5 : Erdos23Certificate103R1H8.RootTagSource host42 5 models5 :=
    ⟨tags42_5, tagsOK42_5, tagLabelsOK42_5⟩

private def tagSource42_6 : Erdos23Certificate103R1H8.RootTagSource host42 6 models6 :=
    ⟨tags42_6, tagsOK42_6, tagLabelsOK42_6⟩

theorem value42_0 : b0 host42 = -15348056294822400000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host42 tagSource42_4 tagSource42_5 tagSource42_6).symm.trans valueTagged42_0

private theorem fastScore42_1 : Erdos23Certificate103R1H8.footprintUpperScore host42 = -1203531350016000000000000 := by decide +kernel
theorem value42_1 : b1 host42 = -1203531350016000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host42).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host42).trans fastScore42_1)

theorem value42_2 : b2 host42 = 763036643232000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host42 tagSource42_4 tagSource42_5 tagSource42_6).symm.trans valueTagged42_2

theorem value42_3 : b3 host42 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host42 tagSource42_4 tagSource42_5 tagSource42_6).symm.trans valueTagged42_3

private theorem fastScore42_4 : Erdos23Certificate103R1H8.markedEmptyScore host42 = 5152866971808000000000000 := by decide +kernel
theorem value42_4 : b4 host42 = 5152866971808000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host42).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host42).trans fastScore42_4)

theorem value42_5 : b5 host42 = 9902598904657777042627200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host42 tagSource42_4 tagSource42_5 tagSource42_6).symm.trans valueTagged42_5

theorem value42_6 : b6 host42 = 1636252991460636269011200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host42 tagSource42_4 tagSource42_5 tagSource42_6).symm.trans valueTagged42_6

theorem value42_7 : b7 host42 = -1734618072492969412032000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host42 tagSource42_4 tagSource42_5 tagSource42_6).symm.trans valueTagged42_7

theorem value42_8 : b8 host42 = -6164732512081923620947200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host42 tagSource42_4 tagSource42_5 tagSource42_6).symm.trans valueTagged42_8

theorem value42_9 : b9 host42 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host42 tagSource42_4 tagSource42_5 tagSource42_6).symm.trans valueTagged42_9

theorem value42_10 : b10 host42 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host42 tagSource42_4 tagSource42_5 tagSource42_6).symm.trans valueTagged42_10

theorem value42_11 : b11 host42 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host42 tagSource42_4 tagSource42_5 tagSource42_6).symm.trans valueTagged42_11

theorem value42_12 : b12 host42 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host42 tagSource42_4 tagSource42_5 tagSource42_6).symm.trans valueTagged42_12

theorem value42_13 : b13 host42 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host42 tagSource42_4 tagSource42_5 tagSource42_6).symm.trans valueTagged42_13

theorem value42_14 : b14 host42 = 1753354364411369002363200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host42 tagSource42_4 tagSource42_5 tagSource42_6).symm.trans valueTagged42_14

theorem value42_15 : b15 host42 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host42 tagSource42_4 tagSource42_5 tagSource42_6).symm.trans valueTagged42_15

theorem value42_16 : b16 host42 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host42 tagSource42_4 tagSource42_5 tagSource42_6).symm.trans valueTagged42_16

theorem value42_17 : b17 host42 = 1209078037100099211727680 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host42 tagSource42_4 tagSource42_5 tagSource42_6).symm.trans valueTagged42_17

theorem value42_18 : b18 host42 = 460948606614227064715200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host42 tagSource42_4 tagSource42_5 tagSource42_6).symm.trans valueTagged42_18

theorem value42_19 : b19 host42 = 3514586604201282472279680 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host42 tagSource42_4 tagSource42_5 tagSource42_6).symm.trans valueTagged42_19

end Erdos23Certificate103R1H8Core
