import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged30

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource30_4 : Erdos23Certificate103R1H8.RootTagSource host30 4 models4 :=
    ⟨tags30_4, tagsOK30_4, tagLabelsOK30_4⟩

private def tagSource30_5 : Erdos23Certificate103R1H8.RootTagSource host30 5 models5 :=
    ⟨tags30_5, tagsOK30_5, tagLabelsOK30_5⟩

private def tagSource30_6 : Erdos23Certificate103R1H8.RootTagSource host30 6 models6 :=
    ⟨tags30_6, tagsOK30_6, tagLabelsOK30_6⟩

theorem value30_0 : b0 host30 = -34382577745152000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host30 tagSource30_4 tagSource30_5 tagSource30_6).symm.trans valueTagged30_0

private theorem fastScore30_1 : Erdos23Certificate103R1H8.footprintUpperScore host30 = 10899989594112000000000000 := by decide +kernel
theorem value30_1 : b1 host30 = 10899989594112000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host30).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host30).trans fastScore30_1)

theorem value30_2 : b2 host30 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host30 tagSource30_4 tagSource30_5 tagSource30_6).symm.trans valueTagged30_2

theorem value30_3 : b3 host30 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host30 tagSource30_4 tagSource30_5 tagSource30_6).symm.trans valueTagged30_3

private theorem fastScore30_4 : Erdos23Certificate103R1H8.markedEmptyScore host30 = 11616187163136000000000000 := by decide +kernel
theorem value30_4 : b4 host30 = 11616187163136000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host30).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host30).trans fastScore30_4)

theorem value30_5 : b5 host30 = 6879874645083284069184000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host30 tagSource30_4 tagSource30_5 tagSource30_6).symm.trans valueTagged30_5

theorem value30_6 : b6 host30 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host30 tagSource30_4 tagSource30_5 tagSource30_6).symm.trans valueTagged30_6

theorem value30_7 : b7 host30 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host30 tagSource30_4 tagSource30_5 tagSource30_6).symm.trans valueTagged30_7

theorem value30_8 : b8 host30 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host30 tagSource30_4 tagSource30_5 tagSource30_6).symm.trans valueTagged30_8

theorem value30_9 : b9 host30 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host30 tagSource30_4 tagSource30_5 tagSource30_6).symm.trans valueTagged30_9

theorem value30_10 : b10 host30 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host30 tagSource30_4 tagSource30_5 tagSource30_6).symm.trans valueTagged30_10

theorem value30_11 : b11 host30 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host30 tagSource30_4 tagSource30_5 tagSource30_6).symm.trans valueTagged30_11

theorem value30_12 : b12 host30 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host30 tagSource30_4 tagSource30_5 tagSource30_6).symm.trans valueTagged30_12

theorem value30_13 : b13 host30 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host30 tagSource30_4 tagSource30_5 tagSource30_6).symm.trans valueTagged30_13

theorem value30_14 : b14 host30 = -1267591732036533910368000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host30 tagSource30_4 tagSource30_5 tagSource30_6).symm.trans valueTagged30_14

theorem value30_15 : b15 host30 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host30 tagSource30_4 tagSource30_5 tagSource30_6).symm.trans valueTagged30_15

theorem value30_16 : b16 host30 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host30 tagSource30_4 tagSource30_5 tagSource30_6).symm.trans valueTagged30_16

theorem value30_17 : b17 host30 = 235639140694342552780800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host30 tagSource30_4 tagSource30_5 tagSource30_6).symm.trans valueTagged30_17

theorem value30_18 : b18 host30 = 5960335047039178824960000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host30 tagSource30_4 tagSource30_5 tagSource30_6).symm.trans valueTagged30_18

theorem value30_19 : b19 host30 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host30 tagSource30_4 tagSource30_5 tagSource30_6).symm.trans valueTagged30_19

end Erdos23Certificate103R1H8Core
