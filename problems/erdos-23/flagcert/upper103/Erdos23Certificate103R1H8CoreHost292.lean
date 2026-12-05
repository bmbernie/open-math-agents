import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged292

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource292_4 : Erdos23Certificate103R1H8.RootTagSource host292 4 models4 :=
    ⟨tags292_4, tagsOK292_4, tagLabelsOK292_4⟩

private def tagSource292_5 : Erdos23Certificate103R1H8.RootTagSource host292 5 models5 :=
    ⟨tags292_5, tagsOK292_5, tagLabelsOK292_5⟩

private def tagSource292_6 : Erdos23Certificate103R1H8.RootTagSource host292 6 models6 :=
    ⟨tags292_6, tagsOK292_6, tagLabelsOK292_6⟩

theorem value292_0 : b0 host292 = -9307214944128000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host292 tagSource292_4 tagSource292_5 tagSource292_6).symm.trans valueTagged292_0

private theorem fastScore292_1 : Erdos23Certificate103R1H8.footprintUpperScore host292 = 666672758784000000000000 := by decide +kernel
theorem value292_1 : b1 host292 = 666672758784000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host292).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host292).trans fastScore292_1)

theorem value292_2 : b2 host292 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host292 tagSource292_4 tagSource292_5 tagSource292_6).symm.trans valueTagged292_2

theorem value292_3 : b3 host292 = 2152799203727660680080000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host292 tagSource292_4 tagSource292_5 tagSource292_6).symm.trans valueTagged292_3

private theorem fastScore292_4 : Erdos23Certificate103R1H8.markedEmptyScore host292 = -1408598387712000000000000 := by decide +kernel
theorem value292_4 : b4 host292 = -1408598387712000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host292).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host292).trans fastScore292_4)

theorem value292_5 : b5 host292 = -4621666465700435176416000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host292 tagSource292_4 tagSource292_5 tagSource292_6).symm.trans valueTagged292_5

theorem value292_6 : b6 host292 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host292 tagSource292_4 tagSource292_5 tagSource292_6).symm.trans valueTagged292_6

theorem value292_7 : b7 host292 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host292 tagSource292_4 tagSource292_5 tagSource292_6).symm.trans valueTagged292_7

theorem value292_8 : b8 host292 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host292 tagSource292_4 tagSource292_5 tagSource292_6).symm.trans valueTagged292_8

theorem value292_9 : b9 host292 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host292 tagSource292_4 tagSource292_5 tagSource292_6).symm.trans valueTagged292_9

theorem value292_10 : b10 host292 = 5505094416795674625849600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host292 tagSource292_4 tagSource292_5 tagSource292_6).symm.trans valueTagged292_10

theorem value292_11 : b11 host292 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host292 tagSource292_4 tagSource292_5 tagSource292_6).symm.trans valueTagged292_11

theorem value292_12 : b12 host292 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host292 tagSource292_4 tagSource292_5 tagSource292_6).symm.trans valueTagged292_12

theorem value292_13 : b13 host292 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host292 tagSource292_4 tagSource292_5 tagSource292_6).symm.trans valueTagged292_13

theorem value292_14 : b14 host292 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host292 tagSource292_4 tagSource292_5 tagSource292_6).symm.trans valueTagged292_14

theorem value292_15 : b15 host292 = -21208647197005877142057600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host292 tagSource292_4 tagSource292_5 tagSource292_6).symm.trans valueTagged292_15

theorem value292_16 : b16 host292 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host292 tagSource292_4 tagSource292_5 tagSource292_6).symm.trans valueTagged292_16

theorem value292_17 : b17 host292 = -1131067875332844253347840 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host292 tagSource292_4 tagSource292_5 tagSource292_6).symm.trans valueTagged292_17

theorem value292_18 : b18 host292 = 21800482528906051483449600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host292 tagSource292_4 tagSource292_5 tagSource292_6).symm.trans valueTagged292_18

theorem value292_19 : b19 host292 = 7493866711466008407592320 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host292 tagSource292_4 tagSource292_5 tagSource292_6).symm.trans valueTagged292_19

end Erdos23Certificate103R1H8Core
