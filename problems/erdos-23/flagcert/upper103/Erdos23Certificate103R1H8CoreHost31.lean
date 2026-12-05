import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged31

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource31_4 : Erdos23Certificate103R1H8.RootTagSource host31 4 models4 :=
    ⟨tags31_4, tagsOK31_4, tagLabelsOK31_4⟩

private def tagSource31_5 : Erdos23Certificate103R1H8.RootTagSource host31 5 models5 :=
    ⟨tags31_5, tagsOK31_5, tagLabelsOK31_5⟩

private def tagSource31_6 : Erdos23Certificate103R1H8.RootTagSource host31 6 models6 :=
    ⟨tags31_6, tagsOK31_6, tagLabelsOK31_6⟩

theorem value31_0 : b0 host31 = -31043944021248000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host31 tagSource31_4 tagSource31_5 tagSource31_6).symm.trans valueTagged31_0

private theorem fastScore31_1 : Erdos23Certificate103R1H8.footprintUpperScore host31 = 5320180629504000000000000 := by decide +kernel
theorem value31_1 : b1 host31 = 5320180629504000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host31).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host31).trans fastScore31_1)

theorem value31_2 : b2 host31 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host31 tagSource31_4 tagSource31_5 tagSource31_6).symm.trans valueTagged31_2

theorem value31_3 : b3 host31 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host31 tagSource31_4 tagSource31_5 tagSource31_6).symm.trans valueTagged31_3

private theorem fastScore31_4 : Erdos23Certificate103R1H8.markedEmptyScore host31 = 475398046656000000000000 := by decide +kernel
theorem value31_4 : b4 host31 = 475398046656000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host31).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host31).trans fastScore31_4)

theorem value31_5 : b5 host31 = 4712830658291143967385600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host31 tagSource31_4 tagSource31_5 tagSource31_6).symm.trans valueTagged31_5

theorem value31_6 : b6 host31 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host31 tagSource31_4 tagSource31_5 tagSource31_6).symm.trans valueTagged31_6

theorem value31_7 : b7 host31 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host31 tagSource31_4 tagSource31_5 tagSource31_6).symm.trans valueTagged31_7

theorem value31_8 : b8 host31 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host31 tagSource31_4 tagSource31_5 tagSource31_6).symm.trans valueTagged31_8

theorem value31_9 : b9 host31 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host31 tagSource31_4 tagSource31_5 tagSource31_6).symm.trans valueTagged31_9

theorem value31_10 : b10 host31 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host31 tagSource31_4 tagSource31_5 tagSource31_6).symm.trans valueTagged31_10

theorem value31_11 : b11 host31 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host31 tagSource31_4 tagSource31_5 tagSource31_6).symm.trans valueTagged31_11

theorem value31_12 : b12 host31 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host31 tagSource31_4 tagSource31_5 tagSource31_6).symm.trans valueTagged31_12

theorem value31_13 : b13 host31 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host31 tagSource31_4 tagSource31_5 tagSource31_6).symm.trans valueTagged31_13

theorem value31_14 : b14 host31 = 5565118685247513421804800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host31 tagSource31_4 tagSource31_5 tagSource31_6).symm.trans valueTagged31_14

theorem value31_15 : b15 host31 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host31 tagSource31_4 tagSource31_5 tagSource31_6).symm.trans valueTagged31_15

theorem value31_16 : b16 host31 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host31 tagSource31_4 tagSource31_5 tagSource31_6).symm.trans valueTagged31_16

theorem value31_17 : b17 host31 = 2969053172748716165038080 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host31 tagSource31_4 tagSource31_5 tagSource31_6).symm.trans valueTagged31_17

theorem value31_18 : b18 host31 = 6454701523207826681673600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host31 tagSource31_4 tagSource31_5 tagSource31_6).symm.trans valueTagged31_18

theorem value31_19 : b19 host31 = 5488469415279183999052800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host31 tagSource31_4 tagSource31_5 tagSource31_6).symm.trans valueTagged31_19

end Erdos23Certificate103R1H8Core
