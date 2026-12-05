import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged29

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource29_4 : Erdos23Certificate103R1H8.RootTagSource host29 4 models4 :=
    ⟨tags29_4, tagsOK29_4, tagLabelsOK29_4⟩

private def tagSource29_5 : Erdos23Certificate103R1H8.RootTagSource host29 5 models5 :=
    ⟨tags29_5, tagsOK29_5, tagLabelsOK29_5⟩

private def tagSource29_6 : Erdos23Certificate103R1H8.RootTagSource host29 6 models6 :=
    ⟨tags29_6, tagsOK29_6, tagLabelsOK29_6⟩

theorem value29_0 : b0 host29 = -36401321739571200000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host29 tagSource29_4 tagSource29_5 tagSource29_6).symm.trans valueTagged29_0

private theorem fastScore29_1 : Erdos23Certificate103R1H8.footprintUpperScore host29 = 2534676627456000000000000 := by decide +kernel
theorem value29_1 : b1 host29 = 2534676627456000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host29).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host29).trans fastScore29_1)

theorem value29_2 : b2 host29 = 239905189632000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host29 tagSource29_4 tagSource29_5 tagSource29_6).symm.trans valueTagged29_2

theorem value29_3 : b3 host29 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host29 tagSource29_4 tagSource29_5 tagSource29_6).symm.trans valueTagged29_3

private theorem fastScore29_4 : Erdos23Certificate103R1H8.markedEmptyScore host29 = -688371781440000000000000 := by decide +kernel
theorem value29_4 : b4 host29 = -688371781440000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host29).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host29).trans fastScore29_4)

theorem value29_5 : b5 host29 = 12303216314871322052160000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host29 tagSource29_4 tagSource29_5 tagSource29_6).symm.trans valueTagged29_5

theorem value29_6 : b6 host29 = 4665436220798524911283200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host29 tagSource29_4 tagSource29_5 tagSource29_6).symm.trans valueTagged29_6

theorem value29_7 : b7 host29 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host29 tagSource29_4 tagSource29_5 tagSource29_6).symm.trans valueTagged29_7

theorem value29_8 : b8 host29 = 1882852288500452147020800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host29 tagSource29_4 tagSource29_5 tagSource29_6).symm.trans valueTagged29_8

theorem value29_9 : b9 host29 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host29 tagSource29_4 tagSource29_5 tagSource29_6).symm.trans valueTagged29_9

theorem value29_10 : b10 host29 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host29 tagSource29_4 tagSource29_5 tagSource29_6).symm.trans valueTagged29_10

theorem value29_11 : b11 host29 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host29 tagSource29_4 tagSource29_5 tagSource29_6).symm.trans valueTagged29_11

theorem value29_12 : b12 host29 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host29 tagSource29_4 tagSource29_5 tagSource29_6).symm.trans valueTagged29_12

theorem value29_13 : b13 host29 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host29 tagSource29_4 tagSource29_5 tagSource29_6).symm.trans valueTagged29_13

theorem value29_14 : b14 host29 = -2526057704593677898406400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host29 tagSource29_4 tagSource29_5 tagSource29_6).symm.trans valueTagged29_14

theorem value29_15 : b15 host29 = 14296683917285900321702400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host29 tagSource29_4 tagSource29_5 tagSource29_6).symm.trans valueTagged29_15

theorem value29_16 : b16 host29 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host29 tagSource29_4 tagSource29_5 tagSource29_6).symm.trans valueTagged29_16

theorem value29_17 : b17 host29 = 235639140694342552780800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host29 tagSource29_4 tagSource29_5 tagSource29_6).symm.trans valueTagged29_17

theorem value29_18 : b18 host29 = 3399285564512775744336000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host29 tagSource29_4 tagSource29_5 tagSource29_6).symm.trans valueTagged29_18

theorem value29_19 : b19 host29 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host29 tagSource29_4 tagSource29_5 tagSource29_6).symm.trans valueTagged29_19

end Erdos23Certificate103R1H8Core
