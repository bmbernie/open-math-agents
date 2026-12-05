import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged49

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource49_4 : Erdos23Certificate103R1H8.RootTagSource host49 4 models4 :=
    ⟨tags49_4, tagsOK49_4, tagLabelsOK49_4⟩

private def tagSource49_5 : Erdos23Certificate103R1H8.RootTagSource host49 5 models5 :=
    ⟨tags49_5, tagsOK49_5, tagLabelsOK49_5⟩

private def tagSource49_6 : Erdos23Certificate103R1H8.RootTagSource host49 6 models6 :=
    ⟨tags49_6, tagsOK49_6, tagLabelsOK49_6⟩

theorem value49_0 : b0 host49 = -14128849841932800000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host49 tagSource49_4 tagSource49_5 tagSource49_6).symm.trans valueTagged49_0

private theorem fastScore49_1 : Erdos23Certificate103R1H8.footprintUpperScore host49 = 292631937024000000000000 := by decide +kernel
theorem value49_1 : b1 host49 = 292631937024000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host49).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host49).trans fastScore49_1)

theorem value49_2 : b2 host49 = 925580110464000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host49 tagSource49_4 tagSource49_5 tagSource49_6).symm.trans valueTagged49_2

theorem value49_3 : b3 host49 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host49 tagSource49_4 tagSource49_5 tagSource49_6).symm.trans valueTagged49_3

private theorem fastScore49_4 : Erdos23Certificate103R1H8.markedEmptyScore host49 = -1056281956800000000000000 := by decide +kernel
theorem value49_4 : b4 host49 = -1056281956800000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host49).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host49).trans fastScore49_4)

theorem value49_5 : b5 host49 = 806283123238989793353600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host49 tagSource49_4 tagSource49_5 tagSource49_6).symm.trans valueTagged49_5

theorem value49_6 : b6 host49 = 8352129498940140510268800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host49 tagSource49_4 tagSource49_5 tagSource49_6).symm.trans valueTagged49_6

theorem value49_7 : b7 host49 = 8122559242281316546608000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host49 tagSource49_4 tagSource49_5 tagSource49_6).symm.trans valueTagged49_7

theorem value49_8 : b8 host49 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host49 tagSource49_4 tagSource49_5 tagSource49_6).symm.trans valueTagged49_8

theorem value49_9 : b9 host49 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host49 tagSource49_4 tagSource49_5 tagSource49_6).symm.trans valueTagged49_9

theorem value49_10 : b10 host49 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host49 tagSource49_4 tagSource49_5 tagSource49_6).symm.trans valueTagged49_10

theorem value49_11 : b11 host49 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host49 tagSource49_4 tagSource49_5 tagSource49_6).symm.trans valueTagged49_11

theorem value49_12 : b12 host49 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host49 tagSource49_4 tagSource49_5 tagSource49_6).symm.trans valueTagged49_12

theorem value49_13 : b13 host49 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host49 tagSource49_4 tagSource49_5 tagSource49_6).symm.trans valueTagged49_13

theorem value49_14 : b14 host49 = -2403419582782609517872800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host49 tagSource49_4 tagSource49_5 tagSource49_6).symm.trans valueTagged49_14

theorem value49_15 : b15 host49 = -4328606574673162626441600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host49 tagSource49_4 tagSource49_5 tagSource49_6).symm.trans valueTagged49_15

theorem value49_16 : b16 host49 = -2430722673977480347564800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host49 tagSource49_4 tagSource49_5 tagSource49_6).symm.trans valueTagged49_16

theorem value49_17 : b17 host49 = -361897886722795215769920 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host49 tagSource49_4 tagSource49_5 tagSource49_6).symm.trans valueTagged49_17

theorem value49_18 : b18 host49 = 3433256316265772550970080 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host49 tagSource49_4 tagSource49_5 tagSource49_6).symm.trans valueTagged49_18

theorem value49_19 : b19 host49 = 2719235244418440190837440 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host49 tagSource49_4 tagSource49_5 tagSource49_6).symm.trans valueTagged49_19

end Erdos23Certificate103R1H8Core
