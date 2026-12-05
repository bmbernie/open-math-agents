import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged53

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource53_4 : Erdos23Certificate103R1H8.RootTagSource host53 4 models4 :=
    ⟨tags53_4, tagsOK53_4, tagLabelsOK53_4⟩

private def tagSource53_5 : Erdos23Certificate103R1H8.RootTagSource host53 5 models5 :=
    ⟨tags53_5, tagsOK53_5, tagLabelsOK53_5⟩

private def tagSource53_6 : Erdos23Certificate103R1H8.RootTagSource host53 6 models6 :=
    ⟨tags53_6, tagsOK53_6, tagLabelsOK53_6⟩

theorem value53_0 : b0 host53 = -24420006002534400000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host53 tagSource53_4 tagSource53_5 tagSource53_6).symm.trans valueTagged53_0

private theorem fastScore53_1 : Erdos23Certificate103R1H8.footprintUpperScore host53 = -61606723584000000000000 := by decide +kernel
theorem value53_1 : b1 host53 = -61606723584000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host53).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host53).trans fastScore53_1)

theorem value53_2 : b2 host53 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host53 tagSource53_4 tagSource53_5 tagSource53_6).symm.trans valueTagged53_2

theorem value53_3 : b3 host53 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host53 tagSource53_4 tagSource53_5 tagSource53_6).symm.trans valueTagged53_3

private theorem fastScore53_4 : Erdos23Certificate103R1H8.markedEmptyScore host53 = 2342132396736000000000000 := by decide +kernel
theorem value53_4 : b4 host53 = 2342132396736000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host53).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host53).trans fastScore53_4)

theorem value53_5 : b5 host53 = 4620927159003751244505600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host53 tagSource53_4 tagSource53_5 tagSource53_6).symm.trans valueTagged53_5

theorem value53_6 : b6 host53 = 2759986813197168872985600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host53 tagSource53_4 tagSource53_5 tagSource53_6).symm.trans valueTagged53_6

theorem value53_7 : b7 host53 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host53 tagSource53_4 tagSource53_5 tagSource53_6).symm.trans valueTagged53_7

theorem value53_8 : b8 host53 = -476020057490293645728000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host53 tagSource53_4 tagSource53_5 tagSource53_6).symm.trans valueTagged53_8

theorem value53_9 : b9 host53 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host53 tagSource53_4 tagSource53_5 tagSource53_6).symm.trans valueTagged53_9

theorem value53_10 : b10 host53 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host53 tagSource53_4 tagSource53_5 tagSource53_6).symm.trans valueTagged53_10

theorem value53_11 : b11 host53 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host53 tagSource53_4 tagSource53_5 tagSource53_6).symm.trans valueTagged53_11

theorem value53_12 : b12 host53 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host53 tagSource53_4 tagSource53_5 tagSource53_6).symm.trans valueTagged53_12

theorem value53_13 : b13 host53 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host53 tagSource53_4 tagSource53_5 tagSource53_6).symm.trans valueTagged53_13

theorem value53_14 : b14 host53 = 7442406271053597750182400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host53 tagSource53_4 tagSource53_5 tagSource53_6).symm.trans valueTagged53_14

theorem value53_15 : b15 host53 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host53 tagSource53_4 tagSource53_5 tagSource53_6).symm.trans valueTagged53_15

theorem value53_16 : b16 host53 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host53 tagSource53_4 tagSource53_5 tagSource53_6).symm.trans valueTagged53_16

theorem value53_17 : b17 host53 = 141434391078112120942080 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host53 tagSource53_4 tagSource53_5 tagSource53_6).symm.trans valueTagged53_17

theorem value53_18 : b18 host53 = 722351268894208550918400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host53 tagSource53_4 tagSource53_5 tagSource53_6).symm.trans valueTagged53_18

theorem value53_19 : b19 host53 = 6870134350876959432192000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host53 tagSource53_4 tagSource53_5 tagSource53_6).symm.trans valueTagged53_19

end Erdos23Certificate103R1H8Core
