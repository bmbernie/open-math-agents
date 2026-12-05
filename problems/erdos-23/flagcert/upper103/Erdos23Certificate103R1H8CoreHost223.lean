import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged223

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource223_4 : Erdos23Certificate103R1H8.RootTagSource host223 4 models4 :=
    ⟨tags223_4, tagsOK223_4, tagLabelsOK223_4⟩

private def tagSource223_5 : Erdos23Certificate103R1H8.RootTagSource host223 5 models5 :=
    ⟨tags223_5, tagsOK223_5, tagLabelsOK223_5⟩

private def tagSource223_6 : Erdos23Certificate103R1H8.RootTagSource host223 6 models6 :=
    ⟨tags223_6, tagsOK223_6, tagLabelsOK223_6⟩

theorem value223_0 : b0 host223 = -8448362161459200000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host223 tagSource223_4 tagSource223_5 tagSource223_6).symm.trans valueTagged223_0

private theorem fastScore223_1 : Erdos23Certificate103R1H8.footprintUpperScore host223 = -387242262528000000000000 := by decide +kernel
theorem value223_1 : b1 host223 = -387242262528000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host223).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host223).trans fastScore223_1)

theorem value223_2 : b2 host223 = 251516439840000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host223 tagSource223_4 tagSource223_5 tagSource223_6).symm.trans valueTagged223_2

theorem value223_3 : b3 host223 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host223 tagSource223_4 tagSource223_5 tagSource223_6).symm.trans valueTagged223_3

private theorem fastScore223_4 : Erdos23Certificate103R1H8.markedEmptyScore host223 = -1416395259936000000000000 := by decide +kernel
theorem value223_4 : b4 host223 = -1416395259936000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host223).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host223).trans fastScore223_4)

theorem value223_5 : b5 host223 = -3715709631160266229996800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host223 tagSource223_4 tagSource223_5 tagSource223_6).symm.trans valueTagged223_5

theorem value223_6 : b6 host223 = 5635576484508407481446400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host223 tagSource223_4 tagSource223_5 tagSource223_6).symm.trans valueTagged223_6

theorem value223_7 : b7 host223 = 1261743534019799442028800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host223 tagSource223_4 tagSource223_5 tagSource223_6).symm.trans valueTagged223_7

theorem value223_8 : b8 host223 = 545918155993911067718400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host223 tagSource223_4 tagSource223_5 tagSource223_6).symm.trans valueTagged223_8

theorem value223_9 : b9 host223 = 265766681050055837740800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host223 tagSource223_4 tagSource223_5 tagSource223_6).symm.trans valueTagged223_9

theorem value223_10 : b10 host223 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host223 tagSource223_4 tagSource223_5 tagSource223_6).symm.trans valueTagged223_10

theorem value223_11 : b11 host223 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host223 tagSource223_4 tagSource223_5 tagSource223_6).symm.trans valueTagged223_11

theorem value223_12 : b12 host223 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host223 tagSource223_4 tagSource223_5 tagSource223_6).symm.trans valueTagged223_12

theorem value223_13 : b13 host223 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host223 tagSource223_4 tagSource223_5 tagSource223_6).symm.trans valueTagged223_13

theorem value223_14 : b14 host223 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host223 tagSource223_4 tagSource223_5 tagSource223_6).symm.trans valueTagged223_14

theorem value223_15 : b15 host223 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host223 tagSource223_4 tagSource223_5 tagSource223_6).symm.trans valueTagged223_15

theorem value223_16 : b16 host223 = 827177403839595217344000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host223 tagSource223_4 tagSource223_5 tagSource223_6).symm.trans valueTagged223_16

theorem value223_17 : b17 host223 = 705224253270287407714560 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host223 tagSource223_4 tagSource223_5 tagSource223_6).symm.trans valueTagged223_17

theorem value223_18 : b18 host223 = 1794683714982236203515840 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host223 tagSource223_4 tagSource223_5 tagSource223_6).symm.trans valueTagged223_18

theorem value223_19 : b19 host223 = 2621945436053949472005120 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host223 tagSource223_4 tagSource223_5 tagSource223_6).symm.trans valueTagged223_19

end Erdos23Certificate103R1H8Core
