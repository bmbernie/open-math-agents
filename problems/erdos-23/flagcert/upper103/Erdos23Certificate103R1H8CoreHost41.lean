import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged41

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource41_4 : Erdos23Certificate103R1H8.RootTagSource host41 4 models4 :=
    ⟨tags41_4, tagsOK41_4, tagLabelsOK41_4⟩

private def tagSource41_5 : Erdos23Certificate103R1H8.RootTagSource host41 5 models5 :=
    ⟨tags41_5, tagsOK41_5, tagLabelsOK41_5⟩

private def tagSource41_6 : Erdos23Certificate103R1H8.RootTagSource host41 6 models6 :=
    ⟨tags41_6, tagsOK41_6, tagLabelsOK41_6⟩

theorem value41_0 : b0 host41 = -19059005165760000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host41 tagSource41_4 tagSource41_5 tagSource41_6).symm.trans valueTagged41_0

private theorem fastScore41_1 : Erdos23Certificate103R1H8.footprintUpperScore host41 = 195821371392000000000000 := by decide +kernel
theorem value41_1 : b1 host41 = 195821371392000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host41).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host41).trans fastScore41_1)

theorem value41_2 : b2 host41 = 822416926752000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host41 tagSource41_4 tagSource41_5 tagSource41_6).symm.trans valueTagged41_2

theorem value41_3 : b3 host41 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host41 tagSource41_4 tagSource41_5 tagSource41_6).symm.trans valueTagged41_3

private theorem fastScore41_4 : Erdos23Certificate103R1H8.markedEmptyScore host41 = -1877200566048000000000000 := by decide +kernel
theorem value41_4 : b4 host41 = -1877200566048000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host41).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host41).trans fastScore41_4)

theorem value41_5 : b5 host41 = -2513218856537204419161600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host41 tagSource41_4 tagSource41_5 tagSource41_6).symm.trans valueTagged41_5

theorem value41_6 : b6 host41 = 20276837740766015265369600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host41 tagSource41_4 tagSource41_5 tagSource41_6).symm.trans valueTagged41_6

theorem value41_7 : b7 host41 = -1131750779841639432288000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host41 tagSource41_4 tagSource41_5 tagSource41_6).symm.trans valueTagged41_7

theorem value41_8 : b8 host41 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host41 tagSource41_4 tagSource41_5 tagSource41_6).symm.trans valueTagged41_8

theorem value41_9 : b9 host41 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host41 tagSource41_4 tagSource41_5 tagSource41_6).symm.trans valueTagged41_9

theorem value41_10 : b10 host41 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host41 tagSource41_4 tagSource41_5 tagSource41_6).symm.trans valueTagged41_10

theorem value41_11 : b11 host41 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host41 tagSource41_4 tagSource41_5 tagSource41_6).symm.trans valueTagged41_11

theorem value41_12 : b12 host41 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host41 tagSource41_4 tagSource41_5 tagSource41_6).symm.trans valueTagged41_12

theorem value41_13 : b13 host41 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host41 tagSource41_4 tagSource41_5 tagSource41_6).symm.trans valueTagged41_13

theorem value41_14 : b14 host41 = -4231679664932899455729600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host41 tagSource41_4 tagSource41_5 tagSource41_6).symm.trans valueTagged41_14

theorem value41_15 : b15 host41 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host41 tagSource41_4 tagSource41_5 tagSource41_6).symm.trans valueTagged41_15

theorem value41_16 : b16 host41 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host41 tagSource41_4 tagSource41_5 tagSource41_6).symm.trans valueTagged41_16

theorem value41_17 : b17 host41 = 58435241905635025572480 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host41 tagSource41_4 tagSource41_5 tagSource41_6).symm.trans valueTagged41_17

theorem value41_18 : b18 host41 = 1088430747565725598680000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host41 tagSource41_4 tagSource41_5 tagSource41_6).symm.trans valueTagged41_18

theorem value41_19 : b19 host41 = 6312752041555169192719680 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host41 tagSource41_4 tagSource41_5 tagSource41_6).symm.trans valueTagged41_19

end Erdos23Certificate103R1H8Core
