import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged37

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource37_4 : Erdos23Certificate103R1H8.RootTagSource host37 4 models4 :=
    ⟨tags37_4, tagsOK37_4, tagLabelsOK37_4⟩

private def tagSource37_5 : Erdos23Certificate103R1H8.RootTagSource host37 5 models5 :=
    ⟨tags37_5, tagsOK37_5, tagLabelsOK37_5⟩

private def tagSource37_6 : Erdos23Certificate103R1H8.RootTagSource host37 6 models6 :=
    ⟨tags37_6, tagsOK37_6, tagLabelsOK37_6⟩

theorem value37_0 : b0 host37 = -5424884473420800000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host37 tagSource37_4 tagSource37_5 tagSource37_6).symm.trans valueTagged37_0

private theorem fastScore37_1 : Erdos23Certificate103R1H8.footprintUpperScore host37 = -1036313100288000000000000 := by decide +kernel
theorem value37_1 : b1 host37 = -1036313100288000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host37).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host37).trans fastScore37_1)

theorem value37_2 : b2 host37 = 3310450806240000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host37 tagSource37_4 tagSource37_5 tagSource37_6).symm.trans valueTagged37_2

theorem value37_3 : b3 host37 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host37 tagSource37_4 tagSource37_5 tagSource37_6).symm.trans valueTagged37_3

private theorem fastScore37_4 : Erdos23Certificate103R1H8.markedEmptyScore host37 = -1892794310496000000000000 := by decide +kernel
theorem value37_4 : b4 host37 = -1892794310496000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host37).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host37).trans fastScore37_4)

theorem value37_5 : b5 host37 = 2507972681924748919612800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host37 tagSource37_4 tagSource37_5 tagSource37_6).symm.trans valueTagged37_5

theorem value37_6 : b6 host37 = 10462974333382326884544000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host37 tagSource37_4 tagSource37_5 tagSource37_6).symm.trans valueTagged37_6

theorem value37_7 : b7 host37 = -4417203249123282453312000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host37 tagSource37_4 tagSource37_5 tagSource37_6).symm.trans valueTagged37_7

theorem value37_8 : b8 host37 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host37 tagSource37_4 tagSource37_5 tagSource37_6).symm.trans valueTagged37_8

theorem value37_9 : b9 host37 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host37 tagSource37_4 tagSource37_5 tagSource37_6).symm.trans valueTagged37_9

theorem value37_10 : b10 host37 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host37 tagSource37_4 tagSource37_5 tagSource37_6).symm.trans valueTagged37_10

theorem value37_11 : b11 host37 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host37 tagSource37_4 tagSource37_5 tagSource37_6).symm.trans valueTagged37_11

theorem value37_12 : b12 host37 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host37 tagSource37_4 tagSource37_5 tagSource37_6).symm.trans valueTagged37_12

theorem value37_13 : b13 host37 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host37 tagSource37_4 tagSource37_5 tagSource37_6).symm.trans valueTagged37_13

theorem value37_14 : b14 host37 = -4987373598071354450736000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host37 tagSource37_4 tagSource37_5 tagSource37_6).symm.trans valueTagged37_14

theorem value37_15 : b15 host37 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host37 tagSource37_4 tagSource37_5 tagSource37_6).symm.trans valueTagged37_15

theorem value37_16 : b16 host37 = -840750955776000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host37 tagSource37_4 tagSource37_5 tagSource37_6).symm.trans valueTagged37_16

theorem value37_17 : b17 host37 = 132412203092897132062080 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host37 tagSource37_4 tagSource37_5 tagSource37_6).symm.trans valueTagged37_17

theorem value37_18 : b18 host37 = 704861274353336841945600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host37 tagSource37_4 tagSource37_5 tagSource37_6).symm.trans valueTagged37_18

theorem value37_19 : b19 host37 = 1422410300974520060807040 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host37 tagSource37_4 tagSource37_5 tagSource37_6).symm.trans valueTagged37_19

end Erdos23Certificate103R1H8Core
