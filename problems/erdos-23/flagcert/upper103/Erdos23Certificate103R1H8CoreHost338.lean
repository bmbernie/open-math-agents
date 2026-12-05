import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged338

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource338_4 : Erdos23Certificate103R1H8.RootTagSource host338 4 models4 :=
    ⟨tags338_4, tagsOK338_4, tagLabelsOK338_4⟩

private def tagSource338_5 : Erdos23Certificate103R1H8.RootTagSource host338 5 models5 :=
    ⟨tags338_5, tagsOK338_5, tagLabelsOK338_5⟩

private def tagSource338_6 : Erdos23Certificate103R1H8.RootTagSource host338 6 models6 :=
    ⟨tags338_6, tagsOK338_6, tagLabelsOK338_6⟩

theorem value338_0 : b0 host338 = -2665689615360000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host338 tagSource338_4 tagSource338_5 tagSource338_6).symm.trans valueTagged338_0

private theorem fastScore338_1 : Erdos23Certificate103R1H8.footprintUpperScore host338 = -2939520811008000000000000 := by decide +kernel
theorem value338_1 : b1 host338 = -2939520811008000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host338).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host338).trans fastScore338_1)

theorem value338_2 : b2 host338 = -8342929834560000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host338 tagSource338_4 tagSource338_5 tagSource338_6).symm.trans valueTagged338_2

theorem value338_3 : b3 host338 = 13279708686059591627140800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host338 tagSource338_4 tagSource338_5 tagSource338_6).symm.trans valueTagged338_3

private theorem fastScore338_4 : Erdos23Certificate103R1H8.markedEmptyScore host338 = -1447582748832000000000000 := by decide +kernel
theorem value338_4 : b4 host338 = -1447582748832000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host338).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host338).trans fastScore338_4)

theorem value338_5 : b5 host338 = -4844065318331054729328000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host338 tagSource338_4 tagSource338_5 tagSource338_6).symm.trans valueTagged338_5

theorem value338_6 : b6 host338 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host338 tagSource338_4 tagSource338_5 tagSource338_6).symm.trans valueTagged338_6

theorem value338_7 : b7 host338 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host338 tagSource338_4 tagSource338_5 tagSource338_6).symm.trans valueTagged338_7

theorem value338_8 : b8 host338 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host338 tagSource338_4 tagSource338_5 tagSource338_6).symm.trans valueTagged338_8

theorem value338_9 : b9 host338 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host338 tagSource338_4 tagSource338_5 tagSource338_6).symm.trans valueTagged338_9

theorem value338_10 : b10 host338 = 11129529035520000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host338 tagSource338_4 tagSource338_5 tagSource338_6).symm.trans valueTagged338_10

theorem value338_11 : b11 host338 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host338 tagSource338_4 tagSource338_5 tagSource338_6).symm.trans valueTagged338_11

theorem value338_12 : b12 host338 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host338 tagSource338_4 tagSource338_5 tagSource338_6).symm.trans valueTagged338_12

theorem value338_13 : b13 host338 = 1452257985076626197088000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host338 tagSource338_4 tagSource338_5 tagSource338_6).symm.trans valueTagged338_13

theorem value338_14 : b14 host338 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host338 tagSource338_4 tagSource338_5 tagSource338_6).symm.trans valueTagged338_14

theorem value338_15 : b15 host338 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host338 tagSource338_4 tagSource338_5 tagSource338_6).symm.trans valueTagged338_15

theorem value338_16 : b16 host338 = -5017413649248000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host338 tagSource338_4 tagSource338_5 tagSource338_6).symm.trans valueTagged338_16

theorem value338_17 : b17 host338 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host338 tagSource338_4 tagSource338_5 tagSource338_6).symm.trans valueTagged338_17

theorem value338_18 : b18 host338 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host338 tagSource338_4 tagSource338_5 tagSource338_6).symm.trans valueTagged338_18

theorem value338_19 : b19 host338 = -662503633065314622451200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host338 tagSource338_4 tagSource338_5 tagSource338_6).symm.trans valueTagged338_19

end Erdos23Certificate103R1H8Core
