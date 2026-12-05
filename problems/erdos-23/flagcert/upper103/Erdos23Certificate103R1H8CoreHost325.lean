import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged325

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource325_4 : Erdos23Certificate103R1H8.RootTagSource host325 4 models4 :=
    ⟨tags325_4, tagsOK325_4, tagLabelsOK325_4⟩

private def tagSource325_5 : Erdos23Certificate103R1H8.RootTagSource host325 5 models5 :=
    ⟨tags325_5, tagsOK325_5, tagLabelsOK325_5⟩

private def tagSource325_6 : Erdos23Certificate103R1H8.RootTagSource host325 6 models6 :=
    ⟨tags325_6, tagsOK325_6, tagLabelsOK325_6⟩

theorem value325_0 : b0 host325 = 2724902468812800000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host325 tagSource325_4 tagSource325_5 tagSource325_6).symm.trans valueTagged325_0

private theorem fastScore325_1 : Erdos23Certificate103R1H8.footprintUpperScore host325 = -1025311899648000000000000 := by decide +kernel
theorem value325_1 : b1 host325 = -1025311899648000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host325).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host325).trans fastScore325_1)

theorem value325_2 : b2 host325 = 1288552152384000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host325 tagSource325_4 tagSource325_5 tagSource325_6).symm.trans valueTagged325_2

theorem value325_3 : b3 host325 = 6848187102282188789445120 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host325 tagSource325_4 tagSource325_5 tagSource325_6).symm.trans valueTagged325_3

private theorem fastScore325_4 : Erdos23Certificate103R1H8.markedEmptyScore host325 = -1424192132160000000000000 := by decide +kernel
theorem value325_4 : b4 host325 = -1424192132160000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host325).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host325).trans fastScore325_4)

theorem value325_5 : b5 host325 = -21552048084286121652979200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host325 tagSource325_4 tagSource325_5 tagSource325_6).symm.trans valueTagged325_5

theorem value325_6 : b6 host325 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host325 tagSource325_4 tagSource325_5 tagSource325_6).symm.trans valueTagged325_6

theorem value325_7 : b7 host325 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host325 tagSource325_4 tagSource325_5 tagSource325_6).symm.trans valueTagged325_7

theorem value325_8 : b8 host325 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host325 tagSource325_4 tagSource325_5 tagSource325_6).symm.trans valueTagged325_8

theorem value325_9 : b9 host325 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host325 tagSource325_4 tagSource325_5 tagSource325_6).symm.trans valueTagged325_9

theorem value325_10 : b10 host325 = -28058107925227944863923200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host325 tagSource325_4 tagSource325_5 tagSource325_6).symm.trans valueTagged325_10

theorem value325_11 : b11 host325 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host325 tagSource325_4 tagSource325_5 tagSource325_6).symm.trans valueTagged325_11

theorem value325_12 : b12 host325 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host325 tagSource325_4 tagSource325_5 tagSource325_6).symm.trans valueTagged325_12

theorem value325_13 : b13 host325 = 1865658974400000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host325 tagSource325_4 tagSource325_5 tagSource325_6).symm.trans valueTagged325_13

theorem value325_14 : b14 host325 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host325 tagSource325_4 tagSource325_5 tagSource325_6).symm.trans valueTagged325_14

theorem value325_15 : b15 host325 = 22591128951781895261836800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host325 tagSource325_4 tagSource325_5 tagSource325_6).symm.trans valueTagged325_15

theorem value325_16 : b16 host325 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host325 tagSource325_4 tagSource325_5 tagSource325_6).symm.trans valueTagged325_16

theorem value325_17 : b17 host325 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host325 tagSource325_4 tagSource325_5 tagSource325_6).symm.trans valueTagged325_17

theorem value325_18 : b18 host325 = 8798391074539349093088000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host325 tagSource325_4 tagSource325_5 tagSource325_6).symm.trans valueTagged325_18

theorem value325_19 : b19 host325 = 7884652634947683453096960 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host325 tagSource325_4 tagSource325_5 tagSource325_6).symm.trans valueTagged325_19

end Erdos23Certificate103R1H8Core
