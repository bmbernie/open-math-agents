import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged36

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource36_4 : Erdos23Certificate103R1H8.RootTagSource host36 4 models4 :=
    ⟨tags36_4, tagsOK36_4, tagLabelsOK36_4⟩

private def tagSource36_5 : Erdos23Certificate103R1H8.RootTagSource host36 5 models5 :=
    ⟨tags36_5, tagsOK36_5, tagLabelsOK36_5⟩

private def tagSource36_6 : Erdos23Certificate103R1H8.RootTagSource host36 6 models6 :=
    ⟨tags36_6, tagsOK36_6, tagLabelsOK36_6⟩

theorem value36_0 : b0 host36 = 8392127700096000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host36 tagSource36_4 tagSource36_5 tagSource36_6).symm.trans valueTagged36_0

private theorem fastScore36_1 : Erdos23Certificate103R1H8.footprintUpperScore host36 = -2268447571968000000000000 := by decide +kernel
theorem value36_1 : b1 host36 = -2268447571968000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host36).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host36).trans fastScore36_1)

theorem value36_2 : b2 host36 = 8031183346080000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host36 tagSource36_4 tagSource36_5 tagSource36_6).symm.trans valueTagged36_2

theorem value36_3 : b3 host36 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host36 tagSource36_4 tagSource36_5 tagSource36_6).symm.trans valueTagged36_3

private theorem fastScore36_4 : Erdos23Certificate103R1H8.markedEmptyScore host36 = -1908388054944000000000000 := by decide +kernel
theorem value36_4 : b4 host36 = -1908388054944000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host36).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host36).trans fastScore36_4)

theorem value36_5 : b5 host36 = 792295400033942250384000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host36 tagSource36_4 tagSource36_5 tagSource36_6).symm.trans valueTagged36_5

theorem value36_6 : b6 host36 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host36 tagSource36_4 tagSource36_5 tagSource36_6).symm.trans valueTagged36_6

theorem value36_7 : b7 host36 = -10706609649505414567680000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host36 tagSource36_4 tagSource36_5 tagSource36_6).symm.trans valueTagged36_7

theorem value36_8 : b8 host36 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host36 tagSource36_4 tagSource36_5 tagSource36_6).symm.trans valueTagged36_8

theorem value36_9 : b9 host36 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host36 tagSource36_4 tagSource36_5 tagSource36_6).symm.trans valueTagged36_9

theorem value36_10 : b10 host36 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host36 tagSource36_4 tagSource36_5 tagSource36_6).symm.trans valueTagged36_10

theorem value36_11 : b11 host36 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host36 tagSource36_4 tagSource36_5 tagSource36_6).symm.trans valueTagged36_11

theorem value36_12 : b12 host36 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host36 tagSource36_4 tagSource36_5 tagSource36_6).symm.trans valueTagged36_12

theorem value36_13 : b13 host36 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host36 tagSource36_4 tagSource36_5 tagSource36_6).symm.trans valueTagged36_13

theorem value36_14 : b14 host36 = -7092738272716319650176000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host36 tagSource36_4 tagSource36_5 tagSource36_6).symm.trans valueTagged36_14

theorem value36_15 : b15 host36 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host36 tagSource36_4 tagSource36_5 tagSource36_6).symm.trans valueTagged36_15

theorem value36_16 : b16 host36 = 399162990816000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host36 tagSource36_4 tagSource36_5 tagSource36_6).symm.trans valueTagged36_16

theorem value36_17 : b17 host36 = 4809916133125689314265600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host36 tagSource36_4 tagSource36_5 tagSource36_6).symm.trans valueTagged36_17

theorem value36_18 : b18 host36 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host36 tagSource36_4 tagSource36_5 tagSource36_6).symm.trans valueTagged36_18

theorem value36_19 : b19 host36 = -506808939474697851379200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host36 tagSource36_4 tagSource36_5 tagSource36_6).symm.trans valueTagged36_19

end Erdos23Certificate103R1H8Core
