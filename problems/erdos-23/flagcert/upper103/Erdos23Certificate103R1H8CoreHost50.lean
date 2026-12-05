import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged50

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource50_4 : Erdos23Certificate103R1H8.RootTagSource host50 4 models4 :=
    ⟨tags50_4, tagsOK50_4, tagLabelsOK50_4⟩

private def tagSource50_5 : Erdos23Certificate103R1H8.RootTagSource host50 5 models5 :=
    ⟨tags50_5, tagsOK50_5, tagLabelsOK50_5⟩

private def tagSource50_6 : Erdos23Certificate103R1H8.RootTagSource host50 6 models6 :=
    ⟨tags50_6, tagsOK50_6, tagLabelsOK50_6⟩

theorem value50_0 : b0 host50 = -8556502688409600000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host50 tagSource50_4 tagSource50_5 tagSource50_6).symm.trans valueTagged50_0

private theorem fastScore50_1 : Erdos23Certificate103R1H8.footprintUpperScore host50 = -387242262528000000000000 := by decide +kernel
theorem value50_1 : b1 host50 = -387242262528000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host50).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host50).trans fastScore50_1)

theorem value50_2 : b2 host50 = 2910015351072000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host50 tagSource50_4 tagSource50_5 tagSource50_6).symm.trans valueTagged50_2

theorem value50_3 : b3 host50 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host50 tagSource50_4 tagSource50_5 tagSource50_6).symm.trans valueTagged50_3

private theorem fastScore50_4 : Erdos23Certificate103R1H8.markedEmptyScore host50 = -1416395259936000000000000 := by decide +kernel
theorem value50_4 : b4 host50 = -1416395259936000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host50).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host50).trans fastScore50_4)

theorem value50_5 : b5 host50 = -10548379997738768892528000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host50 tagSource50_4 tagSource50_5 tagSource50_6).symm.trans valueTagged50_5

theorem value50_6 : b6 host50 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host50 tagSource50_4 tagSource50_5 tagSource50_6).symm.trans valueTagged50_6

theorem value50_7 : b7 host50 = 574337208207625003008000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host50 tagSource50_4 tagSource50_5 tagSource50_6).symm.trans valueTagged50_7

theorem value50_8 : b8 host50 = 3819873745982981213136000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host50 tagSource50_4 tagSource50_5 tagSource50_6).symm.trans valueTagged50_8

theorem value50_9 : b9 host50 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host50 tagSource50_4 tagSource50_5 tagSource50_6).symm.trans valueTagged50_9

theorem value50_10 : b10 host50 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host50 tagSource50_4 tagSource50_5 tagSource50_6).symm.trans valueTagged50_10

theorem value50_11 : b11 host50 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host50 tagSource50_4 tagSource50_5 tagSource50_6).symm.trans valueTagged50_11

theorem value50_12 : b12 host50 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host50 tagSource50_4 tagSource50_5 tagSource50_6).symm.trans valueTagged50_12

theorem value50_13 : b13 host50 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host50 tagSource50_4 tagSource50_5 tagSource50_6).symm.trans valueTagged50_13

theorem value50_14 : b14 host50 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host50 tagSource50_4 tagSource50_5 tagSource50_6).symm.trans valueTagged50_14

theorem value50_15 : b15 host50 = -714973445384368558291200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host50 tagSource50_4 tagSource50_5 tagSource50_6).symm.trans valueTagged50_15

theorem value50_16 : b16 host50 = 5632796362822675306905600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host50 tagSource50_4 tagSource50_5 tagSource50_6).symm.trans valueTagged50_16

theorem value50_17 : b17 host50 = -47865038622688549516800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host50 tagSource50_4 tagSource50_5 tagSource50_6).symm.trans valueTagged50_17

theorem value50_18 : b18 host50 = 3416138482668009836256000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host50 tagSource50_4 tagSource50_5 tagSource50_6).symm.trans valueTagged50_18

theorem value50_19 : b19 host50 = 5260085506811176453501440 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host50 tagSource50_4 tagSource50_5 tagSource50_6).symm.trans valueTagged50_19

end Erdos23Certificate103R1H8Core
