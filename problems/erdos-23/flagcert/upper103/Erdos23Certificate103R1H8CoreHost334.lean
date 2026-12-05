import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged334

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource334_4 : Erdos23Certificate103R1H8.RootTagSource host334 4 models4 :=
    ⟨tags334_4, tagsOK334_4, tagLabelsOK334_4⟩

private def tagSource334_5 : Erdos23Certificate103R1H8.RootTagSource host334 5 models5 :=
    ⟨tags334_5, tagsOK334_5, tagLabelsOK334_5⟩

private def tagSource334_6 : Erdos23Certificate103R1H8.RootTagSource host334 6 models6 :=
    ⟨tags334_6, tagsOK334_6, tagLabelsOK334_6⟩

theorem value334_0 : b0 host334 = -871658396467200000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host334 tagSource334_4 tagSource334_5 tagSource334_6).symm.trans valueTagged334_0

private theorem fastScore334_1 : Erdos23Certificate103R1H8.footprintUpperScore host334 = -2301451173888000000000000 := by decide +kernel
theorem value334_1 : b1 host334 = -2301451173888000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host334).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host334).trans fastScore334_1)

theorem value334_2 : b2 host334 = -3830028287040000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host334 tagSource334_4 tagSource334_5 tagSource334_6).symm.trans valueTagged334_2

theorem value334_3 : b3 host334 = 5776421739415732481243520 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host334 tagSource334_4 tagSource334_5 tagSource334_6).symm.trans valueTagged334_3

private theorem fastScore334_4 : Erdos23Certificate103R1H8.markedEmptyScore host334 = -1439785876608000000000000 := by decide +kernel
theorem value334_4 : b4 host334 = -1439785876608000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host334).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host334).trans fastScore334_4)

theorem value334_5 : b5 host334 = -1324422128788957357920000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host334 tagSource334_4 tagSource334_5 tagSource334_6).symm.trans valueTagged334_5

theorem value334_6 : b6 host334 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host334 tagSource334_4 tagSource334_5 tagSource334_6).symm.trans valueTagged334_6

theorem value334_7 : b7 host334 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host334 tagSource334_4 tagSource334_5 tagSource334_6).symm.trans valueTagged334_7

theorem value334_8 : b8 host334 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host334 tagSource334_4 tagSource334_5 tagSource334_6).symm.trans valueTagged334_8

theorem value334_9 : b9 host334 = 444894875136000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host334 tagSource334_4 tagSource334_5 tagSource334_6).symm.trans valueTagged334_9

theorem value334_10 : b10 host334 = 7491312767232000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host334 tagSource334_4 tagSource334_5 tagSource334_6).symm.trans valueTagged334_10

theorem value334_11 : b11 host334 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host334 tagSource334_4 tagSource334_5 tagSource334_6).symm.trans valueTagged334_11

theorem value334_12 : b12 host334 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host334 tagSource334_4 tagSource334_5 tagSource334_6).symm.trans valueTagged334_12

theorem value334_13 : b13 host334 = -4488709213913058140198400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host334 tagSource334_4 tagSource334_5 tagSource334_6).symm.trans valueTagged334_13

theorem value334_14 : b14 host334 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host334 tagSource334_4 tagSource334_5 tagSource334_6).symm.trans valueTagged334_14

theorem value334_15 : b15 host334 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host334 tagSource334_4 tagSource334_5 tagSource334_6).symm.trans valueTagged334_15

theorem value334_16 : b16 host334 = 1112044514342400000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host334 tagSource334_4 tagSource334_5 tagSource334_6).symm.trans valueTagged334_16

theorem value334_17 : b17 host334 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host334 tagSource334_4 tagSource334_5 tagSource334_6).symm.trans valueTagged334_17

theorem value334_18 : b18 host334 = 403751705380103001600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host334 tagSource334_4 tagSource334_5 tagSource334_6).symm.trans valueTagged334_18

theorem value334_19 : b19 host334 = -627336812631756893568000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host334 tagSource334_4 tagSource334_5 tagSource334_6).symm.trans valueTagged334_19

end Erdos23Certificate103R1H8Core
