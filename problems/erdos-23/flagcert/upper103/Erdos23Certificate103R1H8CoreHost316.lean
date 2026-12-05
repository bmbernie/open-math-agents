import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged316

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource316_4 : Erdos23Certificate103R1H8.RootTagSource host316 4 models4 :=
    ⟨tags316_4, tagsOK316_4, tagLabelsOK316_4⟩

private def tagSource316_5 : Erdos23Certificate103R1H8.RootTagSource host316 5 models5 :=
    ⟨tags316_5, tagsOK316_5, tagLabelsOK316_5⟩

private def tagSource316_6 : Erdos23Certificate103R1H8.RootTagSource host316 6 models6 :=
    ⟨tags316_6, tagsOK316_6, tagLabelsOK316_6⟩

theorem value316_0 : b0 host316 = 855461803968000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host316 tagSource316_4 tagSource316_5 tagSource316_6).symm.trans valueTagged316_0

private theorem fastScore316_1 : Erdos23Certificate103R1H8.footprintUpperScore host316 = -1025311899648000000000000 := by decide +kernel
theorem value316_1 : b1 host316 = -1025311899648000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host316).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host316).trans fastScore316_1)

theorem value316_2 : b2 host316 = 1707183151200000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host316 tagSource316_4 tagSource316_5 tagSource316_6).symm.trans valueTagged316_2

theorem value316_3 : b3 host316 = 1722939820342496660577120 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host316 tagSource316_4 tagSource316_5 tagSource316_6).symm.trans valueTagged316_3

private theorem fastScore316_4 : Erdos23Certificate103R1H8.markedEmptyScore host316 = -1424192132160000000000000 := by decide +kernel
theorem value316_4 : b4 host316 = -1424192132160000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host316).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host316).trans fastScore316_4)

theorem value316_5 : b5 host316 = -3926900496410044460784000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host316 tagSource316_4 tagSource316_5 tagSource316_6).symm.trans valueTagged316_5

theorem value316_6 : b6 host316 = 4234589592315882565075200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host316 tagSource316_4 tagSource316_5 tagSource316_6).symm.trans valueTagged316_6

theorem value316_7 : b7 host316 = -3592739222207724878323200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host316 tagSource316_4 tagSource316_5 tagSource316_6).symm.trans valueTagged316_7

theorem value316_8 : b8 host316 = 1461325781391334211347200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host316 tagSource316_4 tagSource316_5 tagSource316_6).symm.trans valueTagged316_8

theorem value316_9 : b9 host316 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host316 tagSource316_4 tagSource316_5 tagSource316_6).symm.trans valueTagged316_9

theorem value316_10 : b10 host316 = 422882616383048914387200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host316 tagSource316_4 tagSource316_5 tagSource316_6).symm.trans valueTagged316_10

theorem value316_11 : b11 host316 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host316 tagSource316_4 tagSource316_5 tagSource316_6).symm.trans valueTagged316_11

theorem value316_12 : b12 host316 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host316 tagSource316_4 tagSource316_5 tagSource316_6).symm.trans valueTagged316_12

theorem value316_13 : b13 host316 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host316 tagSource316_4 tagSource316_5 tagSource316_6).symm.trans valueTagged316_13

theorem value316_14 : b14 host316 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host316 tagSource316_4 tagSource316_5 tagSource316_6).symm.trans valueTagged316_14

theorem value316_15 : b15 host316 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host316 tagSource316_4 tagSource316_5 tagSource316_6).symm.trans valueTagged316_15

theorem value316_16 : b16 host316 = -873498214195200000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host316 tagSource316_4 tagSource316_5 tagSource316_6).symm.trans valueTagged316_16

theorem value316_17 : b17 host316 = 1007025069198487567518720 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host316 tagSource316_4 tagSource316_5 tagSource316_6).symm.trans valueTagged316_17

theorem value316_18 : b18 host316 = -716998431809405143252800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host316 tagSource316_4 tagSource316_5 tagSource316_6).symm.trans valueTagged316_18

theorem value316_19 : b19 host316 = 89950347656057742161280 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host316 tagSource316_4 tagSource316_5 tagSource316_6).symm.trans valueTagged316_19

end Erdos23Certificate103R1H8Core
