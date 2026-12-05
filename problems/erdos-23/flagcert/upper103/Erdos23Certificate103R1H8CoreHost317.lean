import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged317

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource317_4 : Erdos23Certificate103R1H8.RootTagSource host317 4 models4 :=
    ⟨tags317_4, tagsOK317_4, tagLabelsOK317_4⟩

private def tagSource317_5 : Erdos23Certificate103R1H8.RootTagSource host317 5 models5 :=
    ⟨tags317_5, tagsOK317_5, tagLabelsOK317_5⟩

private def tagSource317_6 : Erdos23Certificate103R1H8.RootTagSource host317 6 models6 :=
    ⟨tags317_6, tagsOK317_6, tagLabelsOK317_6⟩

theorem value317_0 : b0 host317 = 7297493251161600000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host317 tagSource317_4 tagSource317_5 tagSource317_6).symm.trans valueTagged317_0

private theorem fastScore317_1 : Erdos23Certificate103R1H8.footprintUpperScore host317 = -1663381536768000000000000 := by decide +kernel
theorem value317_1 : b1 host317 = -1663381536768000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host317).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host317).trans fastScore317_1)

theorem value317_2 : b2 host317 = 1202450741280000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host317 tagSource317_4 tagSource317_5 tagSource317_6).symm.trans valueTagged317_2

theorem value317_3 : b3 host317 = 1581312894193732767091200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host317 tagSource317_4 tagSource317_5 tagSource317_6).symm.trans valueTagged317_3

private theorem fastScore317_4 : Erdos23Certificate103R1H8.markedEmptyScore host317 = -1431989004384000000000000 := by decide +kernel
theorem value317_4 : b4 host317 = -1431989004384000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host317).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host317).trans fastScore317_4)

theorem value317_5 : b5 host317 = -10322184321324554923094400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host317 tagSource317_4 tagSource317_5 tagSource317_6).symm.trans valueTagged317_5

theorem value317_6 : b6 host317 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host317 tagSource317_4 tagSource317_5 tagSource317_6).symm.trans valueTagged317_6

theorem value317_7 : b7 host317 = -2334367910890056621600000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host317 tagSource317_4 tagSource317_5 tagSource317_6).symm.trans valueTagged317_7

theorem value317_8 : b8 host317 = 5174822124418233486643200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host317 tagSource317_4 tagSource317_5 tagSource317_6).symm.trans valueTagged317_8

theorem value317_9 : b9 host317 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host317 tagSource317_4 tagSource317_5 tagSource317_6).symm.trans valueTagged317_9

theorem value317_10 : b10 host317 = 4293719744832000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host317 tagSource317_4 tagSource317_5 tagSource317_6).symm.trans valueTagged317_10

theorem value317_11 : b11 host317 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host317 tagSource317_4 tagSource317_5 tagSource317_6).symm.trans valueTagged317_11

theorem value317_12 : b12 host317 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host317 tagSource317_4 tagSource317_5 tagSource317_6).symm.trans valueTagged317_12

theorem value317_13 : b13 host317 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host317 tagSource317_4 tagSource317_5 tagSource317_6).symm.trans valueTagged317_13

theorem value317_14 : b14 host317 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host317 tagSource317_4 tagSource317_5 tagSource317_6).symm.trans valueTagged317_14

theorem value317_15 : b15 host317 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host317 tagSource317_4 tagSource317_5 tagSource317_6).symm.trans valueTagged317_15

theorem value317_16 : b16 host317 = -2049501721190400000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host317 tagSource317_4 tagSource317_5 tagSource317_6).symm.trans valueTagged317_16

theorem value317_17 : b17 host317 = 3217465870984543591108800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host317 tagSource317_4 tagSource317_5 tagSource317_6).symm.trans valueTagged317_17

theorem value317_18 : b18 host317 = -4013661347361590482209600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host317 tagSource317_4 tagSource317_5 tagSource317_6).symm.trans valueTagged317_18

theorem value317_19 : b19 host317 = -1010351909474879626301760 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host317 tagSource317_4 tagSource317_5 tagSource317_6).symm.trans valueTagged317_19

end Erdos23Certificate103R1H8Core
