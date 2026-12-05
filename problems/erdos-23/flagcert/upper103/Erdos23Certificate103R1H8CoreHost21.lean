import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged21

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource21_4 : Erdos23Certificate103R1H8.RootTagSource host21 4 models4 :=
    ⟨tags21_4, tagsOK21_4, tagLabelsOK21_4⟩

private def tagSource21_5 : Erdos23Certificate103R1H8.RootTagSource host21 5 models5 :=
    ⟨tags21_5, tagsOK21_5, tagLabelsOK21_5⟩

private def tagSource21_6 : Erdos23Certificate103R1H8.RootTagSource host21 6 models6 :=
    ⟨tags21_6, tagsOK21_6, tagLabelsOK21_6⟩

theorem value21_0 : b0 host21 = -16865997037977600000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host21 tagSource21_4 tagSource21_5 tagSource21_6).symm.trans valueTagged21_0

private theorem fastScore21_1 : Erdos23Certificate103R1H8.footprintUpperScore host21 = 250827374592000000000000 := by decide +kernel
theorem value21_1 : b1 host21 = 250827374592000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host21).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host21).trans fastScore21_1)

theorem value21_2 : b2 host21 = 7016342860800000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host21 tagSource21_4 tagSource21_5 tagSource21_6).symm.trans valueTagged21_2

theorem value21_3 : b3 host21 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host21 tagSource21_4 tagSource21_5 tagSource21_6).symm.trans valueTagged21_3

private theorem fastScore21_4 : Erdos23Certificate103R1H8.markedEmptyScore host21 = -1408598387712000000000000 := by decide +kernel
theorem value21_4 : b4 host21 = -1408598387712000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host21).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host21).trans fastScore21_4)

theorem value21_5 : b5 host21 = -9161908205652479659680000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host21 tagSource21_4 tagSource21_5 tagSource21_6).symm.trans valueTagged21_5

theorem value21_6 : b6 host21 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host21 tagSource21_4 tagSource21_5 tagSource21_6).symm.trans valueTagged21_6

theorem value21_7 : b7 host21 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host21 tagSource21_4 tagSource21_5 tagSource21_6).symm.trans valueTagged21_7

theorem value21_8 : b8 host21 = -26793352896806725414675200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host21 tagSource21_4 tagSource21_5 tagSource21_6).symm.trans valueTagged21_8

theorem value21_9 : b9 host21 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host21 tagSource21_4 tagSource21_5 tagSource21_6).symm.trans valueTagged21_9

theorem value21_10 : b10 host21 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host21 tagSource21_4 tagSource21_5 tagSource21_6).symm.trans valueTagged21_10

theorem value21_11 : b11 host21 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host21 tagSource21_4 tagSource21_5 tagSource21_6).symm.trans valueTagged21_11

theorem value21_12 : b12 host21 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host21 tagSource21_4 tagSource21_5 tagSource21_6).symm.trans valueTagged21_12

theorem value21_13 : b13 host21 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host21 tagSource21_4 tagSource21_5 tagSource21_6).symm.trans valueTagged21_13

theorem value21_14 : b14 host21 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host21 tagSource21_4 tagSource21_5 tagSource21_6).symm.trans valueTagged21_14

theorem value21_15 : b15 host21 = 39248853286996026255283200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host21 tagSource21_4 tagSource21_5 tagSource21_6).symm.trans valueTagged21_15

theorem value21_16 : b16 host21 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host21 tagSource21_4 tagSource21_5 tagSource21_6).symm.trans valueTagged21_16

theorem value21_17 : b17 host21 = 1484526586374358082519040 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host21 tagSource21_4 tagSource21_5 tagSource21_6).symm.trans valueTagged21_17

theorem value21_18 : b18 host21 = 4328760199385617473657600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host21 tagSource21_4 tagSource21_5 tagSource21_6).symm.trans valueTagged21_18

theorem value21_19 : b19 host21 = 1842505117907783907957120 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host21 tagSource21_4 tagSource21_5 tagSource21_6).symm.trans valueTagged21_19

end Erdos23Certificate103R1H8Core
