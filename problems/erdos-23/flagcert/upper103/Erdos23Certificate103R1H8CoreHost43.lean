import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged43

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource43_4 : Erdos23Certificate103R1H8.RootTagSource host43 4 models4 :=
    ⟨tags43_4, tagsOK43_4, tagLabelsOK43_4⟩

private def tagSource43_5 : Erdos23Certificate103R1H8.RootTagSource host43 5 models5 :=
    ⟨tags43_5, tagsOK43_5, tagLabelsOK43_5⟩

private def tagSource43_6 : Erdos23Certificate103R1H8.RootTagSource host43 6 models6 :=
    ⟨tags43_6, tagsOK43_6, tagLabelsOK43_6⟩

theorem value43_0 : b0 host43 = -10587223546905600000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host43 tagSource43_4 tagSource43_5 tagSource43_6).symm.trans valueTagged43_0

private theorem fastScore43_1 : Erdos23Certificate103R1H8.footprintUpperScore host43 = -2257446371328000000000000 := by decide +kernel
theorem value43_1 : b1 host43 = -2257446371328000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host43).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host43).trans fastScore43_1)

theorem value43_2 : b2 host43 = 1407312719424000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host43 tagSource43_4 tagSource43_5 tagSource43_6).symm.trans valueTagged43_2

theorem value43_3 : b3 host43 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host43 tagSource43_4 tagSource43_5 tagSource43_6).symm.trans valueTagged43_3

private theorem fastScore43_4 : Erdos23Certificate103R1H8.markedEmptyScore host43 = 7963601546880000000000000 := by decide +kernel
theorem value43_4 : b4 host43 = 7963601546880000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host43).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host43).trans fastScore43_4)

theorem value43_5 : b5 host43 = 9100219146692891206291200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host43 tagSource43_4 tagSource43_5 tagSource43_6).symm.trans valueTagged43_5

theorem value43_6 : b6 host43 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host43 tagSource43_4 tagSource43_5 tagSource43_6).symm.trans valueTagged43_6

theorem value43_7 : b7 host43 = -1554197586192215668800000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host43 tagSource43_4 tagSource43_5 tagSource43_6).symm.trans valueTagged43_7

theorem value43_8 : b8 host43 = -8977157331239899466784000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host43 tagSource43_4 tagSource43_5 tagSource43_6).symm.trans valueTagged43_8

theorem value43_9 : b9 host43 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host43 tagSource43_4 tagSource43_5 tagSource43_6).symm.trans valueTagged43_9

theorem value43_10 : b10 host43 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host43 tagSource43_4 tagSource43_5 tagSource43_6).symm.trans valueTagged43_10

theorem value43_11 : b11 host43 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host43 tagSource43_4 tagSource43_5 tagSource43_6).symm.trans valueTagged43_11

theorem value43_12 : b12 host43 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host43 tagSource43_4 tagSource43_5 tagSource43_6).symm.trans valueTagged43_12

theorem value43_13 : b13 host43 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host43 tagSource43_4 tagSource43_5 tagSource43_6).symm.trans valueTagged43_13

theorem value43_14 : b14 host43 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host43 tagSource43_4 tagSource43_5 tagSource43_6).symm.trans valueTagged43_14

theorem value43_15 : b15 host43 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host43 tagSource43_4 tagSource43_5 tagSource43_6).symm.trans valueTagged43_15

theorem value43_16 : b16 host43 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host43 tagSource43_4 tagSource43_5 tagSource43_6).symm.trans valueTagged43_16

theorem value43_17 : b17 host43 = 3403776001893352659072000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host43 tagSource43_4 tagSource43_5 tagSource43_6).symm.trans valueTagged43_17

theorem value43_18 : b18 host43 = 3070805628040034151196800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host43 tagSource43_4 tagSource43_5 tagSource43_6).symm.trans valueTagged43_18

theorem value43_19 : b19 host43 = -1627889563198603427656320 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host43 tagSource43_4 tagSource43_5 tagSource43_6).symm.trans valueTagged43_19

end Erdos23Certificate103R1H8Core
