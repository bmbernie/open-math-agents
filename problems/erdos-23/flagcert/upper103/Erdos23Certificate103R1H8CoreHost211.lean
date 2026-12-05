import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged211

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource211_4 : Erdos23Certificate103R1H8.RootTagSource host211 4 models4 :=
    ⟨tags211_4, tagsOK211_4, tagLabelsOK211_4⟩

private def tagSource211_5 : Erdos23Certificate103R1H8.RootTagSource host211 5 models5 :=
    ⟨tags211_5, tagsOK211_5, tagLabelsOK211_5⟩

private def tagSource211_6 : Erdos23Certificate103R1H8.RootTagSource host211 6 models6 :=
    ⟨tags211_6, tagsOK211_6, tagLabelsOK211_6⟩

theorem value211_0 : b0 host211 = -12644367831014400000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host211 tagSource211_4 tagSource211_5 tagSource211_6).symm.trans valueTagged211_0

private theorem fastScore211_1 : Erdos23Certificate103R1H8.footprintUpperScore host211 = -81408884736000000000000 := by decide +kernel
theorem value211_1 : b1 host211 = -81408884736000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host211).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host211).trans fastScore211_1)

theorem value211_2 : b2 host211 = 763036643232000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host211 tagSource211_4 tagSource211_5 tagSource211_6).symm.trans valueTagged211_2

theorem value211_3 : b3 host211 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host211 tagSource211_4 tagSource211_5 tagSource211_6).symm.trans valueTagged211_3

private theorem fastScore211_4 : Erdos23Certificate103R1H8.markedEmptyScore host211 = -1056281956800000000000000 := by decide +kernel
theorem value211_4 : b4 host211 = -1056281956800000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host211).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host211).trans fastScore211_4)

theorem value211_5 : b5 host211 = 11850746171861645801049600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host211 tagSource211_4 tagSource211_5 tagSource211_6).symm.trans valueTagged211_5

theorem value211_6 : b6 host211 = -2298087254939842463155200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host211 tagSource211_4 tagSource211_5 tagSource211_6).symm.trans valueTagged211_6

theorem value211_7 : b7 host211 = 251976729254047122124800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host211 tagSource211_4 tagSource211_5 tagSource211_6).symm.trans valueTagged211_7

theorem value211_8 : b8 host211 = 1272335352167122899609600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host211 tagSource211_4 tagSource211_5 tagSource211_6).symm.trans valueTagged211_8

theorem value211_9 : b9 host211 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host211 tagSource211_4 tagSource211_5 tagSource211_6).symm.trans valueTagged211_9

theorem value211_10 : b10 host211 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host211 tagSource211_4 tagSource211_5 tagSource211_6).symm.trans valueTagged211_10

theorem value211_11 : b11 host211 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host211 tagSource211_4 tagSource211_5 tagSource211_6).symm.trans valueTagged211_11

theorem value211_12 : b12 host211 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host211 tagSource211_4 tagSource211_5 tagSource211_6).symm.trans valueTagged211_12

theorem value211_13 : b13 host211 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host211 tagSource211_4 tagSource211_5 tagSource211_6).symm.trans valueTagged211_13

theorem value211_14 : b14 host211 = -4769636854795884699744000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host211 tagSource211_4 tagSource211_5 tagSource211_6).symm.trans valueTagged211_14

theorem value211_15 : b15 host211 = 2288766827491267961548800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host211 tagSource211_4 tagSource211_5 tagSource211_6).symm.trans valueTagged211_15

theorem value211_16 : b16 host211 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host211 tagSource211_4 tagSource211_5 tagSource211_6).symm.trans valueTagged211_16

theorem value211_17 : b17 host211 = 100009365420176643308160 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host211 tagSource211_4 tagSource211_5 tagSource211_6).symm.trans valueTagged211_17

theorem value211_18 : b18 host211 = 1007825461324384867512000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host211 tagSource211_4 tagSource211_5 tagSource211_6).symm.trans valueTagged211_18

theorem value211_19 : b19 host211 = 3256901166923258632896000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host211 tagSource211_4 tagSource211_5 tagSource211_6).symm.trans valueTagged211_19

end Erdos23Certificate103R1H8Core
