import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged212

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource212_4 : Erdos23Certificate103R1H8.RootTagSource host212 4 models4 :=
    ⟨tags212_4, tagsOK212_4, tagLabelsOK212_4⟩

private def tagSource212_5 : Erdos23Certificate103R1H8.RootTagSource host212 5 models5 :=
    ⟨tags212_5, tagsOK212_5, tagLabelsOK212_5⟩

private def tagSource212_6 : Erdos23Certificate103R1H8.RootTagSource host212 6 models6 :=
    ⟨tags212_6, tagsOK212_6, tagLabelsOK212_6⟩

theorem value212_0 : b0 host212 = -2108744018380800000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host212 tagSource212_4 tagSource212_5 tagSource212_6).symm.trans valueTagged212_0

private theorem fastScore212_1 : Erdos23Certificate103R1H8.footprintUpperScore host212 = -763483324416000000000000 := by decide +kernel
theorem value212_1 : b1 host212 = -763483324416000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host212).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host212).trans fastScore212_1)

theorem value212_2 : b2 host212 = 2508816978720000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host212 tagSource212_4 tagSource212_5 tagSource212_6).symm.trans valueTagged212_2

theorem value212_3 : b3 host212 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host212 tagSource212_4 tagSource212_5 tagSource212_6).symm.trans valueTagged212_3

private theorem fastScore212_4 : Erdos23Certificate103R1H8.markedEmptyScore host212 = -1064078829024000000000000 := by decide +kernel
theorem value212_4 : b4 host212 = -1064078829024000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host212).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host212).trans fastScore212_4)

theorem value212_5 : b5 host212 = 5113140735387857268556800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host212 tagSource212_4 tagSource212_5 tagSource212_6).symm.trans valueTagged212_5

theorem value212_6 : b6 host212 = -2549819110431943232640000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host212 tagSource212_4 tagSource212_5 tagSource212_6).symm.trans valueTagged212_6

theorem value212_7 : b7 host212 = 879957894658746786796800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host212 tagSource212_4 tagSource212_5 tagSource212_6).symm.trans valueTagged212_7

theorem value212_8 : b8 host212 = 2177299021819006257465600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host212 tagSource212_4 tagSource212_5 tagSource212_6).symm.trans valueTagged212_8

theorem value212_9 : b9 host212 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host212 tagSource212_4 tagSource212_5 tagSource212_6).symm.trans valueTagged212_9

theorem value212_10 : b10 host212 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host212 tagSource212_4 tagSource212_5 tagSource212_6).symm.trans valueTagged212_10

theorem value212_11 : b11 host212 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host212 tagSource212_4 tagSource212_5 tagSource212_6).symm.trans valueTagged212_11

theorem value212_12 : b12 host212 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host212 tagSource212_4 tagSource212_5 tagSource212_6).symm.trans valueTagged212_12

theorem value212_13 : b13 host212 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host212 tagSource212_4 tagSource212_5 tagSource212_6).symm.trans valueTagged212_13

theorem value212_14 : b14 host212 = -3107591769650073087211200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host212 tagSource212_4 tagSource212_5 tagSource212_6).symm.trans valueTagged212_14

theorem value212_15 : b15 host212 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host212 tagSource212_4 tagSource212_5 tagSource212_6).symm.trans valueTagged212_15

theorem value212_16 : b16 host212 = -1006476862694400000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host212 tagSource212_4 tagSource212_5 tagSource212_6).symm.trans valueTagged212_16

theorem value212_17 : b17 host212 = -238474324151818162314240 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host212 tagSource212_4 tagSource212_5 tagSource212_6).symm.trans valueTagged212_17

theorem value212_18 : b18 host212 = -935231640721355727273600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host212 tagSource212_4 tagSource212_5 tagSource212_6).symm.trans valueTagged212_18

theorem value212_19 : b19 host212 = 1036489330737800619190080 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host212 tagSource212_4 tagSource212_5 tagSource212_6).symm.trans valueTagged212_19

end Erdos23Certificate103R1H8Core
