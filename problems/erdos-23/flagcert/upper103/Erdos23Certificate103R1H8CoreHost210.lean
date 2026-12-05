import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged210

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource210_4 : Erdos23Certificate103R1H8.RootTagSource host210 4 models4 :=
    ⟨tags210_4, tagsOK210_4, tagLabelsOK210_4⟩

private def tagSource210_5 : Erdos23Certificate103R1H8.RootTagSource host210 5 models5 :=
    ⟨tags210_5, tagsOK210_5, tagLabelsOK210_5⟩

private def tagSource210_6 : Erdos23Certificate103R1H8.RootTagSource host210 6 models6 :=
    ⟨tags210_6, tagsOK210_6, tagLabelsOK210_6⟩

theorem value210_0 : b0 host210 = -21711158771328000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host210 tagSource210_4 tagSource210_5 tagSource210_6).symm.trans valueTagged210_0

private theorem fastScore210_1 : Erdos23Certificate103R1H8.footprintUpperScore host210 = 1060515741696000000000000 := by decide +kernel
theorem value210_1 : b1 host210 = 1060515741696000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host210).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host210).trans fastScore210_1)

theorem value210_2 : b2 host210 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host210 tagSource210_4 tagSource210_5 tagSource210_6).symm.trans valueTagged210_2

theorem value210_3 : b3 host210 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host210 tagSource210_4 tagSource210_5 tagSource210_6).symm.trans valueTagged210_3

private theorem fastScore210_4 : Erdos23Certificate103R1H8.markedEmptyScore host210 = -1048485084576000000000000 := by decide +kernel
theorem value210_4 : b4 host210 = -1048485084576000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host210).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host210).trans fastScore210_4)

theorem value210_5 : b5 host210 = -1394373497182968940329600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host210 tagSource210_4 tagSource210_5 tagSource210_6).symm.trans valueTagged210_5

theorem value210_6 : b6 host210 = 2706749345420635358073600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host210 tagSource210_4 tagSource210_5 tagSource210_6).symm.trans valueTagged210_6

theorem value210_7 : b7 host210 = 8245552533686886430137600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host210 tagSource210_4 tagSource210_5 tagSource210_6).symm.trans valueTagged210_7

theorem value210_8 : b8 host210 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host210 tagSource210_4 tagSource210_5 tagSource210_6).symm.trans valueTagged210_8

theorem value210_9 : b9 host210 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host210 tagSource210_4 tagSource210_5 tagSource210_6).symm.trans valueTagged210_9

theorem value210_10 : b10 host210 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host210 tagSource210_4 tagSource210_5 tagSource210_6).symm.trans valueTagged210_10

theorem value210_11 : b11 host210 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host210 tagSource210_4 tagSource210_5 tagSource210_6).symm.trans valueTagged210_11

theorem value210_12 : b12 host210 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host210 tagSource210_4 tagSource210_5 tagSource210_6).symm.trans valueTagged210_12

theorem value210_13 : b13 host210 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host210 tagSource210_4 tagSource210_5 tagSource210_6).symm.trans valueTagged210_13

theorem value210_14 : b14 host210 = 3505542034412685043584000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host210 tagSource210_4 tagSource210_5 tagSource210_6).symm.trans valueTagged210_14

theorem value210_15 : b15 host210 = -1769081049152029545523200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host210 tagSource210_4 tagSource210_5 tagSource210_6).symm.trans valueTagged210_15

theorem value210_16 : b16 host210 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host210 tagSource210_4 tagSource210_5 tagSource210_6).symm.trans valueTagged210_16

theorem value210_17 : b17 host210 = 28598141617346760560640 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host210 tagSource210_4 tagSource210_5 tagSource210_6).symm.trans valueTagged210_17

theorem value210_18 : b18 host210 = 6289323469245998095636800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host210 tagSource210_4 tagSource210_5 tagSource210_6).symm.trans valueTagged210_18

theorem value210_19 : b19 host210 = 4028606253496529983209600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host210 tagSource210_4 tagSource210_5 tagSource210_6).symm.trans valueTagged210_19

end Erdos23Certificate103R1H8Core
