import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged215

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource215_4 : Erdos23Certificate103R1H8.RootTagSource host215 4 models4 :=
    ⟨tags215_4, tagsOK215_4, tagLabelsOK215_4⟩

private def tagSource215_5 : Erdos23Certificate103R1H8.RootTagSource host215 5 models5 :=
    ⟨tags215_5, tagsOK215_5, tagLabelsOK215_5⟩

private def tagSource215_6 : Erdos23Certificate103R1H8.RootTagSource host215 6 models6 :=
    ⟨tags215_6, tagsOK215_6, tagLabelsOK215_6⟩

theorem value215_0 : b0 host215 = 238015605888000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host215 tagSource215_4 tagSource215_5 tagSource215_6).symm.trans valueTagged215_0

private theorem fastScore215_1 : Erdos23Certificate103R1H8.footprintUpperScore host215 = -1025311899648000000000000 := by decide +kernel
theorem value215_1 : b1 host215 = -1025311899648000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host215).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host215).trans fastScore215_1)

theorem value215_2 : b2 host215 = 662745575520000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host215 tagSource215_4 tagSource215_5 tagSource215_6).symm.trans valueTagged215_2

theorem value215_3 : b3 host215 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host215 tagSource215_4 tagSource215_5 tagSource215_6).symm.trans valueTagged215_3

private theorem fastScore215_4 : Erdos23Certificate103R1H8.markedEmptyScore host215 = -1424192132160000000000000 := by decide +kernel
theorem value215_4 : b4 host215 = -1424192132160000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host215).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host215).trans fastScore215_4)

theorem value215_5 : b5 host215 = -8227723472211045972441600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host215 tagSource215_4 tagSource215_5 tagSource215_6).symm.trans valueTagged215_5

theorem value215_6 : b6 host215 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host215 tagSource215_4 tagSource215_5 tagSource215_6).symm.trans valueTagged215_6

theorem value215_7 : b7 host215 = -824401011979848845088000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host215 tagSource215_4 tagSource215_5 tagSource215_6).symm.trans valueTagged215_7

theorem value215_8 : b8 host215 = 1779443350482713958950400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host215 tagSource215_4 tagSource215_5 tagSource215_6).symm.trans valueTagged215_8

theorem value215_9 : b9 host215 = 2906551162509182751225600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host215 tagSource215_4 tagSource215_5 tagSource215_6).symm.trans valueTagged215_9

theorem value215_10 : b10 host215 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host215 tagSource215_4 tagSource215_5 tagSource215_6).symm.trans valueTagged215_10

theorem value215_11 : b11 host215 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host215 tagSource215_4 tagSource215_5 tagSource215_6).symm.trans valueTagged215_11

theorem value215_12 : b12 host215 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host215 tagSource215_4 tagSource215_5 tagSource215_6).symm.trans valueTagged215_12

theorem value215_13 : b13 host215 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host215 tagSource215_4 tagSource215_5 tagSource215_6).symm.trans valueTagged215_13

theorem value215_14 : b14 host215 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host215 tagSource215_4 tagSource215_5 tagSource215_6).symm.trans valueTagged215_14

theorem value215_15 : b15 host215 = 2299351873296562071724800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host215 tagSource215_4 tagSource215_5 tagSource215_6).symm.trans valueTagged215_15

theorem value215_16 : b16 host215 = 1859589714409221615206400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host215 tagSource215_4 tagSource215_5 tagSource215_6).symm.trans valueTagged215_16

theorem value215_17 : b17 host215 = -57645555458084102705280 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host215 tagSource215_4 tagSource215_5 tagSource215_6).symm.trans valueTagged215_17

theorem value215_18 : b18 host215 = -157439155792734072570240 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host215 tagSource215_4 tagSource215_5 tagSource215_6).symm.trans valueTagged215_18

theorem value215_19 : b19 host215 = 1912750170769664518885440 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host215 tagSource215_4 tagSource215_5 tagSource215_6).symm.trans valueTagged215_19

end Erdos23Certificate103R1H8Core
