import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged40

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource40_4 : Erdos23Certificate103R1H8.RootTagSource host40 4 models4 :=
    ⟨tags40_4, tagsOK40_4, tagLabelsOK40_4⟩

private def tagSource40_5 : Erdos23Certificate103R1H8.RootTagSource host40 5 models5 :=
    ⟨tags40_5, tagsOK40_5, tagLabelsOK40_5⟩

private def tagSource40_6 : Erdos23Certificate103R1H8.RootTagSource host40 6 models6 :=
    ⟨tags40_6, tagsOK40_6, tagLabelsOK40_6⟩

theorem value40_0 : b0 host40 = -146660504601600000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host40 tagSource40_4 tagSource40_5 tagSource40_6).symm.trans valueTagged40_0

private theorem fastScore40_1 : Erdos23Certificate103R1H8.footprintUpperScore host40 = -389442502656000000000000 := by decide +kernel
theorem value40_1 : b1 host40 = -389442502656000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host40).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host40).trans fastScore40_1)

theorem value40_2 : b2 host40 = 2633769879840000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host40 tagSource40_4 tagSource40_5 tagSource40_6).symm.trans valueTagged40_2

theorem value40_3 : b3 host40 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host40 tagSource40_4 tagSource40_5 tagSource40_6).symm.trans valueTagged40_3

private theorem fastScore40_4 : Erdos23Certificate103R1H8.markedEmptyScore host40 = -1064078829024000000000000 := by decide +kernel
theorem value40_4 : b4 host40 = -1064078829024000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host40).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host40).trans fastScore40_4)

theorem value40_5 : b5 host40 = 976818995995609572105600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host40 tagSource40_4 tagSource40_5 tagSource40_6).symm.trans valueTagged40_5

theorem value40_6 : b6 host40 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host40 tagSource40_4 tagSource40_5 tagSource40_6).symm.trans valueTagged40_6

theorem value40_7 : b7 host40 = -3100990820541705660672000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host40 tagSource40_4 tagSource40_5 tagSource40_6).symm.trans valueTagged40_7

theorem value40_8 : b8 host40 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host40 tagSource40_4 tagSource40_5 tagSource40_6).symm.trans valueTagged40_8

theorem value40_9 : b9 host40 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host40 tagSource40_4 tagSource40_5 tagSource40_6).symm.trans valueTagged40_9

theorem value40_10 : b10 host40 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host40 tagSource40_4 tagSource40_5 tagSource40_6).symm.trans valueTagged40_10

theorem value40_11 : b11 host40 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host40 tagSource40_4 tagSource40_5 tagSource40_6).symm.trans valueTagged40_11

theorem value40_12 : b12 host40 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host40 tagSource40_4 tagSource40_5 tagSource40_6).symm.trans valueTagged40_12

theorem value40_13 : b13 host40 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host40 tagSource40_4 tagSource40_5 tagSource40_6).symm.trans valueTagged40_13

theorem value40_14 : b14 host40 = -3493521370168245243820800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host40 tagSource40_4 tagSource40_5 tagSource40_6).symm.trans valueTagged40_14

theorem value40_15 : b15 host40 = -6966430311859629200985600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host40 tagSource40_4 tagSource40_5 tagSource40_6).symm.trans valueTagged40_15

theorem value40_16 : b16 host40 = 8073345623684797282406400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host40 tagSource40_4 tagSource40_5 tagSource40_6).symm.trans valueTagged40_16

theorem value40_17 : b17 host40 = -690380170147803791424000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host40 tagSource40_4 tagSource40_5 tagSource40_6).symm.trans valueTagged40_17

theorem value40_18 : b18 host40 = 3551508978896376946051200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host40 tagSource40_4 tagSource40_5 tagSource40_6).symm.trans valueTagged40_18

theorem value40_19 : b19 host40 = 557745937547479923120000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host40 tagSource40_4 tagSource40_5 tagSource40_6).symm.trans valueTagged40_19

end Erdos23Certificate103R1H8Core
