import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged66

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource66_4 : Erdos23Certificate103R1H8.RootTagSource host66 4 models4 :=
    ⟨tags66_4, tagsOK66_4, tagLabelsOK66_4⟩

private def tagSource66_5 : Erdos23Certificate103R1H8.RootTagSource host66 5 models5 :=
    ⟨tags66_5, tagsOK66_5, tagLabelsOK66_5⟩

private def tagSource66_6 : Erdos23Certificate103R1H8.RootTagSource host66 6 models6 :=
    ⟨tags66_6, tagsOK66_6, tagLabelsOK66_6⟩

theorem value66_0 : b0 host66 = -26070157195430400000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host66 tagSource66_4 tagSource66_5 tagSource66_6).symm.trans valueTagged66_0

private theorem fastScore66_1 : Erdos23Certificate103R1H8.footprintUpperScore host66 = 974706376704000000000000 := by decide +kernel
theorem value66_1 : b1 host66 = 974706376704000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host66).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host66).trans fastScore66_1)

theorem value66_2 : b2 host66 = -307249837824000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host66 tagSource66_4 tagSource66_5 tagSource66_6).symm.trans valueTagged66_2

theorem value66_3 : b3 host66 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host66 tagSource66_4 tagSource66_5 tagSource66_6).symm.trans valueTagged66_3

private theorem fastScore66_4 : Erdos23Certificate103R1H8.markedEmptyScore host66 = -1048485084576000000000000 := by decide +kernel
theorem value66_4 : b4 host66 = -1048485084576000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host66).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host66).trans fastScore66_4)

theorem value66_5 : b5 host66 = 11193521855906209189593600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host66 tagSource66_4 tagSource66_5 tagSource66_6).symm.trans valueTagged66_5

theorem value66_6 : b6 host66 = -665259713922146470099200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host66 tagSource66_4 tagSource66_5 tagSource66_6).symm.trans valueTagged66_6

theorem value66_7 : b7 host66 = 5505679249659470480947200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host66 tagSource66_4 tagSource66_5 tagSource66_6).symm.trans valueTagged66_7

theorem value66_8 : b8 host66 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host66 tagSource66_4 tagSource66_5 tagSource66_6).symm.trans valueTagged66_8

theorem value66_9 : b9 host66 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host66 tagSource66_4 tagSource66_5 tagSource66_6).symm.trans valueTagged66_9

theorem value66_10 : b10 host66 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host66 tagSource66_4 tagSource66_5 tagSource66_6).symm.trans valueTagged66_10

theorem value66_11 : b11 host66 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host66 tagSource66_4 tagSource66_5 tagSource66_6).symm.trans valueTagged66_11

theorem value66_12 : b12 host66 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host66 tagSource66_4 tagSource66_5 tagSource66_6).symm.trans valueTagged66_12

theorem value66_13 : b13 host66 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host66 tagSource66_4 tagSource66_5 tagSource66_6).symm.trans valueTagged66_13

theorem value66_14 : b14 host66 = -3016332853546361824473600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host66 tagSource66_4 tagSource66_5 tagSource66_6).symm.trans valueTagged66_14

theorem value66_15 : b15 host66 = 2639924421809007526905600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host66 tagSource66_4 tagSource66_5 tagSource66_6).symm.trans valueTagged66_15

theorem value66_16 : b16 host66 = 1981476456533801853811200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host66 tagSource66_4 tagSource66_5 tagSource66_6).symm.trans valueTagged66_16

theorem value66_17 : b17 host66 = 1174566106561570067637120 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host66 tagSource66_4 tagSource66_5 tagSource66_6).symm.trans valueTagged66_17

theorem value66_18 : b18 host66 = 3067952656574829407109120 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host66 tagSource66_4 tagSource66_5 tagSource66_6).symm.trans valueTagged66_18

theorem value66_19 : b19 host66 = 4511508857746250147343360 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host66 tagSource66_4 tagSource66_5 tagSource66_6).symm.trans valueTagged66_19

end Erdos23Certificate103R1H8Core
