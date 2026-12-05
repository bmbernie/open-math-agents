import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged67

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource67_4 : Erdos23Certificate103R1H8.RootTagSource host67 4 models4 :=
    ⟨tags67_4, tagsOK67_4, tagLabelsOK67_4⟩

private def tagSource67_5 : Erdos23Certificate103R1H8.RootTagSource host67 5 models5 :=
    ⟨tags67_5, tagsOK67_5, tagLabelsOK67_5⟩

private def tagSource67_6 : Erdos23Certificate103R1H8.RootTagSource host67 6 models6 :=
    ⟨tags67_6, tagsOK67_6, tagLabelsOK67_6⟩

theorem value67_0 : b0 host67 = -18410320991923200000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host67 tagSource67_4 tagSource67_5 tagSource67_6).symm.trans valueTagged67_0

private theorem fastScore67_1 : Erdos23Certificate103R1H8.footprintUpperScore host67 = 250827374592000000000000 := by decide +kernel
theorem value67_1 : b1 host67 = 250827374592000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host67).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host67).trans fastScore67_1)

theorem value67_2 : b2 host67 = 889701169536000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host67 tagSource67_4 tagSource67_5 tagSource67_6).symm.trans valueTagged67_2

theorem value67_3 : b3 host67 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host67 tagSource67_4 tagSource67_5 tagSource67_6).symm.trans valueTagged67_3

private theorem fastScore67_4 : Erdos23Certificate103R1H8.markedEmptyScore host67 = -1408598387712000000000000 := by decide +kernel
theorem value67_4 : b4 host67 = -1408598387712000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host67).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host67).trans fastScore67_4)

theorem value67_5 : b5 host67 = -1589624710614715101696000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host67 tagSource67_4 tagSource67_5 tagSource67_6).symm.trans valueTagged67_5

theorem value67_6 : b6 host67 = 7903442511768553864358400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host67 tagSource67_4 tagSource67_5 tagSource67_6).symm.trans valueTagged67_6

theorem value67_7 : b7 host67 = 10684082106021972549888000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host67 tagSource67_4 tagSource67_5 tagSource67_6).symm.trans valueTagged67_7

theorem value67_8 : b8 host67 = -6988567956192079165555200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host67 tagSource67_4 tagSource67_5 tagSource67_6).symm.trans valueTagged67_8

theorem value67_9 : b9 host67 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host67 tagSource67_4 tagSource67_5 tagSource67_6).symm.trans valueTagged67_9

theorem value67_10 : b10 host67 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host67 tagSource67_4 tagSource67_5 tagSource67_6).symm.trans valueTagged67_10

theorem value67_11 : b11 host67 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host67 tagSource67_4 tagSource67_5 tagSource67_6).symm.trans valueTagged67_11

theorem value67_12 : b12 host67 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host67 tagSource67_4 tagSource67_5 tagSource67_6).symm.trans valueTagged67_12

theorem value67_13 : b13 host67 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host67 tagSource67_4 tagSource67_5 tagSource67_6).symm.trans valueTagged67_13

theorem value67_14 : b14 host67 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host67 tagSource67_4 tagSource67_5 tagSource67_6).symm.trans valueTagged67_14

theorem value67_15 : b15 host67 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host67 tagSource67_4 tagSource67_5 tagSource67_6).symm.trans valueTagged67_15

theorem value67_16 : b16 host67 = -1891894119061235548723200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host67 tagSource67_4 tagSource67_5 tagSource67_6).symm.trans valueTagged67_16

theorem value67_17 : b17 host67 = 1762778952806445484375680 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host67 tagSource67_4 tagSource67_5 tagSource67_6).symm.trans valueTagged67_17

theorem value67_18 : b18 host67 = 2808979049598268488387840 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host67 tagSource67_4 tagSource67_5 tagSource67_6).symm.trans valueTagged67_18

theorem value67_19 : b19 host67 = 5931066511393411681044480 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host67 tagSource67_4 tagSource67_5 tagSource67_6).symm.trans valueTagged67_19

end Erdos23Certificate103R1H8Core
