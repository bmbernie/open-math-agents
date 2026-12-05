import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged247

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource247_4 : Erdos23Certificate103R1H8.RootTagSource host247 4 models4 :=
    ⟨tags247_4, tagsOK247_4, tagLabelsOK247_4⟩

private def tagSource247_5 : Erdos23Certificate103R1H8.RootTagSource host247 5 models5 :=
    ⟨tags247_5, tagsOK247_5, tagLabelsOK247_5⟩

private def tagSource247_6 : Erdos23Certificate103R1H8.RootTagSource host247 6 models6 :=
    ⟨tags247_6, tagsOK247_6, tagLabelsOK247_6⟩

theorem value247_0 : b0 host247 = -15890726960640000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host247 tagSource247_4 tagSource247_5 tagSource247_6).symm.trans valueTagged247_0

private theorem fastScore247_1 : Erdos23Certificate103R1H8.footprintUpperScore host247 = 250827374592000000000000 := by decide +kernel
theorem value247_1 : b1 host247 = 250827374592000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host247).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host247).trans fastScore247_1)

theorem value247_2 : b2 host247 = -334743066432000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host247 tagSource247_4 tagSource247_5 tagSource247_6).symm.trans valueTagged247_2

theorem value247_3 : b3 host247 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host247 tagSource247_4 tagSource247_5 tagSource247_6).symm.trans valueTagged247_3

private theorem fastScore247_4 : Erdos23Certificate103R1H8.markedEmptyScore host247 = -1408598387712000000000000 := by decide +kernel
theorem value247_4 : b4 host247 = -1408598387712000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host247).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host247).trans fastScore247_4)

theorem value247_5 : b5 host247 = -5336753441384094100358400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host247 tagSource247_4 tagSource247_5 tagSource247_6).symm.trans valueTagged247_5

theorem value247_6 : b6 host247 = -90553312472207792601600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host247 tagSource247_4 tagSource247_5 tagSource247_6).symm.trans valueTagged247_6

theorem value247_7 : b7 host247 = 8532942151815461804659200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host247 tagSource247_4 tagSource247_5 tagSource247_6).symm.trans valueTagged247_7

theorem value247_8 : b8 host247 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host247 tagSource247_4 tagSource247_5 tagSource247_6).symm.trans valueTagged247_8

theorem value247_9 : b9 host247 = 121906222848000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host247 tagSource247_4 tagSource247_5 tagSource247_6).symm.trans valueTagged247_9

theorem value247_10 : b10 host247 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host247 tagSource247_4 tagSource247_5 tagSource247_6).symm.trans valueTagged247_10

theorem value247_11 : b11 host247 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host247 tagSource247_4 tagSource247_5 tagSource247_6).symm.trans valueTagged247_11

theorem value247_12 : b12 host247 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host247 tagSource247_4 tagSource247_5 tagSource247_6).symm.trans valueTagged247_12

theorem value247_13 : b13 host247 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host247 tagSource247_4 tagSource247_5 tagSource247_6).symm.trans valueTagged247_13

theorem value247_14 : b14 host247 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host247 tagSource247_4 tagSource247_5 tagSource247_6).symm.trans valueTagged247_14

theorem value247_15 : b15 host247 = 6508134073054037170627200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host247 tagSource247_4 tagSource247_5 tagSource247_6).symm.trans valueTagged247_15

theorem value247_16 : b16 host247 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host247 tagSource247_4 tagSource247_5 tagSource247_6).symm.trans valueTagged247_16

theorem value247_17 : b17 host247 = 2084396252754735487180800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host247 tagSource247_4 tagSource247_5 tagSource247_6).symm.trans valueTagged247_17

theorem value247_18 : b18 host247 = 2072834734296456135427200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host247 tagSource247_4 tagSource247_5 tagSource247_6).symm.trans valueTagged247_18

theorem value247_19 : b19 host247 = 3432086692521950540703360 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host247 tagSource247_4 tagSource247_5 tagSource247_6).symm.trans valueTagged247_19

end Erdos23Certificate103R1H8Core
