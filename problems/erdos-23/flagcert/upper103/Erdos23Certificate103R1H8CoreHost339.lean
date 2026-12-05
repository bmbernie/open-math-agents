import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged339

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource339_4 : Erdos23Certificate103R1H8.RootTagSource host339 4 models4 :=
    ⟨tags339_4, tagsOK339_4, tagLabelsOK339_4⟩

private def tagSource339_5 : Erdos23Certificate103R1H8.RootTagSource host339 5 models5 :=
    ⟨tags339_5, tagsOK339_5, tagLabelsOK339_5⟩

private def tagSource339_6 : Erdos23Certificate103R1H8.RootTagSource host339 6 models6 :=
    ⟨tags339_6, tagsOK339_6, tagLabelsOK339_6⟩

theorem value339_0 : b0 host339 = -8759808036864000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host339 tagSource339_4 tagSource339_5 tagSource339_6).symm.trans valueTagged339_0

private theorem fastScore339_1 : Erdos23Certificate103R1H8.footprintUpperScore host339 = -3577590448128000000000000 := by decide +kernel
theorem value339_1 : b1 host339 = -3577590448128000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host339).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host339).trans fastScore339_1)

theorem value339_2 : b2 host339 = -18081296331840000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host339 tagSource339_4 tagSource339_5 tagSource339_6).symm.trans valueTagged339_2

theorem value339_3 : b3 host339 = 24658183908996217886016000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host339 tagSource339_4 tagSource339_5 tagSource339_6).symm.trans valueTagged339_3

private theorem fastScore339_4 : Erdos23Certificate103R1H8.markedEmptyScore host339 = -1455379621056000000000000 := by decide +kernel
theorem value339_4 : b4 host339 = -1455379621056000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host339).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host339).trans fastScore339_4)

theorem value339_5 : b5 host339 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host339 tagSource339_4 tagSource339_5 tagSource339_6).symm.trans valueTagged339_5

theorem value339_6 : b6 host339 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host339 tagSource339_4 tagSource339_5 tagSource339_6).symm.trans valueTagged339_6

theorem value339_7 : b7 host339 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host339 tagSource339_4 tagSource339_5 tagSource339_6).symm.trans valueTagged339_7

theorem value339_8 : b8 host339 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host339 tagSource339_4 tagSource339_5 tagSource339_6).symm.trans valueTagged339_8

theorem value339_9 : b9 host339 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host339 tagSource339_4 tagSource339_5 tagSource339_6).symm.trans valueTagged339_9

theorem value339_10 : b10 host339 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host339 tagSource339_4 tagSource339_5 tagSource339_6).symm.trans valueTagged339_10

theorem value339_11 : b11 host339 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host339 tagSource339_4 tagSource339_5 tagSource339_6).symm.trans valueTagged339_11

theorem value339_12 : b12 host339 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host339 tagSource339_4 tagSource339_5 tagSource339_6).symm.trans valueTagged339_12

theorem value339_13 : b13 host339 = 18038627864640000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host339 tagSource339_4 tagSource339_5 tagSource339_6).symm.trans valueTagged339_13

theorem value339_14 : b14 host339 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host339 tagSource339_4 tagSource339_5 tagSource339_6).symm.trans valueTagged339_14

theorem value339_15 : b15 host339 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host339 tagSource339_4 tagSource339_5 tagSource339_6).symm.trans valueTagged339_15

theorem value339_16 : b16 host339 = -10880914515840000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host339 tagSource339_4 tagSource339_5 tagSource339_6).symm.trans valueTagged339_16

theorem value339_17 : b17 host339 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host339 tagSource339_4 tagSource339_5 tagSource339_6).symm.trans valueTagged339_17

theorem value339_18 : b18 host339 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host339 tagSource339_4 tagSource339_5 tagSource339_6).symm.trans valueTagged339_18

theorem value339_19 : b19 host339 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host339 tagSource339_4 tagSource339_5 tagSource339_6).symm.trans valueTagged339_19

end Erdos23Certificate103R1H8Core
