import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged336

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource336_4 : Erdos23Certificate103R1H8.RootTagSource host336 4 models4 :=
    ⟨tags336_4, tagsOK336_4, tagLabelsOK336_4⟩

private def tagSource336_5 : Erdos23Certificate103R1H8.RootTagSource host336 5 models5 :=
    ⟨tags336_5, tagsOK336_5, tagLabelsOK336_5⟩

private def tagSource336_6 : Erdos23Certificate103R1H8.RootTagSource host336 6 models6 :=
    ⟨tags336_6, tagsOK336_6, tagLabelsOK336_6⟩

theorem value336_0 : b0 host336 = 1475370796032000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host336 tagSource336_4 tagSource336_5 tagSource336_6).symm.trans valueTagged336_0

private theorem fastScore336_1 : Erdos23Certificate103R1H8.footprintUpperScore host336 = -2301451173888000000000000 := by decide +kernel
theorem value336_1 : b1 host336 = -2301451173888000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host336).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host336).trans fastScore336_1)

theorem value336_2 : b2 host336 = 207830992320000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host336 tagSource336_4 tagSource336_5 tagSource336_6).symm.trans valueTagged336_2

theorem value336_3 : b3 host336 = 14054167728112639354348800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host336 tagSource336_4 tagSource336_5 tagSource336_6).symm.trans valueTagged336_3

private theorem fastScore336_4 : Erdos23Certificate103R1H8.markedEmptyScore host336 = -1439785876608000000000000 := by decide +kernel
theorem value336_4 : b4 host336 = -1439785876608000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host336).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host336).trans fastScore336_4)

theorem value336_5 : b5 host336 = -3990718999274108381568000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host336 tagSource336_4 tagSource336_5 tagSource336_6).symm.trans valueTagged336_5

theorem value336_6 : b6 host336 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host336 tagSource336_4 tagSource336_5 tagSource336_6).symm.trans valueTagged336_6

theorem value336_7 : b7 host336 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host336 tagSource336_4 tagSource336_5 tagSource336_6).symm.trans valueTagged336_7

theorem value336_8 : b8 host336 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host336 tagSource336_4 tagSource336_5 tagSource336_6).symm.trans valueTagged336_8

theorem value336_9 : b9 host336 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host336 tagSource336_4 tagSource336_5 tagSource336_6).symm.trans valueTagged336_9

theorem value336_10 : b10 host336 = -4155086238688173560832000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host336 tagSource336_4 tagSource336_5 tagSource336_6).symm.trans valueTagged336_10

theorem value336_11 : b11 host336 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host336 tagSource336_4 tagSource336_5 tagSource336_6).symm.trans valueTagged336_11

theorem value336_12 : b12 host336 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host336 tagSource336_4 tagSource336_5 tagSource336_6).symm.trans valueTagged336_12

theorem value336_13 : b13 host336 = -4182536989440000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host336 tagSource336_4 tagSource336_5 tagSource336_6).symm.trans valueTagged336_13

theorem value336_14 : b14 host336 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host336 tagSource336_4 tagSource336_5 tagSource336_6).symm.trans valueTagged336_14

theorem value336_15 : b15 host336 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host336 tagSource336_4 tagSource336_5 tagSource336_6).symm.trans valueTagged336_15

theorem value336_16 : b16 host336 = -1813485752640000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host336 tagSource336_4 tagSource336_5 tagSource336_6).symm.trans valueTagged336_16

theorem value336_17 : b17 host336 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host336 tagSource336_4 tagSource336_5 tagSource336_6).symm.trans valueTagged336_17

theorem value336_18 : b18 host336 = 234357875908098658560000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host336 tagSource336_4 tagSource336_5 tagSource336_6).symm.trans valueTagged336_18

theorem value336_19 : b19 host336 = 1853073150649316194713600 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host336 tagSource336_4 tagSource336_5 tagSource336_6).symm.trans valueTagged336_19

end Erdos23Certificate103R1H8Core
