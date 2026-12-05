import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged333

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource333_4 : Erdos23Certificate103R1H8.RootTagSource host333 4 models4 :=
    ⟨tags333_4, tagsOK333_4, tagLabelsOK333_4⟩

private def tagSource333_5 : Erdos23Certificate103R1H8.RootTagSource host333 5 models5 :=
    ⟨tags333_5, tagsOK333_5, tagLabelsOK333_5⟩

private def tagSource333_6 : Erdos23Certificate103R1H8.RootTagSource host333 6 models6 :=
    ⟨tags333_6, tagsOK333_6, tagLabelsOK333_6⟩

theorem value333_0 : b0 host333 = 3164501463552000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host333 tagSource333_4 tagSource333_5 tagSource333_6).symm.trans valueTagged333_0

private theorem fastScore333_1 : Erdos23Certificate103R1H8.footprintUpperScore host333 = -2301451173888000000000000 := by decide +kernel
theorem value333_1 : b1 host333 = -2301451173888000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host333).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host333).trans fastScore333_1)

theorem value333_2 : b2 host333 = -2695864871808000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host333 tagSource333_4 tagSource333_5 tagSource333_6).symm.trans valueTagged333_2

theorem value333_3 : b3 host333 = 5776421739415732481243520 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host333 tagSource333_4 tagSource333_5 tagSource333_6).symm.trans valueTagged333_3

private theorem fastScore333_4 : Erdos23Certificate103R1H8.markedEmptyScore host333 = -1439785876608000000000000 := by decide +kernel
theorem value333_4 : b4 host333 = -1439785876608000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host333).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host333).trans fastScore333_4)

theorem value333_5 : b5 host333 = -18876261793581410695948800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host333 tagSource333_4 tagSource333_5 tagSource333_6).symm.trans valueTagged333_5

theorem value333_6 : b6 host333 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host333 tagSource333_4 tagSource333_5 tagSource333_6).symm.trans valueTagged333_6

theorem value333_7 : b7 host333 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host333 tagSource333_4 tagSource333_5 tagSource333_6).symm.trans valueTagged333_7

theorem value333_8 : b8 host333 = 2891558453109969296102400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host333 tagSource333_4 tagSource333_5 tagSource333_6).symm.trans valueTagged333_8

theorem value333_9 : b9 host333 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host333 tagSource333_4 tagSource333_5 tagSource333_6).symm.trans valueTagged333_9

theorem value333_10 : b10 host333 = 10176771273984000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host333 tagSource333_4 tagSource333_5 tagSource333_6).symm.trans valueTagged333_10

theorem value333_11 : b11 host333 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host333 tagSource333_4 tagSource333_5 tagSource333_6).symm.trans valueTagged333_11

theorem value333_12 : b12 host333 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host333 tagSource333_4 tagSource333_5 tagSource333_6).symm.trans valueTagged333_12

theorem value333_13 : b13 host333 = 5615989700598359097868800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host333 tagSource333_4 tagSource333_5 tagSource333_6).symm.trans valueTagged333_13

theorem value333_14 : b14 host333 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host333 tagSource333_4 tagSource333_5 tagSource333_6).symm.trans valueTagged333_14

theorem value333_15 : b15 host333 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host333 tagSource333_4 tagSource333_5 tagSource333_6).symm.trans valueTagged333_15

theorem value333_16 : b16 host333 = 1806879085286400000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host333 tagSource333_4 tagSource333_5 tagSource333_6).symm.trans valueTagged333_16

theorem value333_17 : b17 host333 = 2015547541214396388480000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host333 tagSource333_4 tagSource333_5 tagSource333_6).symm.trans valueTagged333_17

theorem value333_18 : b18 host333 = -1721709257399973622886400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host333 tagSource333_4 tagSource333_5 tagSource333_6).symm.trans valueTagged333_18

theorem value333_19 : b19 host333 = -4470785138077553474695680 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host333 tagSource333_4 tagSource333_5 tagSource333_6).symm.trans valueTagged333_19

end Erdos23Certificate103R1H8Core
