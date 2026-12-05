import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding
import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8MarkedEmpty
import Erdos23Certificate103R1H8EdgelessUpper
import Erdos23Certificate103R1H8CoreSparseTagged52

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

open Erdos23Enumeration

private def tagSource52_4 : Erdos23Certificate103R1H8.RootTagSource host52 4 models4 :=
    ⟨tags52_4, tagsOK52_4, tagLabelsOK52_4⟩

private def tagSource52_5 : Erdos23Certificate103R1H8.RootTagSource host52 5 models5 :=
    ⟨tags52_5, tagsOK52_5, tagLabelsOK52_5⟩

private def tagSource52_6 : Erdos23Certificate103R1H8.RootTagSource host52 6 models6 :=
    ⟨tags52_6, tagsOK52_6, tagLabelsOK52_6⟩

theorem value52_0 : b0 host52 = -30427423970112000000000000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq0 host52 tagSource52_4 tagSource52_5 tagSource52_6).symm.trans valueTagged52_0

private theorem fastScore52_1 : Erdos23Certificate103R1H8.footprintUpperScore host52 = 1931810832384000000000000 := by decide +kernel
theorem value52_1 : b1 host52 = 1931810832384000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock1 host52).symm.trans ((Erdos23Certificate103R1H8.footprintUpperScore_eq host52).trans fastScore52_1)

theorem value52_2 : b2 host52 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq2 host52 tagSource52_4 tagSource52_5 tagSource52_6).symm.trans valueTagged52_2

theorem value52_3 : b3 host52 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq3 host52 tagSource52_4 tagSource52_5 tagSource52_6).symm.trans valueTagged52_3

private theorem fastScore52_4 : Erdos23Certificate103R1H8.markedEmptyScore host52 = 1661557487520000000000000 := by decide +kernel
theorem value52_4 : b4 host52 = 1661557487520000000000000 :=
  (Erdos23Certificate103R1H8.coreBlock4 host52).symm.trans ((Erdos23Certificate103R1H8.markedEmptyScore_eq host52).trans fastScore52_4)

theorem value52_5 : b5 host52 = -3046519926971536078656000 :=
  (Erdos23Certificate103R1H8.taggedBlockEq5 host52 tagSource52_4 tagSource52_5 tagSource52_6).symm.trans valueTagged52_5

theorem value52_6 : b6 host52 = 21464715947542855920806400 :=
  (Erdos23Certificate103R1H8.taggedBlockEq6 host52 tagSource52_4 tagSource52_5 tagSource52_6).symm.trans valueTagged52_6

theorem value52_7 : b7 host52 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq7 host52 tagSource52_4 tagSource52_5 tagSource52_6).symm.trans valueTagged52_7

theorem value52_8 : b8 host52 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq8 host52 tagSource52_4 tagSource52_5 tagSource52_6).symm.trans valueTagged52_8

theorem value52_9 : b9 host52 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq9 host52 tagSource52_4 tagSource52_5 tagSource52_6).symm.trans valueTagged52_9

theorem value52_10 : b10 host52 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq10 host52 tagSource52_4 tagSource52_5 tagSource52_6).symm.trans valueTagged52_10

theorem value52_11 : b11 host52 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq11 host52 tagSource52_4 tagSource52_5 tagSource52_6).symm.trans valueTagged52_11

theorem value52_12 : b12 host52 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq12 host52 tagSource52_4 tagSource52_5 tagSource52_6).symm.trans valueTagged52_12

theorem value52_13 : b13 host52 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq13 host52 tagSource52_4 tagSource52_5 tagSource52_6).symm.trans valueTagged52_13

theorem value52_14 : b14 host52 = -495730740083321332771200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq14 host52 tagSource52_4 tagSource52_5 tagSource52_6).symm.trans valueTagged52_14

theorem value52_15 : b15 host52 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq15 host52 tagSource52_4 tagSource52_5 tagSource52_6).symm.trans valueTagged52_15

theorem value52_16 : b16 host52 = 0 :=
  (Erdos23Certificate103R1H8.taggedBlockEq16 host52 tagSource52_4 tagSource52_5 tagSource52_6).symm.trans valueTagged52_16

theorem value52_17 : b17 host52 = 126404167184334028751040 :=
  (Erdos23Certificate103R1H8.taggedBlockEq17 host52 tagSource52_4 tagSource52_5 tagSource52_6).symm.trans valueTagged52_17

theorem value52_18 : b18 host52 = 880287892790135915188800 :=
  (Erdos23Certificate103R1H8.taggedBlockEq18 host52 tagSource52_4 tagSource52_5 tagSource52_6).symm.trans valueTagged52_18

theorem value52_19 : b19 host52 = 7846680638110671720115200 :=
  (Erdos23Certificate103R1H8.taggedBlockEq19 host52 tagSource52_4 tagSource52_5 tagSource52_6).symm.trans valueTagged52_19

end Erdos23Certificate103R1H8Core
