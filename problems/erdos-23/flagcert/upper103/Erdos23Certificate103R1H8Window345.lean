import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8CoreTaggedHost345
import Erdos23Certificate103R1H8CoreTaggedHost346
import Erdos23Certificate103R1H8CoreTaggedHost347
import Erdos23Certificate103R1H8CoreTaggedHost348
import Erdos23Certificate103R1H8CoreTaggedHost349
import Erdos23Certificate103R1H8CoreHost350
import Erdos23Certificate103R1H8CoreHost351
import Erdos23Certificate103R1H8CoreHost352
import Erdos23Certificate103R1H8CoreHost353
import Erdos23Certificate103R1H8CoreHost354
import Erdos23Certificate103R1H8CoreHost355
import Erdos23Certificate103R1H8CoreHost356
import Erdos23Certificate103R1H8CoreHost357
import Erdos23Certificate103R1H8CoreHost358
import Erdos23Certificate103R1H8CoreHost359

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked345 : score (matrix 8 0x20499b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host345 = matrix 8 0x20499b3 :=
    padded_eq 0x20499b3 Erdos23Certificate103R1H8Core.padding345 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host345 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags345_4, Erdos23Certificate103R1H8Core.tagsOK345_4, Erdos23Certificate103R1H8Core.tagLabelsOK345_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host345 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags345_5, Erdos23Certificate103R1H8Core.tagsOK345_5, Erdos23Certificate103R1H8Core.tagLabelsOK345_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host345 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags345_6, Erdos23Certificate103R1H8Core.tagsOK345_6, Erdos23Certificate103R1H8Core.tagLabelsOK345_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host345 = 8540583690470400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host345).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host345 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged345_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host345 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host345).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host345 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged345_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host345 = 933176289792000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host345).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host345 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged345_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host345 = 1746988694986473557430240 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host345).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host345 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged345_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host345 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host345).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host345 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged345_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host345 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host345).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host345 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged345_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host345 = 9354967963050853509004800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host345).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host345 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged345_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host345 = 11968625454312443569632000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host345).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host345 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged345_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host345 = 124138209177278565811200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host345).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host345 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged345_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host345 = -21129716953345923311097600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host345).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host345 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged345_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host345 = -2801625019377562154908800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host345).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host345 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged345_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host345 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host345).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host345 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged345_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host345 = -4894125823528565901840000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host345).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host345 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged345_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host345 = -212070183552000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host345).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host345 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged345_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host345 = -3532151192996724701788800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host345).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host345 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged345_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host345 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host345).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host345 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged345_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host345 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host345).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host345 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged345_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host345 = -1126294001774890872320640 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host345).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host345 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged345_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host345 = 1555688081989435669290240 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host345).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host345 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged345_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host345 = -586479051245495265568320 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host345).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host345 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged345_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host345 = -58293842042277336355680 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host345).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked346 : score (matrix 8 0x22499b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host346 = matrix 8 0x22499b3 :=
    padded_eq 0x22499b3 Erdos23Certificate103R1H8Core.padding346 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host346 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags346_4, Erdos23Certificate103R1H8Core.tagsOK346_4, Erdos23Certificate103R1H8Core.tagLabelsOK346_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host346 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags346_5, Erdos23Certificate103R1H8Core.tagsOK346_5, Erdos23Certificate103R1H8Core.tagLabelsOK346_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host346 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags346_6, Erdos23Certificate103R1H8Core.tagsOK346_6, Erdos23Certificate103R1H8Core.tagLabelsOK346_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host346 = 7121573780889600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host346).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host346 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged346_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host346 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host346).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host346 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged346_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host346 = 1398143989440000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host346).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host346 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged346_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host346 = 87071471765251321326240 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host346).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host346 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged346_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host346 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host346).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host346 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged346_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host346 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host346).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host346 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged346_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host346 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host346).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host346 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged346_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host346 = 12527166173768644795200000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host346).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host346 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged346_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host346 = 1232872742035938278016000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host346).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host346 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged346_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host346 = 2629678208373637051622400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host346).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host346 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged346_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host346 = 1236254169024000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host346).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host346 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged346_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host346 = -12863379556789503381388800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host346).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host346 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged346_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host346 = -8914711026005346724934400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host346).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host346 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged346_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host346 = 280665670752000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host346).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host346 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged346_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host346 = -6812347787881657196544000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host346).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host346 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged346_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host346 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host346).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host346 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged346_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host346 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host346).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host346 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged346_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host346 = -948589299411143290483200 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host346).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host346 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged346_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host346 = 2088552980751847967846880 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host346).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host346 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged346_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host346 = 878820294507245320074240 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host346).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host346 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged346_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host346 = -58228188779485859264640 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host346).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked347 : score (matrix 8 0x60499b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host347 = matrix 8 0x60499b3 :=
    padded_eq 0x60499b3 Erdos23Certificate103R1H8Core.padding347 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host347 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags347_4, Erdos23Certificate103R1H8Core.tagsOK347_4, Erdos23Certificate103R1H8Core.tagLabelsOK347_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host347 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags347_5, Erdos23Certificate103R1H8Core.tagsOK347_5, Erdos23Certificate103R1H8Core.tagLabelsOK347_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host347 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags347_6, Erdos23Certificate103R1H8Core.tagsOK347_6, Erdos23Certificate103R1H8Core.tagLabelsOK347_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host347 = 2526547993344000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host347).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host347 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged347_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host347 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host347).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host347 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged347_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host347 = -615745142976000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host347).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host347 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged347_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host347 = -2490489850525096454888640 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host347).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host347 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged347_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host347 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host347).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host347 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged347_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host347 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host347).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host347 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged347_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host347 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host347).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host347 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged347_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host347 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host347).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host347 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged347_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host347 = 3856350839902733995084800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host347).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host347 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged347_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host347 = -5600646105405296539161600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host347).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host347 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged347_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host347 = -2317153415038243709875200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host347).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host347 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged347_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host347 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host347).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host347 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged347_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host347 = 1754498793183408466329600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host347).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host347 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged347_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host347 = -904646569536000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host347).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host347 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged347_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host347 = 3180066226466794104614400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host347).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host347 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged347_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host347 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host347).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host347 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged347_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host347 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host347).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host347 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged347_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host347 = -1745888074896472282552320 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host347).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host347 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged347_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host347 = 2656933615519324056871680 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host347).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host347 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged347_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host347 = -358099615019836654648320 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host347).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host347 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged347_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host347 = -58271304980685018225600 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host347).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked348 : score (matrix 8 0x80499b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host348 = matrix 8 0x80499b3 :=
    padded_eq 0x80499b3 Erdos23Certificate103R1H8Core.padding348 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host348 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags348_4, Erdos23Certificate103R1H8Core.tagsOK348_4, Erdos23Certificate103R1H8Core.tagLabelsOK348_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host348 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags348_5, Erdos23Certificate103R1H8Core.tagsOK348_5, Erdos23Certificate103R1H8Core.tagLabelsOK348_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host348 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags348_6, Erdos23Certificate103R1H8Core.tagsOK348_6, Erdos23Certificate103R1H8Core.tagLabelsOK348_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host348 = 2092377791692800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host348).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host348 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged348_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host348 = 195821371392000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host348).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host348 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged348_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host348 = -272092781376000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host348).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host348 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged348_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host348 = -575026909022937807437280 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host348).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host348 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged348_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host348 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host348).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host348 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged348_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host348 = -354941815943620093958400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host348).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host348 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged348_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host348 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host348).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host348 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged348_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host348 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host348).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host348 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged348_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host348 = 610299192135147664780800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host348).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host348 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged348_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host348 = -4790025374843408606668800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host348).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host348 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged348_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host348 = -170928046863314667705600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host348).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host348 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged348_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host348 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host348).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host348 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged348_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host348 = 9971472826997110059609600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host348).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host348 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged348_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host348 = -132746342400000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host348).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host348 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged348_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host348 = -9060442984558602947692800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host348).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host348 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged348_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host348 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host348).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host348 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged348_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host348 = 1488744371818400602060800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host348).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host348 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged348_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host348 = -812827004118465745831680 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host348).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host348 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged348_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host348 = 775718248924126900151040 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host348).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host348 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged348_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host348 = 976369309383729869293440 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host348).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host348 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged348_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host348 = -58228146783034773398880 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host348).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked349 : score (matrix 8 0x84499b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host349 = matrix 8 0x84499b3 :=
    padded_eq 0x84499b3 Erdos23Certificate103R1H8Core.padding349 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host349 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags349_4, Erdos23Certificate103R1H8Core.tagsOK349_4, Erdos23Certificate103R1H8Core.tagLabelsOK349_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host349 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags349_5, Erdos23Certificate103R1H8Core.tagsOK349_5, Erdos23Certificate103R1H8Core.tagLabelsOK349_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host349 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags349_6, Erdos23Certificate103R1H8Core.tagsOK349_6, Erdos23Certificate103R1H8Core.tagLabelsOK349_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host349 = 1655722214208000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host349).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host349 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged349_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host349 = 151816568832000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host349).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host349 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged349_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host349 = -2459375793408000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host349).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host349 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged349_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host349 = -2214492331519147626420480 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host349).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host349 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged349_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host349 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host349).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host349 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged349_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host349 = -1433524964444069877484800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host349).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host349 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged349_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host349 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host349).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host349 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged349_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host349 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host349).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host349 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged349_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host349 = -2137596127867816496006400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host349).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host349 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged349_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host349 = -259561165861944162259200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host349).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host349 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged349_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host349 = -5098902000192000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host349).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host349 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged349_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host349 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host349).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host349 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged349_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host349 = 5253744518593952044032000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host349).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host349 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged349_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host349 = -191099587784674760582400 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host349).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host349 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged349_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host349 = 15267440675078773346995200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host349).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host349 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged349_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host349 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host349).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host349 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged349_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host349 = -5551226716022476910553600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host349).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host349 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged349_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host349 = -717635505680971886586240 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host349).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host349 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged349_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host349 = -768812359562620379038080 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host349).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host349 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged349_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host349 = -1554661793335301956454400 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host349).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host349 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged349_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host349 = -58164368966298664358400 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host349).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked350 : score (matrix 8 0xa0499b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host350 = matrix 8 0xa0499b3 :=
    padded_eq 0xa0499b3 Erdos23Certificate103R1H8Core.padding350 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host350 = 1235231415014400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host350).trans Erdos23Certificate103R1H8Core.value350_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host350 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host350).trans Erdos23Certificate103R1H8Core.value350_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host350 = -1056522816000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host350).trans Erdos23Certificate103R1H8Core.value350_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host350 = -3582767043712188135597600 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host350).trans Erdos23Certificate103R1H8Core.value350_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host350 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host350).trans Erdos23Certificate103R1H8Core.value350_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host350 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host350).trans Erdos23Certificate103R1H8Core.value350_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host350 = 7016427697010544356659200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host350).trans Erdos23Certificate103R1H8Core.value350_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host350 = 1383767728486918779744000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host350).trans Erdos23Certificate103R1H8Core.value350_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host350 = 1364992744885323115276800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host350).trans Erdos23Certificate103R1H8Core.value350_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host350 = -2610227408120543819980800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host350).trans Erdos23Certificate103R1H8Core.value350_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host350 = -673327762258092110121600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host350).trans Erdos23Certificate103R1H8Core.value350_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host350 = -9933437220475554084672000 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host350).trans Erdos23Certificate103R1H8Core.value350_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host350 = 14903621605268382390537600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host350).trans Erdos23Certificate103R1H8Core.value350_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host350 = -5221532555598679027430400 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host350).trans Erdos23Certificate103R1H8Core.value350_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host350 = -3328752749038329251692800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host350).trans Erdos23Certificate103R1H8Core.value350_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host350 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host350).trans Erdos23Certificate103R1H8Core.value350_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host350 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host350).trans Erdos23Certificate103R1H8Core.value350_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host350 = -722455920922557807569280 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host350).trans Erdos23Certificate103R1H8Core.value350_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host350 = 755456728854252739386240 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host350).trans Erdos23Certificate103R1H8Core.value350_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host350 = -644088058062086739585600 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host350).trans Erdos23Certificate103R1H8Core.value350_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host350 = -58147321484209595046240 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host350).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked351 : score (matrix 8 0xe0499b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host351 = matrix 8 0xe0499b3 :=
    padded_eq 0xe0499b3 Erdos23Certificate103R1H8Core.padding351 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host351 = -1777995693619200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host351).trans Erdos23Certificate103R1H8Core.value351_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host351 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host351).trans Erdos23Certificate103R1H8Core.value351_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host351 = -314715502656000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host351).trans Erdos23Certificate103R1H8Core.value351_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host351 = -7947635295282419840944320 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host351).trans Erdos23Certificate103R1H8Core.value351_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host351 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host351).trans Erdos23Certificate103R1H8Core.value351_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host351 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host351).trans Erdos23Certificate103R1H8Core.value351_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host351 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host351).trans Erdos23Certificate103R1H8Core.value351_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host351 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host351).trans Erdos23Certificate103R1H8Core.value351_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host351 = 9571818796884197730547200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host351).trans Erdos23Certificate103R1H8Core.value351_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host351 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host351).trans Erdos23Certificate103R1H8Core.value351_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host351 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host351).trans Erdos23Certificate103R1H8Core.value351_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host351 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host351).trans Erdos23Certificate103R1H8Core.value351_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host351 = -1653526717594873663104000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host351).trans Erdos23Certificate103R1H8Core.value351_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host351 = -2609087110475441643648000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host351).trans Erdos23Certificate103R1H8Core.value351_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host351 = 4805874972963888888614400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host351).trans Erdos23Certificate103R1H8Core.value351_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host351 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host351).trans Erdos23Certificate103R1H8Core.value351_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host351 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host351).trans Erdos23Certificate103R1H8Core.value351_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host351 = -3588347269885202008254720 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host351).trans Erdos23Certificate103R1H8Core.value351_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host351 = 3455416836403118407411200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host351).trans Erdos23Certificate103R1H8Core.value351_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host351 = 0 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host351).trans Erdos23Certificate103R1H8Core.value351_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host351 = -58196983261932129378240 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host351).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked352 : score (matrix 8 0x25b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host352 = matrix 8 0x25b3 :=
    padded_eq 0x25b3 Erdos23Certificate103R1H8Core.padding352 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host352 = 4076781072537600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host352).trans Erdos23Certificate103R1H8Core.value352_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host352 = 655671558144000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host352).trans Erdos23Certificate103R1H8Core.value352_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host352 = 0 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host352).trans Erdos23Certificate103R1H8Core.value352_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host352 = 3412679963369880899951040 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host352).trans Erdos23Certificate103R1H8Core.value352_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host352 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host352).trans Erdos23Certificate103R1H8Core.value352_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host352 = -593438646348490190668800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host352).trans Erdos23Certificate103R1H8Core.value352_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host352 = 21833193625008634283212800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host352).trans Erdos23Certificate103R1H8Core.value352_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host352 = -19054751893870517757849600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host352).trans Erdos23Certificate103R1H8Core.value352_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host352 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host352).trans Erdos23Certificate103R1H8Core.value352_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host352 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host352).trans Erdos23Certificate103R1H8Core.value352_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host352 = -10297349134794990924710400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host352).trans Erdos23Certificate103R1H8Core.value352_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host352 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host352).trans Erdos23Certificate103R1H8Core.value352_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host352 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host352).trans Erdos23Certificate103R1H8Core.value352_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host352 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host352).trans Erdos23Certificate103R1H8Core.value352_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host352 = 856891755496087511270400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host352).trans Erdos23Certificate103R1H8Core.value352_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host352 = -8697251325950736256339200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host352).trans Erdos23Certificate103R1H8Core.value352_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host352 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host352).trans Erdos23Certificate103R1H8Core.value352_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host352 = 689064283361831539261440 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host352).trans Erdos23Certificate103R1H8Core.value352_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host352 = 3612639481462592856691200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host352).trans Erdos23Certificate103R1H8Core.value352_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host352 = 3447773900513024479964160 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host352).trans Erdos23Certificate103R1H8Core.value352_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host352 = -58095361071083559216960 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host352).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked353 : score (matrix 8 0x80025b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host353 = matrix 8 0x80025b3 :=
    padded_eq 0x80025b3 Erdos23Certificate103R1H8Core.padding353 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host353 = 2365446167193600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host353).trans Erdos23Certificate103R1H8Core.value353_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host353 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host353).trans Erdos23Certificate103R1H8Core.value353_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host353 = -2002293512064000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host353).trans Erdos23Certificate103R1H8Core.value353_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host353 = 811496947049880899951040 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host353).trans Erdos23Certificate103R1H8Core.value353_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host353 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host353).trans Erdos23Certificate103R1H8Core.value353_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host353 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host353).trans Erdos23Certificate103R1H8Core.value353_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host353 = 10389588736043415278476800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host353).trans Erdos23Certificate103R1H8Core.value353_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host353 = -24484648649067909375897600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host353).trans Erdos23Certificate103R1H8Core.value353_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host353 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host353).trans Erdos23Certificate103R1H8Core.value353_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host353 = -6917467417494182842291200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host353).trans Erdos23Certificate103R1H8Core.value353_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host353 = -6094359873034597512115200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host353).trans Erdos23Certificate103R1H8Core.value353_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host353 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host353).trans Erdos23Certificate103R1H8Core.value353_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host353 = -34191014594100376553856000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host353).trans Erdos23Certificate103R1H8Core.value353_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host353 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host353).trans Erdos23Certificate103R1H8Core.value353_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host353 = 6182129804392087511270400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host353).trans Erdos23Certificate103R1H8Core.value353_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host353 = -12764555084804651425843200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host353).trans Erdos23Certificate103R1H8Core.value353_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host353 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host353).trans Erdos23Certificate103R1H8Core.value353_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host353 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host353).trans Erdos23Certificate103R1H8Core.value353_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host353 = -177679290086926302240000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host353).trans Erdos23Certificate103R1H8Core.value353_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host353 = -545209091895894201070080 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host353).trans Erdos23Certificate103R1H8Core.value353_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host353 = -67428565857869554523615040 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host353).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked354 : score (matrix 8 0xa5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host354 = matrix 8 0xa5b3 :=
    padded_eq 0xa5b3 Erdos23Certificate103R1H8Core.padding354 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host354 = 6496872487833600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host354).trans Erdos23Certificate103R1H8Core.value354_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host354 = 283830976512000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host354).trans Erdos23Certificate103R1H8Core.value354_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host354 = 584895792672000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host354).trans Erdos23Certificate103R1H8Core.value354_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host354 = 3117128180478759428847360 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host354).trans Erdos23Certificate103R1H8Core.value354_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host354 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host354).trans Erdos23Certificate103R1H8Core.value354_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host354 = 32901070635445474934400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host354).trans Erdos23Certificate103R1H8Core.value354_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host354 = 9342195824242798725772800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host354).trans Erdos23Certificate103R1H8Core.value354_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host354 = -7438754294011246873017600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host354).trans Erdos23Certificate103R1H8Core.value354_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host354 = 607718956740239343225600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host354).trans Erdos23Certificate103R1H8Core.value354_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host354 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host354).trans Erdos23Certificate103R1H8Core.value354_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host354 = -2845737952435944654048000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host354).trans Erdos23Certificate103R1H8Core.value354_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host354 = -4395253075469417785881600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host354).trans Erdos23Certificate103R1H8Core.value354_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host354 = -2004324781491189568339200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host354).trans Erdos23Certificate103R1H8Core.value354_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host354 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host354).trans Erdos23Certificate103R1H8Core.value354_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host354 = -1920470582894049090316800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host354).trans Erdos23Certificate103R1H8Core.value354_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host354 = -809271695108667703132800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host354).trans Erdos23Certificate103R1H8Core.value354_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host354 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host354).trans Erdos23Certificate103R1H8Core.value354_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host354 = 42423893833442490160320 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host354).trans Erdos23Certificate103R1H8Core.value354_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host354 = -932307970904465966356800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host354).trans Erdos23Certificate103R1H8Core.value354_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host354 = -220034863432510329788160 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host354).trans Erdos23Certificate103R1H8Core.value354_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host354 = -58188032799206507940480 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host354).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked355 : score (matrix 8 0x20a5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host355 = matrix 8 0x20a5b3 :=
    padded_eq 0x20a5b3 Erdos23Certificate103R1H8Core.padding355 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host355 = 7995189728448000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host355).trans Erdos23Certificate103R1H8Core.value355_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host355 = 239826173952000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host355).trans Erdos23Certificate103R1H8Core.value355_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host355 = 103915496160000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host355).trans Erdos23Certificate103R1H8Core.value355_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host355 = 2871557322429105170400480 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host355).trans Erdos23Certificate103R1H8Core.value355_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host355 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host355).trans Erdos23Certificate103R1H8Core.value355_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host355 = -639712394638865716243200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host355).trans Erdos23Certificate103R1H8Core.value355_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host355 = 9409146814513482572678400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host355).trans Erdos23Certificate103R1H8Core.value355_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host355 = -8612970038777073907526400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host355).trans Erdos23Certificate103R1H8Core.value355_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host355 = -6198400643915281639276800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host355).trans Erdos23Certificate103R1H8Core.value355_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host355 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host355).trans Erdos23Certificate103R1H8Core.value355_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host355 = 1872828191808000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host355).trans Erdos23Certificate103R1H8Core.value355_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host355 = 565886199548555158118400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host355).trans Erdos23Certificate103R1H8Core.value355_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host355 = -3775933042082424704505600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host355).trans Erdos23Certificate103R1H8Core.value355_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host355 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host355).trans Erdos23Certificate103R1H8Core.value355_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host355 = 2058986543886519727104000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host355).trans Erdos23Certificate103R1H8Core.value355_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host355 = -640887137823935038003200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host355).trans Erdos23Certificate103R1H8Core.value355_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host355 = -807008889945600000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host355).trans Erdos23Certificate103R1H8Core.value355_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host355 = 408588140360138882757120 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host355).trans Erdos23Certificate103R1H8Core.value355_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host355 = -2730543433611823607073600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host355).trans Erdos23Certificate103R1H8Core.value355_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host355 = -2178695312040069965949120 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host355).trans Erdos23Certificate103R1H8Core.value355_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host355 = -58226281729273067519520 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host355).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked356 : score (matrix 8 0x40a5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host356 = matrix 8 0x40a5b3 :=
    padded_eq 0x40a5b3 Erdos23Certificate103R1H8Core.padding356 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host356 = 7847250625382400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host356).trans Erdos23Certificate103R1H8Core.value356_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host356 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host356).trans Erdos23Certificate103R1H8Core.value356_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host356 = 1051031018304000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host356).trans Erdos23Certificate103R1H8Core.value356_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host356 = 2836322520941338160045760 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host356).trans Erdos23Certificate103R1H8Core.value356_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host356 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host356).trans Erdos23Certificate103R1H8Core.value356_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host356 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host356).trans Erdos23Certificate103R1H8Core.value356_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host356 = 2605658431776621171033600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host356).trans Erdos23Certificate103R1H8Core.value356_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host356 = -6645183605407207504569600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host356).trans Erdos23Certificate103R1H8Core.value356_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host356 = 9081837043357871218118400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host356).trans Erdos23Certificate103R1H8Core.value356_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host356 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host356).trans Erdos23Certificate103R1H8Core.value356_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host356 = 2927829748032000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host356).trans Erdos23Certificate103R1H8Core.value356_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host356 = -10185730485281561340288000 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host356).trans Erdos23Certificate103R1H8Core.value356_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host356 = -3844244083092226560518400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host356).trans Erdos23Certificate103R1H8Core.value356_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host356 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host356).trans Erdos23Certificate103R1H8Core.value356_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host356 = -2868972518321480272896000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host356).trans Erdos23Certificate103R1H8Core.value356_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host356 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host356).trans Erdos23Certificate103R1H8Core.value356_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host356 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host356).trans Erdos23Certificate103R1H8Core.value356_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host356 = -686692421665688921433600 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host356).trans Erdos23Certificate103R1H8Core.value356_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host356 = 823182753889589810380800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host356).trans Erdos23Certificate103R1H8Core.value356_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host356 = -3000618104148086820080640 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host356).trans Erdos23Certificate103R1H8Core.value356_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host356 = -58329076232431060207680 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host356).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked357 : score (matrix 8 0x100a5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host357 = matrix 8 0x100a5b3 :=
    padded_eq 0x100a5b3 Erdos23Certificate103R1H8Core.padding357 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host357 = 5386851648230400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host357).trans Erdos23Certificate103R1H8Core.value357_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host357 = 239826173952000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host357).trans Erdos23Certificate103R1H8Core.value357_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host357 = -65761735392000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host357).trans Erdos23Certificate103R1H8Core.value357_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host357 = 2871557322429105170400480 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host357).trans Erdos23Certificate103R1H8Core.value357_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host357 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host357).trans Erdos23Certificate103R1H8Core.value357_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host357 = 2007854417571188450227200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host357).trans Erdos23Certificate103R1H8Core.value357_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host357 = -542281479068655681177600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host357).trans Erdos23Certificate103R1H8Core.value357_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host357 = -8383267422715006949184000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host357).trans Erdos23Certificate103R1H8Core.value357_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host357 = -1138154737271521313548800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host357).trans Erdos23Certificate103R1H8Core.value357_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host357 = -1048679643352468241433600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host357).trans Erdos23Certificate103R1H8Core.value357_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host357 = 2927829748032000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host357).trans Erdos23Certificate103R1H8Core.value357_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host357 = 4838101449877124406489600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host357).trans Erdos23Certificate103R1H8Core.value357_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host357 = -1319031102138905659795200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host357).trans Erdos23Certificate103R1H8Core.value357_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host357 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host357).trans Erdos23Certificate103R1H8Core.value357_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host357 = -4236176878577480272896000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host357).trans Erdos23Certificate103R1H8Core.value357_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host357 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host357).trans Erdos23Certificate103R1H8Core.value357_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host357 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host357).trans Erdos23Certificate103R1H8Core.value357_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host357 = -258599240820724860094080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host357).trans Erdos23Certificate103R1H8Core.value357_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host357 = -543859211517307060296000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host357).trans Erdos23Certificate103R1H8Core.value357_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host357 = -794466493988443732679040 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host357).trans Erdos23Certificate103R1H8Core.value357_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host357 = -58257184750695743987040 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host357).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked358 : score (matrix 8 0x200a5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host358 = matrix 8 0x200a5b3 :=
    padded_eq 0x200a5b3 Erdos23Certificate103R1H8Core.padding358 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host358 = 3757694380876800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host358).trans Erdos23Certificate103R1H8Core.value358_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host358 = 239826173952000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host358).trans Erdos23Certificate103R1H8Core.value358_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host358 = 28829460000000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host358).trans Erdos23Certificate103R1H8Core.value358_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host358 = 1677607974477608396788800 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host358).trans Erdos23Certificate103R1H8Core.value358_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host358 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host358).trans Erdos23Certificate103R1H8Core.value358_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host358 = -384083107752298637318400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host358).trans Erdos23Certificate103R1H8Core.value358_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host358 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host358).trans Erdos23Certificate103R1H8Core.value358_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host358 = -13671299012412847159065600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host358).trans Erdos23Certificate103R1H8Core.value358_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host358 = 371133463626221529254400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host358).trans Erdos23Certificate103R1H8Core.value358_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host358 = 22628810353381559981193600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host358).trans Erdos23Certificate103R1H8Core.value358_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host358 = -3194785679756126268528000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host358).trans Erdos23Certificate103R1H8Core.value358_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host358 = -4227367639498323496473600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host358).trans Erdos23Certificate103R1H8Core.value358_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host358 = -6025950804114563775206400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host358).trans Erdos23Certificate103R1H8Core.value358_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host358 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host358).trans Erdos23Certificate103R1H8Core.value358_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host358 = -1577449227637781910633600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host358).trans Erdos23Certificate103R1H8Core.value358_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host358 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host358).trans Erdos23Certificate103R1H8Core.value358_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host358 = 185555986626110736614400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host358).trans Erdos23Certificate103R1H8Core.value358_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host358 = 140925540401292767326080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host358).trans Erdos23Certificate103R1H8Core.value358_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host358 = 249748343581749751627200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host358).trans Erdos23Certificate103R1H8Core.value358_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host358 = -257386933674471651295680 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host358).trans Erdos23Certificate103R1H8Core.value358_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host358 = -58190727923069735716800 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host358).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked359 : score (matrix 8 0x400a5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host359 = matrix 8 0x400a5b3 :=
    padded_eq 0x400a5b3 Erdos23Certificate103R1H8Core.padding359 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host359 = 7253205378393600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host359).trans Erdos23Certificate103R1H8Core.value359_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host359 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host359).trans Erdos23Certificate103R1H8Core.value359_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host359 = 804988701600000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host359).trans Erdos23Certificate103R1H8Core.value359_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host359 = 1683868621675536696126720 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host359).trans Erdos23Certificate103R1H8Core.value359_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host359 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host359).trans Erdos23Certificate103R1H8Core.value359_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host359 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host359).trans Erdos23Certificate103R1H8Core.value359_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host359 = 10576593783499685059209600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host359).trans Erdos23Certificate103R1H8Core.value359_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host359 = 2340212448041915145580800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host359).trans Erdos23Certificate103R1H8Core.value359_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host359 = 587370514930836629817600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host359).trans Erdos23Certificate103R1H8Core.value359_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host359 = 29977464064641314860800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host359).trans Erdos23Certificate103R1H8Core.value359_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host359 = -132522451607785720867200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host359).trans Erdos23Certificate103R1H8Core.value359_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host359 = -16916543180649286487827200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host359).trans Erdos23Certificate103R1H8Core.value359_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host359 = -1532938401159836493427200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host359).trans Erdos23Certificate103R1H8Core.value359_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host359 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host359).trans Erdos23Certificate103R1H8Core.value359_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host359 = -1577449227637781910633600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host359).trans Erdos23Certificate103R1H8Core.value359_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host359 = -1299569829674105360937600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host359).trans Erdos23Certificate103R1H8Core.value359_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host359 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host359).trans Erdos23Certificate103R1H8Core.value359_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host359 = -414531095927445831578880 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host359).trans Erdos23Certificate103R1H8Core.value359_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host359 = -276754639539862982986560 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host359).trans Erdos23Certificate103R1H8Core.value359_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host359 = -1184183098701456438309120 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host359).trans Erdos23Certificate103R1H8Core.value359_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host359 = -58275012691346380971840 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host359).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow345 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[345 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked345
  · exact checked346
  · exact checked347
  · exact checked348
  · exact checked349
  · exact checked350
  · exact checked351
  · exact checked352
  · exact checked353
  · exact checked354
  · exact checked355
  · exact checked356
  · exact checked357
  · exact checked358
  · exact checked359
end Erdos23Certificate103R1H8
