import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8CoreTaggedHost270
import Erdos23Certificate103R1H8CoreTaggedHost271
import Erdos23Certificate103R1H8CoreTaggedHost272
import Erdos23Certificate103R1H8CoreTaggedHost273
import Erdos23Certificate103R1H8CoreTaggedHost274
import Erdos23Certificate103R1H8CoreTaggedHost275
import Erdos23Certificate103R1H8CoreTaggedHost276
import Erdos23Certificate103R1H8CoreTaggedHost277
import Erdos23Certificate103R1H8CoreTaggedHost278
import Erdos23Certificate103R1H8CoreTaggedHost279
import Erdos23Certificate103R1H8CoreTaggedHost280
import Erdos23Certificate103R1H8CoreTaggedHost281
import Erdos23Certificate103R1H8CoreTaggedHost282
import Erdos23Certificate103R1H8CoreTaggedHost283
import Erdos23Certificate103R1H8CoreTaggedHost284

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked270 : score (matrix 8 0x1024873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host270 = matrix 8 0x1024873 :=
    padded_eq 0x1024873 Erdos23Certificate103R1H8Core.padding270 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host270 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags270_4, Erdos23Certificate103R1H8Core.tagsOK270_4, Erdos23Certificate103R1H8Core.tagLabelsOK270_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host270 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags270_5, Erdos23Certificate103R1H8Core.tagsOK270_5, Erdos23Certificate103R1H8Core.tagLabelsOK270_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host270 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags270_6, Erdos23Certificate103R1H8Core.tagsOK270_6, Erdos23Certificate103R1H8Core.tagLabelsOK270_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host270 = 852834283084800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host270).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host270 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged270_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host270 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host270).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host270 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged270_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host270 = 341166694656000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host270).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host270 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged270_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host270 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host270).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host270 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged270_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host270 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host270).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host270 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged270_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host270 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host270).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host270 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged270_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host270 = -10328464882067998914144000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host270).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host270 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged270_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host270 = -9335890401957911322892800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host270).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host270 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged270_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host270 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host270).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host270 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged270_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host270 = 24542539851012742290067200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host270).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host270 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged270_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host270 = -908786313980154354528000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host270).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host270 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged270_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host270 = -9388125071279241075993600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host270).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host270 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged270_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host270 = 4816248679968124808102400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host270).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host270 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged270_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host270 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host270).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host270 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged270_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host270 = -4169095803215167460198400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host270).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host270 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged270_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host270 = 2136747900152796449126400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host270).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host270 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged270_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host270 = 1718152482887308808582400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host270).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host270 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged270_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host270 = -414542245608814798268160 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host270).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host270 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged270_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host270 = 1083392832383947758782400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host270).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host270 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged270_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host270 = -1004479784786687935401600 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host270).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host270 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged270_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host270 = -58301778750255746765760 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host270).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked271 : score (matrix 8 0x2024873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host271 = matrix 8 0x2024873 :=
    padded_eq 0x2024873 Erdos23Certificate103R1H8Core.padding271 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host271 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags271_4, Erdos23Certificate103R1H8Core.tagsOK271_4, Erdos23Certificate103R1H8Core.tagLabelsOK271_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host271 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags271_5, Erdos23Certificate103R1H8Core.tagsOK271_5, Erdos23Certificate103R1H8Core.tagLabelsOK271_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host271 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags271_6, Erdos23Certificate103R1H8Core.tagsOK271_6, Erdos23Certificate103R1H8Core.tagLabelsOK271_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host271 = -2134245705292800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host271).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host271 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged271_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host271 = 283830976512000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host271).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host271 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged271_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host271 = -14381997408000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host271).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host271 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged271_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host271 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host271).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host271 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged271_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host271 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host271).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host271 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged271_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host271 = -225525517521224423232000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host271).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host271 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged271_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host271 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host271).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host271 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged271_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host271 = 74073413752457852678400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host271).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host271 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged271_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host271 = 2263813989370579592812800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host271).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host271 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged271_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host271 = 9411128121378374508067200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host271).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host271 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged271_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host271 = -905423083109094312633600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host271).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host271 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged271_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host271 = -4970722026465464199091200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host271).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host271 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged271_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host271 = -6553663880048581206528000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host271).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host271 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged271_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host271 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host271).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host271 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged271_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host271 = -1116645501494968813900800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host271).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host271 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged271_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host271 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host271).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host271 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged271_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host271 = 3054962083763717124307200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host271).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host271 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged271_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host271 = -229489633491186718254720 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host271).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host271 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged271_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host271 = 125718714980858299986720 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host271).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host271 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged271_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host271 = 878336417651385163818240 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host271).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host271 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged271_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host271 = -58233627421947131969760 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host271).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked272 : score (matrix 8 0x4024873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host272 = matrix 8 0x4024873 :=
    padded_eq 0x4024873 Erdos23Certificate103R1H8Core.padding272 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host272 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags272_4, Erdos23Certificate103R1H8Core.tagsOK272_4, Erdos23Certificate103R1H8Core.tagLabelsOK272_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host272 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags272_5, Erdos23Certificate103R1H8Core.tagsOK272_5, Erdos23Certificate103R1H8Core.tagLabelsOK272_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host272 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags272_6, Erdos23Certificate103R1H8Core.tagsOK272_6, Erdos23Certificate103R1H8Core.tagLabelsOK272_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host272 = 489777444864000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host272).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host272 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged272_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host272 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host272).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host272 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged272_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host272 = 129932275200000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host272).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host272 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged272_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host272 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host272).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host272 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged272_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host272 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host272).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host272 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged272_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host272 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host272).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host272 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged272_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host272 = 5097805126146105662592000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host272).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host272 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged272_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host272 = -18071640634988419010208000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host272).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host272 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged272_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host272 = 4209581743304910394464000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host272).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host272 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged272_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host272 = -61366224818178898790400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host272).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host272 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged272_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host272 = 5243453148117225570336000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host272).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host272 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged272_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host272 = 5274401078829803020876800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host272).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host272 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged272_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host272 = -6278405549550035499302400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host272).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host272 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged272_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host272 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host272).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host272 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged272_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host272 = -1186524164097586989158400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host272).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host272 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged272_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host272 = -4727213218304916616684800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host272).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host272 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged272_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host272 = -4091167735772777167507200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host272).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host272 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged272_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host272 = -265495731907881961393920 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host272).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host272 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged272_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host272 = -203648953730038697174400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host272).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host272 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged272_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host272 = -1815072531498170682326400 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host272).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host272 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged272_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host272 = -16255583928205960874277120 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host272).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked273 : score (matrix 8 0x8024873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host273 = matrix 8 0x8024873 :=
    padded_eq 0x8024873 Erdos23Certificate103R1H8Core.padding273 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host273 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags273_4, Erdos23Certificate103R1H8Core.tagsOK273_4, Erdos23Certificate103R1H8Core.tagLabelsOK273_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host273 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags273_5, Erdos23Certificate103R1H8Core.tagsOK273_5, Erdos23Certificate103R1H8Core.tagLabelsOK273_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host273 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags273_6, Erdos23Certificate103R1H8Core.tagsOK273_6, Erdos23Certificate103R1H8Core.tagLabelsOK273_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host273 = -2015731791936000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host273).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host273 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged273_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host273 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host273).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host273 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged273_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host273 = -517295001984000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host273).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host273 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged273_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host273 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host273).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host273 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged273_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host273 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host273).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host273 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged273_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host273 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host273).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host273 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged273_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host273 = -1598677337240369373283200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host273).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host273 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged273_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host273 = -4374234337826895811171200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host273).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host273 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged273_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host273 = 3029189063323447120536000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host273).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host273 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged273_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host273 = 10604488006228398016305600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host273).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host273 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged273_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host273 = 9511112165242621104000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host273).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host273 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged273_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host273 = -2528251929554351560358400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host273).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host273 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged273_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host273 = 1615145722279807918118400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host273).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host273 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged273_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host273 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host273).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host273 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged273_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host273 = 1983400615974482385609600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host273).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host273 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged273_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host273 = -1412629201022318559619200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host273).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host273 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged273_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host273 = -4307687685671050398153600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host273).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host273 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged273_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host273 = -65448606751698839706240 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host273).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host273 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged273_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host273 = -270459216687103439888640 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host273).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host273 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged273_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host273 = -209469440936029117717440 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host273).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host273 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged273_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host273 = -58150029638439038224320 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host273).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked274 : score (matrix 8 0x34873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host274 = matrix 8 0x34873 :=
    padded_eq 0x34873 Erdos23Certificate103R1H8Core.padding274 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host274 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags274_4, Erdos23Certificate103R1H8Core.tagsOK274_4, Erdos23Certificate103R1H8Core.tagLabelsOK274_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host274 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags274_5, Erdos23Certificate103R1H8Core.tagsOK274_5, Erdos23Certificate103R1H8Core.tagLabelsOK274_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host274 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags274_6, Erdos23Certificate103R1H8Core.tagsOK274_6, Erdos23Certificate103R1H8Core.tagLabelsOK274_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host274 = 5306042437056000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host274).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host274 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged274_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host274 = 283830976512000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host274).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host274 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged274_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host274 = 866830254240000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host274).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host274 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged274_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host274 = 467524291789172091342240 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host274).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host274 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged274_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host274 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host274).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host274 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged274_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host274 = -1657083797042877050678400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host274).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host274 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged274_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host274 = 3151495898269160545353600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host274).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host274 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged274_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host274 = -52524341368310456841600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host274).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host274 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged274_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host274 = -129818049233510801289600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host274).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host274 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged274_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host274 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host274).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host274 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged274_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host274 = 4755347573081073532473600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host274).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host274 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged274_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host274 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host274).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host274 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged274_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host274 = -8041524386969491593926400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host274).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host274 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged274_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host274 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host274).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host274 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged274_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host274 = -4508809516118197629446400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host274).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host274 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged274_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host274 = 1736945753578649575228800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host274).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host274 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged274_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host274 = -1966321512995216318323200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host274).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host274 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged274_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host274 = 147311761349745284124480 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host274).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host274 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged274_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host274 = -831962984950263197541120 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host274).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host274 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged274_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host274 = 414453251896421399926080 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host274).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host274 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged274_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host274 = -58262390905644619597920 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host274).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked275 : score (matrix 8 0x234873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host275 = matrix 8 0x234873 :=
    padded_eq 0x234873 Erdos23Certificate103R1H8Core.padding275 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host275 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags275_4, Erdos23Certificate103R1H8Core.tagsOK275_4, Erdos23Certificate103R1H8Core.tagLabelsOK275_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host275 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags275_5, Erdos23Certificate103R1H8Core.tagsOK275_5, Erdos23Certificate103R1H8Core.tagLabelsOK275_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host275 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags275_6, Erdos23Certificate103R1H8Core.tagsOK275_6, Erdos23Certificate103R1H8Core.tagLabelsOK275_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host275 = 6669609040166400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host275).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host275 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged275_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host275 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host275).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host275 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged275_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host275 = 1054398125952000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host275).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host275 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged275_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host275 = 323317249363460019590880 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host275).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host275 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged275_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host275 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host275).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host275 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged275_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host275 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host275).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host275 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged275_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host275 = 8974142120520148960339200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host275).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host275 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged275_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host275 = -821851790537618665689600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host275).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host275 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged275_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host275 = 6585621817772565125078400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host275).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host275 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged275_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host275 = -740887067485498823424000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host275).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host275 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged275_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host275 = 936414095904000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host275).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host275 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged275_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host275 = -7521720197295708570643200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host275).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host275 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged275_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host275 = -6195823502563481286729600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host275).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host275 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged275_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host275 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host275).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host275 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged275_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host275 = -7718789432079152881804800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host275).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host275 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged275_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host275 = 1410602592545554119091200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host275).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host275 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged275_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host275 = -567052575856202305324800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host275).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host275 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged275_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host275 = 872685843547105296525120 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host275).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host275 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged275_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host275 = -1534705173979816709449920 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host275).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host275 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged275_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host275 = -1784252232554001809756160 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host275).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host275 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged275_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host275 = -58291086580247532197280 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host275).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked276 : score (matrix 8 0x434873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host276 = matrix 8 0x434873 :=
    padded_eq 0x434873 Erdos23Certificate103R1H8Core.padding276 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host276 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags276_4, Erdos23Certificate103R1H8Core.tagsOK276_4, Erdos23Certificate103R1H8Core.tagLabelsOK276_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host276 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags276_5, Erdos23Certificate103R1H8Core.tagsOK276_5, Erdos23Certificate103R1H8Core.tagLabelsOK276_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host276 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags276_6, Erdos23Certificate103R1H8Core.tagsOK276_6, Erdos23Certificate103R1H8Core.tagLabelsOK276_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host276 = 6846781158489600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host276).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host276 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged276_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host276 = 239826173952000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host276).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host276 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged276_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host276 = 107282603808000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host276).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host276 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged276_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host276 = 284401916954712888163680 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host276).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host276 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged276_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host276 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host276).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host276 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged276_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host276 = -1857197646310481192294400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host276).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host276 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged276_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host276 = -1782886864084537685644800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host276).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host276 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged276_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host276 = -6954817531027217402966400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host276).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host276 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged276_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host276 = -655612961182209316771200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host276).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host276 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged276_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host276 = 3823783189913979606182400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host276).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host276 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged276_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host276 = -496929091680000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host276).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host276 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged276_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host276 = 2675643358887566162784000 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host276).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host276 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged276_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host276 = 3025926090106635880051200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host276).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host276 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged276_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host276 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host276).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host276 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged276_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host276 = -978895308015066541708800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host276).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host276 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged276_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host276 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host276).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host276 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged276_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host276 = -2773330402940816318323200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host276).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host276 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged276_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host276 = 1190861660974895557918080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host276).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host276 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged276_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host276 = -1870516447298726730141120 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host276).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host276 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged276_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host276 = -882592257932460606513600 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host276).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host276 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged276_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host276 = -58272357384125699264160 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host276).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked277 : score (matrix 8 0x834873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host277 = matrix 8 0x834873 :=
    padded_eq 0x834873 Erdos23Certificate103R1H8Core.padding277 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host277 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags277_4, Erdos23Certificate103R1H8Core.tagsOK277_4, Erdos23Certificate103R1H8Core.tagLabelsOK277_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host277 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags277_5, Erdos23Certificate103R1H8Core.tagsOK277_5, Erdos23Certificate103R1H8Core.tagLabelsOK277_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host277 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags277_6, Erdos23Certificate103R1H8Core.tagsOK277_6, Erdos23Certificate103R1H8Core.tagLabelsOK277_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host277 = 3337722215654400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host277).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host277 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged277_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host277 = 239826173952000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host277).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host277 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged277_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host277 = -804238433856000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host277).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host277 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged277_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host277 = 284401916954712888163680 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host277).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host277 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged277_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host277 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host277).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host277 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged277_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host277 = -1274401942224987357907200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host277).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host277 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged277_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host277 = -7125678651853146643603200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host277).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host277 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged277_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host277 = 2405281229017794140716800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host277).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host277 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged277_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host277 = -1306614374609510801289600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host277).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host277 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged277_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host277 = 52746943758384320870400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host277).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host277 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged277_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host277 = 1173782033529757423084800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host277).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host277 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged277_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host277 = 2706271359678900231724800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host277).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host277 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged277_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host277 = -3819182127017267123049600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host277).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host277 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged277_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host277 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host277).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host277 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged277_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host277 = -1169565856714268223436800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host277).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host277 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged277_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host277 = 2174145544796938552454400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host277).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host277 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged277_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host277 = 4555143619210842194764800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host277).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host277 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged277_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host277 = -404416302743797294910400 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host277).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host277 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged277_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host277 = -392053587038893664953440 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host277).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host277 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged277_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host277 = -691499745618943167269760 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host277).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host277 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged277_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host277 = -58329985123084524640320 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host277).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked278 : score (matrix 8 0xc34873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host278 = matrix 8 0xc34873 :=
    padded_eq 0xc34873 Erdos23Certificate103R1H8Core.padding278 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host278 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags278_4, Erdos23Certificate103R1H8Core.tagsOK278_4, Erdos23Certificate103R1H8Core.tagLabelsOK278_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host278 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags278_5, Erdos23Certificate103R1H8Core.tagsOK278_5, Erdos23Certificate103R1H8Core.tagLabelsOK278_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host278 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags278_6, Erdos23Certificate103R1H8Core.tagsOK278_6, Erdos23Certificate103R1H8Core.tagLabelsOK278_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host278 = 4911295487040000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host278).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host278 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged278_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host278 = 195821371392000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host278).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host278 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged278_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host278 = -2215539989568000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host278).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host278 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged278_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host278 = -687704309234084955520320 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host278).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host278 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged278_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host278 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host278).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host278 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged278_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host278 = 1141481729879101585987200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host278).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host278 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged278_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host278 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host278).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host278 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged278_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host278 = -3602210465388532092912000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host278).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host278 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged278_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host278 = -2278933557685551758793600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host278).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host278 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged278_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host278 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host278).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host278 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged278_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host278 = 830013707437167537504000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host278).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host278 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged278_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host278 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host278).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host278 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged278_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host278 = -6106347723263446406246400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host278).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host278 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged278_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host278 = -91179321944674760582400 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host278).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host278 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged278_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host278 = 10321427352059137621324800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host278).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host278 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged278_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host278 = -2190091306141421161488000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host278).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host278 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged278_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host278 = 3748404850273500817824000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host278).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host278 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged278_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host278 = -1140637863627739175474880 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host278).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host278 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged278_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host278 = -1422732043147884056038080 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host278).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host278 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged278_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host278 = -1471348010475276742530240 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host278).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host278 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged278_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host278 = -58280092395703546945920 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host278).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked279 : score (matrix 8 0x1034873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host279 = matrix 8 0x1034873 :=
    padded_eq 0x1034873 Erdos23Certificate103R1H8Core.padding279 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host279 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags279_4, Erdos23Certificate103R1H8Core.tagsOK279_4, Erdos23Certificate103R1H8Core.tagLabelsOK279_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host279 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags279_5, Erdos23Certificate103R1H8Core.tagsOK279_5, Erdos23Certificate103R1H8Core.tagLabelsOK279_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host279 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags279_6, Erdos23Certificate103R1H8Core.tagsOK279_6, Erdos23Certificate103R1H8Core.tagLabelsOK279_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host279 = 5069684788070400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host279).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host279 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged279_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host279 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host279).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host279 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged279_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host279 = 240558177984000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host279).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host279 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged279_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host279 = 323317249363460019590880 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host279).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host279 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged279_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host279 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host279).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host279 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged279_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host279 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host279).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host279 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged279_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host279 = -1025884584364372407129600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host279).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host279 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged279_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host279 = 3385277041250780181763200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host279).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host279 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged279_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host279 = -154974585789635930467200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host279).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host279 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged279_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host279 = -2334437884312606948910400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host279).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host279 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged279_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host279 = 1673786784865922822736000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host279).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host279 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged279_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host279 = -4511636580392418923193600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host279).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host279 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged279_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host279 = -6607135153407992357548800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host279).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host279 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged279_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host279 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host279).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host279 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged279_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host279 = 1680405018984354095510400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host279).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host279 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged279_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host279 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host279).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host279 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged279_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host279 = 2995822058205020625763200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host279).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host279 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged279_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host279 = 354937660962628450820160 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host279).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host279 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged279_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host279 = -360585178022327204601120 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host279).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host279 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged279_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host279 = -787429331268314914430400 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host279).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host279 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged279_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host279 = -58294517871102490097280 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host279).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked280 : score (matrix 8 0x1234873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host280 = matrix 8 0x1234873 :=
    padded_eq 0x1234873 Erdos23Certificate103R1H8Core.padding280 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host280 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags280_4, Erdos23Certificate103R1H8Core.tagsOK280_4, Erdos23Certificate103R1H8Core.tagLabelsOK280_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host280 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags280_5, Erdos23Certificate103R1H8Core.tagsOK280_5, Erdos23Certificate103R1H8Core.tagLabelsOK280_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host280 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags280_6, Erdos23Certificate103R1H8Core.tagsOK280_6, Erdos23Certificate103R1H8Core.tagLabelsOK280_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host280 = 6115043353881600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host280).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host280 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged280_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host280 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host280).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host280 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged280_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host280 = 608345601792000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host280).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host280 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged280_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host280 = 235139504621338160045760 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host280).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host280 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged280_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host280 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host280).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host280 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged280_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host280 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host280).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host280 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged280_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host280 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host280).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host280 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged280_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host280 = -4013154389940895509408000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host280).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host280 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged280_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host280 = 2089669092643322732448000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host280).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host280 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged280_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host280 = 5672085132137860675612800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host280).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host280 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged280_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host280 = 1554541180416000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host280).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host280 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged280_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host280 = -6320755815452226211507200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host280).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host280 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged280_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host280 = -9953450896746517738099200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host280).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host280 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged280_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host280 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host280).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host280 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged280_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host280 = 6590100603951213755558400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host280).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host280 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged280_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host280 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host280).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host280 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged280_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host280 = -1498542122846158434086400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host280).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host280 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged280_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host280 = -204183772051189425513600 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host280).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host280 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged280_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host280 = -768746994637955420288640 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host280).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host280 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged280_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host280 = -164303206317884209424640 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host280).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host280 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged280_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host280 = -58212728549491624662720 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host280).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked281 : score (matrix 8 0x2034873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host281 = matrix 8 0x2034873 :=
    padded_eq 0x2034873 Erdos23Certificate103R1H8Core.padding281 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host281 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags281_4, Erdos23Certificate103R1H8Core.tagsOK281_4, Erdos23Certificate103R1H8Core.tagLabelsOK281_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host281 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags281_5, Erdos23Certificate103R1H8Core.tagsOK281_5, Erdos23Certificate103R1H8Core.tagLabelsOK281_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host281 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags281_6, Erdos23Certificate103R1H8Core.tagsOK281_6, Erdos23Certificate103R1H8Core.tagLabelsOK281_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host281 = 673452927936000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host281).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host281 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged281_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host281 = 239826173952000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host281).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host281 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged281_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host281 = -369013726368000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host281).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host281 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged281_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host281 = -833067216370827908657760 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host281).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host281 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged281_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host281 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host281).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host281 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged281_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host281 = -1300865347827127787347200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host281).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host281 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged281_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host281 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host281).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host281 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged281_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host281 = -5442697678577142174508800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host281).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host281 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged281_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host281 = 11730318425240714349364800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host281).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host281 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged281_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host281 = 642819317323338420422400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host281).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host281 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged281_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host281 = 6112990770217746128985600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host281).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host281 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged281_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host281 = 705600468061617301401600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host281).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host281 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged281_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host281 = -7104721760685628687526400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host281).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host281 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged281_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host281 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host281).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host281 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged281_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host281 = -6873556988613883143628800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host281).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host281 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged281_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host281 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host281).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host281 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged281_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host281 = 1240223716086839091763200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host281).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host281 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged281_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host281 = -59281544982719960017920 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host281).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host281 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged281_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host281 = -650494575300576912334080 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host281).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host281 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged281_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host281 = 1230186577958522960273280 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host281).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host281 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged281_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host281 = -58280461949128321810080 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host281).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked282 : score (matrix 8 0x2434873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host282 = matrix 8 0x2434873 :=
    padded_eq 0x2434873 Erdos23Certificate103R1H8Core.padding282 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host282 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags282_4, Erdos23Certificate103R1H8Core.tagsOK282_4, Erdos23Certificate103R1H8Core.tagLabelsOK282_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host282 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags282_5, Erdos23Certificate103R1H8Core.tagsOK282_5, Erdos23Certificate103R1H8Core.tagLabelsOK282_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host282 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags282_6, Erdos23Certificate103R1H8Core.tagsOK282_6, Erdos23Certificate103R1H8Core.tagLabelsOK282_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host282 = 3005726690764800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host282).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host282 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged282_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host282 = 195821371392000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host282).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host282 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged282_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host282 = -1997041083360000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host282).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host282 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged282_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host282 = -2032379182410574223672640 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host282).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host282 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged282_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host282 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host282).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host282 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged282_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host282 = -2252379997906360507392000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host282).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host282 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged282_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host282 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host282).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host282 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged282_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host282 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host282).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host282 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged282_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host282 = 244490796897261911424000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host282).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host282 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged282_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host282 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host282).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host282 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged282_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host282 = -6369946773120000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host282).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host282 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged282_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host282 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host282).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host282 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged282_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host282 = 19487902677865194126528000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host282).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host282 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged282_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host282 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host282).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host282 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged282_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host282 = 2853358842934775764684800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host282).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host282 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged282_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host282 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host282).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host282 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged282_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host282 = -8743473409012157395814400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host282).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host282 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged282_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host282 = 631353886042669068044160 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host282).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host282 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged282_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host282 = -2528097094138690740829440 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host282).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host282 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged282_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host282 = -2553592426479761925423360 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host282).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host282 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged282_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host282 = -58255700530843922450880 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host282).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked283 : score (matrix 8 0x2834873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host283 = matrix 8 0x2834873 :=
    padded_eq 0x2834873 Erdos23Certificate103R1H8Core.padding283 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host283 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags283_4, Erdos23Certificate103R1H8Core.tagsOK283_4, Erdos23Certificate103R1H8Core.tagLabelsOK283_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host283 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags283_5, Erdos23Certificate103R1H8Core.tagsOK283_5, Erdos23Certificate103R1H8Core.tagLabelsOK283_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host283 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags283_6, Erdos23Certificate103R1H8Core.tagsOK283_6, Erdos23Certificate103R1H8Core.tagLabelsOK283_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host283 = 684966552192000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host283).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host283 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged283_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host283 = 195821371392000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host283).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host283 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged283_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host283 = -1184108394816000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host283).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host283 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged283_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host283 = -1016189591205287111836320 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host283).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host283 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged283_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host283 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host283).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host283 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged283_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host283 = -563128466133483284102400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host283).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host283 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged283_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host283 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host283).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host283 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged283_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host283 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host283).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host283 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged283_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host283 = -1316279619810210954067200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host283).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host283 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged283_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host283 = -372770965568535642489600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host283).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host283 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged283_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host283 = -3856338013248000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host283).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host283 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged283_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host283 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host283).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host283 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged283_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host283 = -5188280475562267135680000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host283).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host283 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged283_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host283 = 10866878307355976423558400 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host283).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host283 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged283_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host283 = 6379481123131133614291200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host283).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host283 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged283_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host283 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host283).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host283 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged283_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host283 = -2588402288716435830643200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host283).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host283 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged283_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host283 = -421335156386493871453440 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host283).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host283 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged283_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host283 = -760571825153956057700160 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host283).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host283 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged283_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host283 = -917983746409588382636160 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host283).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host283 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged283_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host283 = -58241188939148232758880 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host283).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked284 : score (matrix 8 0x4034873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host284 = matrix 8 0x4034873 :=
    padded_eq 0x4034873 Erdos23Certificate103R1H8Core.padding284 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host284 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags284_4, Erdos23Certificate103R1H8Core.tagsOK284_4, Erdos23Certificate103R1H8Core.tagLabelsOK284_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host284 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags284_5, Erdos23Certificate103R1H8Core.tagsOK284_5, Erdos23Certificate103R1H8Core.tagLabelsOK284_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host284 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags284_6, Erdos23Certificate103R1H8Core.tagsOK284_6, Erdos23Certificate103R1H8Core.tagLabelsOK284_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host284 = 4168963925452800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host284).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host284 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged284_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host284 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host284).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host284 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged284_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host284 = -400251951648000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host284).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host284 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged284_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host284 = -833067216370827908657760 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host284).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host284 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged284_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host284 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host284).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host284 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged284_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host284 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host284).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host284 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged284_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host284 = -435502212450135261120000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host284).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host284 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged284_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host284 = -1334021961846942524131200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host284).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host284 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged284_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host284 = 322803811959224791276800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host284).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host284 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged284_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host284 = 657966284397923235379200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host284).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host284 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged284_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host284 = -7355801992587451502112000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host284).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host284 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged284_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host284 = -4016395881776059008307200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host284).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host284 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged284_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host284 = 9360811809556172962876800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host284).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host284 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged284_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host284 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host284).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host284 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged284_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host284 = -1971151941981479259340800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host284).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host284 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged284_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host284 = -778790725606091224886400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host284).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host284 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged284_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host284 = 4357927182169020866457600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host284).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host284 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged284_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host284 = -117598988134005606882240 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host284).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host284 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged284_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host284 = -171271893918959034120960 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host284).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host284 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged284_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host284 = -1512870311278465152578880 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host284).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host284 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged284_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host284 = -58252064063274626147040 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host284).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow270 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[270 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked270
  · exact checked271
  · exact checked272
  · exact checked273
  · exact checked274
  · exact checked275
  · exact checked276
  · exact checked277
  · exact checked278
  · exact checked279
  · exact checked280
  · exact checked281
  · exact checked282
  · exact checked283
  · exact checked284
end Erdos23Certificate103R1H8
