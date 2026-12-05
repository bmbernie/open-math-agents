import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8CoreTaggedHost240
import Erdos23Certificate103R1H8CoreTaggedHost241
import Erdos23Certificate103R1H8CoreTaggedHost242
import Erdos23Certificate103R1H8CoreTaggedHost243
import Erdos23Certificate103R1H8CoreTaggedHost244
import Erdos23Certificate103R1H8CoreTaggedHost245
import Erdos23Certificate103R1H8CoreTaggedHost246
import Erdos23Certificate103R1H8CoreHost247
import Erdos23Certificate103R1H8CoreTaggedHost248
import Erdos23Certificate103R1H8CoreTaggedHost249
import Erdos23Certificate103R1H8CoreTaggedHost250
import Erdos23Certificate103R1H8CoreTaggedHost251
import Erdos23Certificate103R1H8CoreTaggedHost252
import Erdos23Certificate103R1H8CoreTaggedHost253
import Erdos23Certificate103R1H8CoreTaggedHost254

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked240 : score (matrix 8 0x1020873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host240 = matrix 8 0x1020873 :=
    padded_eq 0x1020873 Erdos23Certificate103R1H8Core.padding240 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host240 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags240_4, Erdos23Certificate103R1H8Core.tagsOK240_4, Erdos23Certificate103R1H8Core.tagLabelsOK240_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host240 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags240_5, Erdos23Certificate103R1H8Core.tagsOK240_5, Erdos23Certificate103R1H8Core.tagLabelsOK240_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host240 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags240_6, Erdos23Certificate103R1H8Core.tagsOK240_6, Erdos23Certificate103R1H8Core.tagLabelsOK240_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host240 = -2725749849600000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host240).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host240 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged240_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host240 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host240).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host240 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged240_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host240 = -39028339584000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host240).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host240 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged240_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host240 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host240).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host240 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged240_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host240 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host240).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host240 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged240_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host240 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host240).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host240 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged240_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host240 = 20791798043921169638630400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host240).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host240 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged240_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host240 = 9831093872245369715289600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host240).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host240 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged240_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host240 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host240).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host240 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged240_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host240 = -16308848147955215464627200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host240).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host240 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged240_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host240 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host240).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host240 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged240_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host240 = -16646983370563774382208000 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host240).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host240 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged240_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host240 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host240).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host240 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged240_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host240 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host240).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host240 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged240_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host240 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host240).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host240 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged240_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host240 = -2172263941891358385523200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host240).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host240 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged240_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host240 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host240).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host240 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged240_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host240 = -551313292079503287886080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host240).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host240 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged240_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host240 = -124693056603366243494400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host240).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host240 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged240_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host240 = -543986667618362506671360 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host240).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host240 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged240_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host240 = -8489974749729040916490240 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host240).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked241 : score (matrix 8 0x2020873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host241 = matrix 8 0x2020873 :=
    padded_eq 0x2020873 Erdos23Certificate103R1H8Core.padding241 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host241 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags241_4, Erdos23Certificate103R1H8Core.tagsOK241_4, Erdos23Certificate103R1H8Core.tagLabelsOK241_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host241 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags241_5, Erdos23Certificate103R1H8Core.tagsOK241_5, Erdos23Certificate103R1H8Core.tagLabelsOK241_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host241 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags241_6, Erdos23Certificate103R1H8Core.tagsOK241_6, Erdos23Certificate103R1H8Core.tagLabelsOK241_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host241 = -6865492570560000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host241).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host241 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged241_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host241 = 327835779072000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host241).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host241 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged241_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host241 = -335581603008000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host241).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host241 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged241_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host241 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host241).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host241 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged241_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host241 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host241).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host241 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged241_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host241 = -1318117636659646624665600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host241).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host241 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged241_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host241 = -7893567464836797435340800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host241).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host241 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged241_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host241 = 6285521083787103395721600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host241).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host241 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged241_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host241 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host241).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host241 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged241_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host241 = 12302002027457060067158400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host241).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host241 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged241_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host241 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host241).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host241 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged241_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host241 = -4251546284669082977068800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host241).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host241 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged241_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host241 = -1149171152561279553024000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host241).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host241 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged241_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host241 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host241).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host241 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged241_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host241 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host241).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host241 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged241_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host241 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host241).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host241 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged241_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host241 = 1998779200248669184761600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host241).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host241 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged241_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host241 = -176457048825784126916160 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host241).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host241 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged241_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host241 = 963212315548351210188480 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host241).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host241 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged241_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host241 = 54253638514564265827200 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host241).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host241 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged241_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host241 = -58329716492842593358080 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host241).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked242 : score (matrix 8 0x4020873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host242 = matrix 8 0x4020873 :=
    padded_eq 0x4020873 Erdos23Certificate103R1H8Core.padding242 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host242 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags242_4, Erdos23Certificate103R1H8Core.tagsOK242_4, Erdos23Certificate103R1H8Core.tagLabelsOK242_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host242 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags242_5, Erdos23Certificate103R1H8Core.tagsOK242_5, Erdos23Certificate103R1H8Core.tagLabelsOK242_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host242 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags242_6, Erdos23Certificate103R1H8Core.tagsOK242_6, Erdos23Certificate103R1H8Core.tagLabelsOK242_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host242 = -4241469420403200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host242).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host242 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged242_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host242 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host242).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host242 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged242_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host242 = 322430240160000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host242).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host242 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged242_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host242 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host242).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host242 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged242_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host242 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host242).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host242 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged242_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host242 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host242).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host242 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged242_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host242 = 3367053750645119975068800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host242).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host242 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged242_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host242 = -6175504123922152623686400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host242).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host242 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged242_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host242 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host242).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host242 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged242_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host242 = 5600747082213479766513600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host242).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host242 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged242_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host242 = 3774165382863325404115200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host242).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host242 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged242_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host242 = 1348980618773448896774400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host242).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host242 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged242_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host242 = -1246400060407726455878400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host242).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host242 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged242_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host242 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host242).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host242 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged242_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host242 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host242).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host242 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged242_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host242 = -1036512478591860284179200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host242).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host242 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged242_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host242 = -800269487685224958412800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host242).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host242 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged242_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host242 = -278279072306292725133120 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host242).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host242 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged242_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host242 = 140838653576355067396800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host242).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host242 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged242_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host242 = -834072854886498559536960 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host242).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host242 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged242_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host242 = -58291769971226496958080 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host242).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked243 : score (matrix 8 0x80873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host243 = matrix 8 0x80873 :=
    padded_eq 0x80873 Erdos23Certificate103R1H8Core.padding243 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host243 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags243_4, Erdos23Certificate103R1H8Core.tagsOK243_4, Erdos23Certificate103R1H8Core.tagLabelsOK243_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host243 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags243_5, Erdos23Certificate103R1H8Core.tagsOK243_5, Erdos23Certificate103R1H8Core.tagLabelsOK243_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host243 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags243_6, Erdos23Certificate103R1H8Core.tagsOK243_6, Erdos23Certificate103R1H8Core.tagLabelsOK243_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host243 = -9017128712102400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host243).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host243 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged243_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host243 = 371840581632000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host243).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host243 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged243_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host243 = 442274153760000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host243).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host243 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged243_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host243 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host243).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host243 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged243_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host243 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host243).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host243 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged243_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host243 = -1477969558713859089427200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host243).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host243 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged243_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host243 = -5647744577187068858352000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host243).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host243 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged243_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host243 = 4676142011862374186889600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host243).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host243 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged243_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host243 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host243).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host243 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged243_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host243 = -7195826790568478116094400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host243).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host243 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged243_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host243 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host243).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host243 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged243_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host243 = -463735820539639484467200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host243).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host243 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged243_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host243 = 2329232393851010106912000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host243).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host243 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged243_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host243 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host243).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host243 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged243_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host243 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host243).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host243 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged243_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host243 = 12651484090605409235563200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host243).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host243 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged243_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host243 = 17771536493427715257600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host243).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host243 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged243_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host243 = 289636095528279055236480 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host243).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host243 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged243_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host243 = 1349772088580129587984800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host243).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host243 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged243_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host243 = 1616010060185317673011200 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host243).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host243 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged243_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host243 = -58242446613497987485920 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host243).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked244 : score (matrix 8 0x2080873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host244 = matrix 8 0x2080873 :=
    padded_eq 0x2080873 Erdos23Certificate103R1H8Core.padding244 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host244 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags244_4, Erdos23Certificate103R1H8Core.tagsOK244_4, Erdos23Certificate103R1H8Core.tagLabelsOK244_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host244 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags244_5, Erdos23Certificate103R1H8Core.tagsOK244_5, Erdos23Certificate103R1H8Core.tagLabelsOK244_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host244 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags244_6, Erdos23Certificate103R1H8Core.tagsOK244_6, Erdos23Certificate103R1H8Core.tagLabelsOK244_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host244 = -5714239394534400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host244).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host244 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged244_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host244 = 327835779072000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host244).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host244 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged244_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host244 = 46858585536000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host244).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host244 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged244_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host244 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host244).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host244 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged244_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host244 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host244).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host244 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged244_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host244 = -311862140795989255545600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host244).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host244 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged244_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host244 = 16091131285398068393241600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host244).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host244 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged244_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host244 = 582826176085738318617600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host244).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host244 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged244_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host244 = -8072160645919230469987200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host244).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host244 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged244_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host244 = -6301405252752326834313600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host244).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host244 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged244_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host244 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host244).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host244 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged244_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host244 = -777462876630213403622400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host244).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host244 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged244_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host244 = 1456395366145296992025600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host244).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host244 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged244_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host244 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host244).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host244 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged244_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host244 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host244).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host244 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged244_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host244 = -1718096698934432139571200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host244).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host244 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged244_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host244 = 873344720688688431878400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host244).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host244 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged244_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host244 = 461658042711083505805440 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host244).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host244 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged244_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host244 = 1558959646547584544314560 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host244).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host244 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged244_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host244 = 1437944856017148266644800 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host244).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host244 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged244_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host244 = -58272551364983650512000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host244).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked245 : score (matrix 8 0x4080873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host245 = matrix 8 0x4080873 :=
    padded_eq 0x4080873 Erdos23Certificate103R1H8Core.padding245 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host245 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags245_4, Erdos23Certificate103R1H8Core.tagsOK245_4, Erdos23Certificate103R1H8Core.tagLabelsOK245_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host245 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags245_5, Erdos23Certificate103R1H8Core.tagsOK245_5, Erdos23Certificate103R1H8Core.tagLabelsOK245_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host245 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags245_6, Erdos23Certificate103R1H8Core.tagsOK245_6, Erdos23Certificate103R1H8Core.tagLabelsOK245_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host245 = -6937675182489600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host245).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host245 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged245_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host245 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host245).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host245 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged245_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host245 = -102250102080000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host245).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host245 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged245_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host245 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host245).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host245 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged245_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host245 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host245).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host245 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged245_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host245 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host245).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host245 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged245_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host245 = -1322619673525982400211200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host245).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host245 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged245_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host245 = -2995240041077585446598400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host245).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host245 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged245_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host245 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host245).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host245 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged245_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host245 = -4086204862352190053443200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host245).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host245 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged245_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host245 = -4544045905626239528448000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host245).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host245 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged245_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host245 = -838378904189500286899200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host245).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host245 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged245_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host245 = 15408856212854020213824000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host245).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host245 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged245_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host245 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host245).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host245 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged245_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host245 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host245).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host245 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged245_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host245 = -2282834153895203550873600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host245).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host245 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged245_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host245 = 6065604529321774277068800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host245).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host245 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged245_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host245 = -87829304408491377590400 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host245).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host245 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged245_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host245 = 1686420558443159724350400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host245).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host245 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged245_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host245 = -21973730882887314624000 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host245).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host245 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged245_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host245 = -58170559908725743444800 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host245).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked246 : score (matrix 8 0x8080873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host246 = matrix 8 0x8080873 :=
    padded_eq 0x8080873 Erdos23Certificate103R1H8Core.padding246 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host246 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags246_4, Erdos23Certificate103R1H8Core.tagsOK246_4, Erdos23Certificate103R1H8Core.tagLabelsOK246_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host246 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags246_5, Erdos23Certificate103R1H8Core.tagsOK246_5, Erdos23Certificate103R1H8Core.tagLabelsOK246_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host246 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags246_6, Erdos23Certificate103R1H8Core.tagsOK246_6, Erdos23Certificate103R1H8Core.tagLabelsOK246_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host246 = -6792301011571200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host246).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host246 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged246_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host246 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host246).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host246 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged246_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host246 = 487185210720000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host246).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host246 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged246_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host246 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host246).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host246 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged246_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host246 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host246).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host246 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged246_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host246 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host246).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host246 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged246_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host246 = -17974757231171458336224000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host246).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host246 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged246_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host246 = -3845995316385047031340800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host246).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host246 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged246_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host246 = 1198511218159337718936000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host246).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host246 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged246_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host246 = -9752213336540999254689600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host246).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host246 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged246_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host246 = -3609779124004075470758400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host246).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host246 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged246_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host246 = 5050559095108360515532800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host246).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host246 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged246_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host246 = 2474260347319360398316800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host246).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host246 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged246_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host246 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host246).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host246 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged246_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host246 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host246).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host246 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged246_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host246 = -2382663925774923106982400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host246).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host246 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged246_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host246 = 982897827453584490931200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host246).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host246 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged246_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host246 = -166425712332540202668480 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host246).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host246 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged246_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host246 = -94838781565957458254880 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host246).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host246 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged246_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host246 = -922565902277394702234240 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host246).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host246 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged246_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host246 = -35348126642862952439436000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host246).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked247 : score (matrix 8 0x2073) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host247 = matrix 8 0x2073 :=
    padded_eq 0x2073 Erdos23Certificate103R1H8Core.padding247 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host247 = -15890726960640000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host247).trans Erdos23Certificate103R1H8Core.value247_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host247 = 250827374592000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host247).trans Erdos23Certificate103R1H8Core.value247_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host247 = -334743066432000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host247).trans Erdos23Certificate103R1H8Core.value247_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host247 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host247).trans Erdos23Certificate103R1H8Core.value247_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host247 = -1408598387712000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host247).trans Erdos23Certificate103R1H8Core.value247_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host247 = -5336753441384094100358400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host247).trans Erdos23Certificate103R1H8Core.value247_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host247 = -90553312472207792601600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host247).trans Erdos23Certificate103R1H8Core.value247_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host247 = 8532942151815461804659200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host247).trans Erdos23Certificate103R1H8Core.value247_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host247 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host247).trans Erdos23Certificate103R1H8Core.value247_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host247 = 121906222848000000000000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host247).trans Erdos23Certificate103R1H8Core.value247_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host247 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host247).trans Erdos23Certificate103R1H8Core.value247_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host247 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host247).trans Erdos23Certificate103R1H8Core.value247_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host247 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host247).trans Erdos23Certificate103R1H8Core.value247_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host247 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host247).trans Erdos23Certificate103R1H8Core.value247_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host247 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host247).trans Erdos23Certificate103R1H8Core.value247_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host247 = 6508134073054037170627200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host247).trans Erdos23Certificate103R1H8Core.value247_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host247 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host247).trans Erdos23Certificate103R1H8Core.value247_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host247 = 2084396252754735487180800 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host247).trans Erdos23Certificate103R1H8Core.value247_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host247 = 2072834734296456135427200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host247).trans Erdos23Certificate103R1H8Core.value247_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host247 = 3432086692521950540703360 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host247).trans Erdos23Certificate103R1H8Core.value247_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host247 = -58247666757660754362240 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host247).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked248 : score (matrix 8 0x82073) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host248 = matrix 8 0x82073 :=
    padded_eq 0x82073 Erdos23Certificate103R1H8Core.padding248 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host248 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags248_4, Erdos23Certificate103R1H8Core.tagsOK248_4, Erdos23Certificate103R1H8Core.tagLabelsOK248_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host248 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags248_5, Erdos23Certificate103R1H8Core.tagsOK248_5, Erdos23Certificate103R1H8Core.tagLabelsOK248_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host248 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags248_6, Erdos23Certificate103R1H8Core.tagsOK248_6, Erdos23Certificate103R1H8Core.tagLabelsOK248_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host248 = -8917122641472000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host248).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host248 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged248_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host248 = 369640341504000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host248).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host248 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged248_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host248 = 777970918656000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host248).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host248 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged248_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host248 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host248).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host248 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged248_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host248 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host248).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host248 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged248_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host248 = 605075473552376506070400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host248).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host248 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged248_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host248 = 6612885930941843829696000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host248).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host248 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged248_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host248 = 11202527698266485673504000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host248).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host248 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged248_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host248 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host248).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host248 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged248_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host248 = 112506819188388361113600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host248).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host248 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged248_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host248 = -4964694517495365170342400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host248).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host248 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged248_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host248 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host248).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host248 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged248_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host248 = -1490217793674475796467200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host248).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host248 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged248_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host248 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host248).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host248 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged248_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host248 = -269968195594514650660800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host248).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host248 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged248_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host248 = -6107241454683885113673600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host248).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host248 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged248_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host248 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host248).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host248 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged248_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host248 = 40764656750681104722240 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host248).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host248 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged248_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host248 = 512666006187491187774720 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host248).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host248 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged248_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host248 = 1456985861450107726574400 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host248).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host248 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged248_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host248 = -58220896422866341688640 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host248).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked249 : score (matrix 8 0x2082073) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host249 = matrix 8 0x2082073 :=
    padded_eq 0x2082073 Erdos23Certificate103R1H8Core.padding249 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host249 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags249_4, Erdos23Certificate103R1H8Core.tagsOK249_4, Erdos23Certificate103R1H8Core.tagLabelsOK249_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host249 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags249_5, Erdos23Certificate103R1H8Core.tagsOK249_5, Erdos23Certificate103R1H8Core.tagLabelsOK249_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host249 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags249_6, Erdos23Certificate103R1H8Core.tagsOK249_6, Erdos23Certificate103R1H8Core.tagLabelsOK249_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host249 = -4533753203251200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host249).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host249 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged249_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host249 = -46205042688000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host249).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host249 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged249_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host249 = 1364288889600000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host249).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host249 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged249_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host249 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host249).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host249 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged249_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host249 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host249).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host249 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged249_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host249 = 2687173108458724958016000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host249).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host249 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged249_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host249 = -12448006765953712734988800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host249).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host249 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged249_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host249 = 16310927478749622103008000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host249).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host249 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged249_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host249 = -2011933038560161959446400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host249).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host249 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged249_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host249 = 194542576710757722316800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host249).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host249 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged249_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host249 = 5045091360329182086835200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host249).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host249 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged249_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host249 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host249).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host249 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged249_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host249 = -6083640470469574752422400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host249).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host249 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged249_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host249 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host249).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host249 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged249_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host249 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host249).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host249 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged249_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host249 = -4621040005725349283347200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host249).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host249 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged249_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host249 = -3266812615351551302246400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host249).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host249 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged249_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host249 = 439408303636241168296320 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host249).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host249 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged249_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host249 = 1264704223186904858214720 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host249).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host249 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged249_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host249 = -465849525060059439088320 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host249).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host249 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged249_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host249 = -6171104726388176574852480 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host249).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked250 : score (matrix 8 0x4082073) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host250 = matrix 8 0x4082073 :=
    padded_eq 0x4082073 Erdos23Certificate103R1H8Core.padding250 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host250 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags250_4, Erdos23Certificate103R1H8Core.tagsOK250_4, Erdos23Certificate103R1H8Core.tagLabelsOK250_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host250 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags250_5, Erdos23Certificate103R1H8Core.tagsOK250_5, Erdos23Certificate103R1H8Core.tagLabelsOK250_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host250 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags250_6, Erdos23Certificate103R1H8Core.tagsOK250_6, Erdos23Certificate103R1H8Core.tagLabelsOK250_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host250 = -5757188991206400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host250).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host250 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged250_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host250 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host250).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host250 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged250_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host250 = 683888819904000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host250).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host250 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged250_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host250 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host250).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host250 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged250_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host250 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host250).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host250 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged250_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host250 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host250).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host250 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged250_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host250 = -25041377771492229188928000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host250).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host250 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged250_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host250 = -5938146613789567745932800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host250).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host250 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged250_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host250 = 23297920154471112171609600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host250).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host250 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged250_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host250 = 16630838578760444589081600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host250).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host250 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged250_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host250 = -5001475805365917303014400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host250).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host250 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged250_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host250 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host250).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host250 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged250_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host250 = 3192909361259048407065600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host250).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host250 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged250_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host250 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host250).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host250 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged250_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host250 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host250).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host250 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged250_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host250 = -3220844538664149623136000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host250).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host250 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged250_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host250 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host250).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host250 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged250_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host250 = 58755942060832744387200 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host250).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host250 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged250_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host250 = 1285491214890415350047040 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host250).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host250 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged250_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host250 = -248910284495003675938560 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host250).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host250 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged250_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host250 = -58139933667414274758720 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host250).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked251 : score (matrix 8 0x8082073) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host251 = matrix 8 0x8082073 :=
    padded_eq 0x8082073 Erdos23Certificate103R1H8Core.padding251 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host251 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags251_4, Erdos23Certificate103R1H8Core.tagsOK251_4, Erdos23Certificate103R1H8Core.tagLabelsOK251_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host251 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags251_5, Erdos23Certificate103R1H8Core.tagsOK251_5, Erdos23Certificate103R1H8Core.tagLabelsOK251_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host251 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags251_6, Erdos23Certificate103R1H8Core.tagsOK251_6, Erdos23Certificate103R1H8Core.tagLabelsOK251_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host251 = -8235837970444800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host251).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host251 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged251_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host251 = 327835779072000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host251).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host251 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged251_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host251 = 615312289536000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host251).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host251 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged251_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host251 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host251).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host251 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged251_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host251 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host251).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host251 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged251_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host251 = -1565970374148555496300800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host251).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host251 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged251_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host251 = -17232127722413969071651200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host251).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host251 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged251_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host251 = 2209383277428683913264000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host251).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host251 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged251_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host251 = 3543140568997290496392000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host251).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host251 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged251_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host251 = 21460448694439617209222400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host251).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host251 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged251_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host251 = -761462746677917609184000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host251).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host251 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged251_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host251 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host251).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host251 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged251_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host251 = -5636448024695326145318400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host251).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host251 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged251_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host251 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host251).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host251 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged251_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host251 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host251).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host251 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged251_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host251 = 901958952124236829680000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host251).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host251 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged251_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host251 = 3387130042290757636320000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host251).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host251 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged251_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host251 = 73439012349558029166720 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host251).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host251 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged251_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host251 = 778972705955629441866240 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host251).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host251 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged251_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host251 = 75929908825158935430720 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host251).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host251 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged251_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host251 = -58295607361635831112320 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host251).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked252 : score (matrix 8 0x4073) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host252 = matrix 8 0x4073 :=
    padded_eq 0x4073 Erdos23Certificate103R1H8Core.padding252 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host252 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags252_4, Erdos23Certificate103R1H8Core.tagsOK252_4, Erdos23Certificate103R1H8Core.tagLabelsOK252_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host252 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags252_5, Erdos23Certificate103R1H8Core.tagsOK252_5, Erdos23Certificate103R1H8Core.tagLabelsOK252_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host252 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags252_6, Erdos23Certificate103R1H8Core.tagsOK252_6, Erdos23Certificate103R1H8Core.tagLabelsOK252_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host252 = -15363828573120000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host252).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host252 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged252_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host252 = 873495330816000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host252).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host252 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged252_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host252 = 230681287296000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host252).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host252 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged252_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host252 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host252).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host252 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged252_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host252 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host252).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host252 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged252_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host252 = -2840028528789324606038400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host252).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host252 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged252_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host252 = -11501272896946973778470400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host252).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host252 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged252_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host252 = -7079678869741478361734400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host252).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host252 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged252_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host252 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host252).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host252 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged252_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host252 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host252).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host252 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged252_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host252 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host252).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host252 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged252_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host252 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host252).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host252 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged252_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host252 = 2598519872428666831296000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host252).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host252 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged252_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host252 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host252).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host252 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged252_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host252 = -196477024451213839929600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host252).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host252 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged252_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host252 = 24345764264025021024979200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host252).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host252 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged252_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host252 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host252).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host252 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged252_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host252 = -420304362965229449737920 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host252).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host252 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged252_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host252 = 6903109523031004864638720 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host252).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host252 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged252_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host252 = 2391840417758051374060800 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host252).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host252 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged252_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host252 = -58179560659475940936000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host252).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked253 : score (matrix 8 0x84073) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host253 = matrix 8 0x84073 :=
    padded_eq 0x84073 Erdos23Certificate103R1H8Core.padding253 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host253 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags253_4, Erdos23Certificate103R1H8Core.tagsOK253_4, Erdos23Certificate103R1H8Core.tagLabelsOK253_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host253 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags253_5, Erdos23Certificate103R1H8Core.tagsOK253_5, Erdos23Certificate103R1H8Core.tagLabelsOK253_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host253 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags253_6, Erdos23Certificate103R1H8Core.tagsOK253_6, Erdos23Certificate103R1H8Core.tagLabelsOK253_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host253 = -8946355656729600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host253).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host253 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged253_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host253 = 369640341504000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host253).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host253 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged253_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host253 = 777970918656000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host253).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host253 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged253_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host253 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host253).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host253 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged253_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host253 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host253).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host253 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged253_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host253 = 35882977115994859142400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host253).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host253 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged253_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host253 = -3753542341299922137734400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host253).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host253 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged253_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host253 = 6713678926415040920640000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host253).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host253 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged253_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host253 = -9167800055392281757996800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host253).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host253 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged253_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host253 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host253).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host253 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged253_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host253 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host253).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host253 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged253_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host253 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host253).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host253 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged253_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host253 = 1799323762445110343001600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host253).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host253 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged253_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host253 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host253).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host253 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged253_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host253 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host253).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host253 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged253_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host253 = 3321780849589495460659200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host253).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host253 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged253_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host253 = -890836495445129123289600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host253).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host253 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged253_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host253 = -450654580490006298890880 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host253).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host253 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged253_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host253 = 7899528597941127572881920 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host253).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host253 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged253_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host253 = 2233124275175205911076480 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host253).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host253 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged253_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host253 = -58258480514964250510080 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host253).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked254 : score (matrix 8 0x2084073) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host254 = matrix 8 0x2084073 :=
    padded_eq 0x2084073 Erdos23Certificate103R1H8Core.padding254 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host254 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags254_4, Erdos23Certificate103R1H8Core.tagsOK254_4, Erdos23Certificate103R1H8Core.tagLabelsOK254_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host254 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags254_5, Erdos23Certificate103R1H8Core.tagsOK254_5, Erdos23Certificate103R1H8Core.tagLabelsOK254_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host254 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags254_6, Erdos23Certificate103R1H8Core.tagsOK254_6, Erdos23Certificate103R1H8Core.tagLabelsOK254_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host254 = -2349548503488000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host254).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host254 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged254_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host254 = 281630736384000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host254).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host254 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged254_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host254 = 901650939552000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host254).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host254 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged254_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host254 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host254).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host254 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged254_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host254 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host254).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host254 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged254_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host254 = -2296532524921969022092800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host254).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host254 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged254_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host254 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host254).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host254 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged254_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host254 = 2135863870070267796192000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host254).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host254 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged254_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host254 = -27030135659087489984553600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host254).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host254 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged254_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host254 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host254).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host254 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged254_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host254 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host254).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host254 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged254_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host254 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host254).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host254 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged254_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host254 = 10362703776575367578803200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host254).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host254 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged254_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host254 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host254).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host254 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged254_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host254 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host254).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host254 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged254_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host254 = 8397905136689807378323200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host254).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host254 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged254_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host254 = -257895303874117510348800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host254).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host254 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged254_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host254 = -1169110143562346058502080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host254).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host254 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged254_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host254 = 11016506117152615401815040 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host254).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host254 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged254_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host254 = -51228646184345345465280 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host254).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host254 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged254_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host254 = -58190204694209765829120 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host254).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow240 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[240 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked240
  · exact checked241
  · exact checked242
  · exact checked243
  · exact checked244
  · exact checked245
  · exact checked246
  · exact checked247
  · exact checked248
  · exact checked249
  · exact checked250
  · exact checked251
  · exact checked252
  · exact checked253
  · exact checked254
end Erdos23Certificate103R1H8
