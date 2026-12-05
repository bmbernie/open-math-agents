import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8CoreTaggedHost330
import Erdos23Certificate103R1H8CoreTaggedHost331
import Erdos23Certificate103R1H8CoreHost332
import Erdos23Certificate103R1H8CoreHost333
import Erdos23Certificate103R1H8CoreHost334
import Erdos23Certificate103R1H8CoreTaggedHost335
import Erdos23Certificate103R1H8CoreHost336
import Erdos23Certificate103R1H8CoreTaggedHost337
import Erdos23Certificate103R1H8CoreHost338
import Erdos23Certificate103R1H8CoreHost339
import Erdos23Certificate103R1H8CoreTaggedHost340
import Erdos23Certificate103R1H8CoreTaggedHost341
import Erdos23Certificate103R1H8CoreTaggedHost342
import Erdos23Certificate103R1H8CoreTaggedHost343
import Erdos23Certificate103R1H8CoreTaggedHost344

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked330 : score (matrix 8 0x10099b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host330 = matrix 8 0x10099b3 :=
    padded_eq 0x10099b3 Erdos23Certificate103R1H8Core.padding330 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host330 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags330_4, Erdos23Certificate103R1H8Core.tagsOK330_4, Erdos23Certificate103R1H8Core.tagLabelsOK330_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host330 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags330_5, Erdos23Certificate103R1H8Core.tagsOK330_5, Erdos23Certificate103R1H8Core.tagLabelsOK330_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host330 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags330_6, Erdos23Certificate103R1H8Core.tagsOK330_6, Erdos23Certificate103R1H8Core.tagLabelsOK330_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host330 = 9497726822246400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host330).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host330 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged330_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host330 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host330).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host330 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged330_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host330 = 1346745745152000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host330).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host330 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged330_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host330 = 3406362207743022247810560 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host330).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host330 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged330_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host330 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host330).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host330 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged330_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host330 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host330).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host330 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged330_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host330 = -11578725601749952614950400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host330).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host330 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged330_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host330 = 2676692283993121111027200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host330).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host330 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged330_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host330 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host330).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host330 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged330_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host330 = -22224593658771814063219200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host330).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host330 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged330_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host330 = -3108917156171773718016000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host330).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host330 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged330_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host330 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host330).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host330 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged330_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host330 = 6332762955191310374342400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host330).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host330 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged330_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host330 = 480506202432000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host330).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host330 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged330_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host330 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host330).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host330 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged330_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host330 = 16857620853391092459628800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host330).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host330 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged330_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host330 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host330).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host330 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged330_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host330 = -703373188102932465874560 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host330).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host330 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged330_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host330 = -1338811795547536929907200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host330).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host330 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged330_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host330 = -1702341572776201113621120 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host330).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host330 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged330_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host330 = -58345902971264712779520 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host330).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked331 : score (matrix 8 0x80099b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host331 = matrix 8 0x80099b3 :=
    padded_eq 0x80099b3 Erdos23Certificate103R1H8Core.padding331 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host331 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags331_4, Erdos23Certificate103R1H8Core.tagsOK331_4, Erdos23Certificate103R1H8Core.tagLabelsOK331_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host331 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags331_5, Erdos23Certificate103R1H8Core.tagsOK331_5, Erdos23Certificate103R1H8Core.tagLabelsOK331_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host331 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags331_6, Erdos23Certificate103R1H8Core.tagsOK331_6, Erdos23Certificate103R1H8Core.tagLabelsOK331_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host331 = 2921073408345600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host331).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host331 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged331_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host331 = 239826173952000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host331).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host331 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged331_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host331 = -932925865536000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host331).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host331 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged331_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host331 = -76203792106316283185280 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host331).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host331 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged331_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host331 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host331).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host331 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged331_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host331 = 3009533102725024873382400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host331).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host331 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged331_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host331 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host331).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host331 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged331_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host331 = -4610569354807164061824000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host331).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host331 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged331_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host331 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host331).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host331 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged331_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host331 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host331).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host331 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged331_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host331 = -1004868534815650668787200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host331).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host331 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged331_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host331 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host331).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host331 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged331_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host331 = 2039446786366288352534400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host331).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host331 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged331_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host331 = 559830043584000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host331).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host331 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged331_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host331 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host331).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host331 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged331_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host331 = -3581344278402466511750400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host331).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host331 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged331_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host331 = -654874475941348060492800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host331).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host331 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged331_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host331 = -1132833752172414618007680 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host331).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host331 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged331_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host331 = 1991502500552169225906240 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host331).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host331 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged331_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host331 = 1174233612123754613761920 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host331).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host331 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged331_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host331 = -58174426132523138462400 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host331).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked332 : score (matrix 8 0x119b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host332 = matrix 8 0x119b3 :=
    padded_eq 0x119b3 Erdos23Certificate103R1H8Core.padding332 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host332 = 2221891477862400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host332).trans Erdos23Certificate103R1H8Core.value332_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host332 = -1663381536768000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host332).trans Erdos23Certificate103R1H8Core.value332_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host332 = 985712706432000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host332).trans Erdos23Certificate103R1H8Core.value332_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host332 = 6214567400123869813656960 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host332).trans Erdos23Certificate103R1H8Core.value332_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host332 = -1431989004384000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host332).trans Erdos23Certificate103R1H8Core.value332_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host332 = -15607796638101168754627200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host332).trans Erdos23Certificate103R1H8Core.value332_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host332 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host332).trans Erdos23Certificate103R1H8Core.value332_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host332 = 11259387106572739193740800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host332).trans Erdos23Certificate103R1H8Core.value332_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host332 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host332).trans Erdos23Certificate103R1H8Core.value332_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host332 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host332).trans Erdos23Certificate103R1H8Core.value332_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host332 = -3449487960406149179558400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host332).trans Erdos23Certificate103R1H8Core.value332_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host332 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host332).trans Erdos23Certificate103R1H8Core.value332_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host332 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host332).trans Erdos23Certificate103R1H8Core.value332_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host332 = 621993488727325239417600 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host332).trans Erdos23Certificate103R1H8Core.value332_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host332 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host332).trans Erdos23Certificate103R1H8Core.value332_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host332 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host332).trans Erdos23Certificate103R1H8Core.value332_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host332 = -939987538444800000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host332).trans Erdos23Certificate103R1H8Core.value332_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host332 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host332).trans Erdos23Certificate103R1H8Core.value332_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host332 = 1599916057398189154828800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host332).trans Erdos23Certificate103R1H8Core.value332_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host332 = 130902980288174839958400 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host332).trans Erdos23Certificate103R1H8Core.value332_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host332 = -58271460699419692583040 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host332).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked333 : score (matrix 8 0x4119b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host333 = matrix 8 0x4119b3 :=
    padded_eq 0x4119b3 Erdos23Certificate103R1H8Core.padding333 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host333 = 3164501463552000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host333).trans Erdos23Certificate103R1H8Core.value333_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host333 = -2301451173888000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host333).trans Erdos23Certificate103R1H8Core.value333_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host333 = -2695864871808000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host333).trans Erdos23Certificate103R1H8Core.value333_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host333 = 5776421739415732481243520 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host333).trans Erdos23Certificate103R1H8Core.value333_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host333 = -1439785876608000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host333).trans Erdos23Certificate103R1H8Core.value333_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host333 = -18876261793581410695948800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host333).trans Erdos23Certificate103R1H8Core.value333_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host333 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host333).trans Erdos23Certificate103R1H8Core.value333_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host333 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host333).trans Erdos23Certificate103R1H8Core.value333_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host333 = 2891558453109969296102400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host333).trans Erdos23Certificate103R1H8Core.value333_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host333 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host333).trans Erdos23Certificate103R1H8Core.value333_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host333 = 10176771273984000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host333).trans Erdos23Certificate103R1H8Core.value333_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host333 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host333).trans Erdos23Certificate103R1H8Core.value333_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host333 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host333).trans Erdos23Certificate103R1H8Core.value333_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host333 = 5615989700598359097868800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host333).trans Erdos23Certificate103R1H8Core.value333_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host333 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host333).trans Erdos23Certificate103R1H8Core.value333_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host333 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host333).trans Erdos23Certificate103R1H8Core.value333_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host333 = 1806879085286400000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host333).trans Erdos23Certificate103R1H8Core.value333_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host333 = 2015547541214396388480000 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host333).trans Erdos23Certificate103R1H8Core.value333_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host333 = -1721709257399973622886400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host333).trans Erdos23Certificate103R1H8Core.value333_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host333 = -4470785138077553474695680 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host333).trans Erdos23Certificate103R1H8Core.value333_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host333 = -58188854202080529836160 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host333).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked334 : score (matrix 8 0x8119b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host334 = matrix 8 0x8119b3 :=
    padded_eq 0x8119b3 Erdos23Certificate103R1H8Core.padding334 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host334 = -871658396467200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host334).trans Erdos23Certificate103R1H8Core.value334_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host334 = -2301451173888000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host334).trans Erdos23Certificate103R1H8Core.value334_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host334 = -3830028287040000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host334).trans Erdos23Certificate103R1H8Core.value334_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host334 = 5776421739415732481243520 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host334).trans Erdos23Certificate103R1H8Core.value334_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host334 = -1439785876608000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host334).trans Erdos23Certificate103R1H8Core.value334_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host334 = -1324422128788957357920000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host334).trans Erdos23Certificate103R1H8Core.value334_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host334 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host334).trans Erdos23Certificate103R1H8Core.value334_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host334 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host334).trans Erdos23Certificate103R1H8Core.value334_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host334 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host334).trans Erdos23Certificate103R1H8Core.value334_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host334 = 444894875136000000000000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host334).trans Erdos23Certificate103R1H8Core.value334_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host334 = 7491312767232000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host334).trans Erdos23Certificate103R1H8Core.value334_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host334 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host334).trans Erdos23Certificate103R1H8Core.value334_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host334 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host334).trans Erdos23Certificate103R1H8Core.value334_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host334 = -4488709213913058140198400 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host334).trans Erdos23Certificate103R1H8Core.value334_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host334 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host334).trans Erdos23Certificate103R1H8Core.value334_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host334 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host334).trans Erdos23Certificate103R1H8Core.value334_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host334 = 1112044514342400000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host334).trans Erdos23Certificate103R1H8Core.value334_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host334 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host334).trans Erdos23Certificate103R1H8Core.value334_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host334 = 403751705380103001600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host334).trans Erdos23Certificate103R1H8Core.value334_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host334 = -627336812631756893568000 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host334).trans Erdos23Certificate103R1H8Core.value334_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host334 = -58314241505459807441280 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host334).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked335 : score (matrix 8 0x80119b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host335 = matrix 8 0x80119b3 :=
    padded_eq 0x80119b3 Erdos23Certificate103R1H8Core.padding335 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host335 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags335_4, Erdos23Certificate103R1H8Core.tagsOK335_4, Erdos23Certificate103R1H8Core.tagLabelsOK335_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host335 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags335_5, Erdos23Certificate103R1H8Core.tagsOK335_5, Erdos23Certificate103R1H8Core.tagLabelsOK335_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host335 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags335_6, Erdos23Certificate103R1H8Core.tagsOK335_6, Erdos23Certificate103R1H8Core.tagLabelsOK335_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host335 = 5762514814387200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host335).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host335 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged335_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host335 = 105611526144000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host335).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host335 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged335_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host335 = -2134119529728000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host335).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host335 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged335_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host335 = 1012201367483869813656960 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host335).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host335 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged335_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host335 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host335).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host335 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged335_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host335 = -7089696617804596918425600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host335).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host335 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged335_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host335 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host335).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host335 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged335_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host335 = -2326104966506127868224000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host335).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host335 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged335_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host335 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host335).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host335 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged335_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host335 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host335).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host335 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged335_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host335 = -1020325701154798036569600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host335).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host335 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged335_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host335 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host335).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host335 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged335_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host335 = 6390028439139283471987200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host335).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host335 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged335_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host335 = 8740943895325239417600 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host335).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host335 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged335_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host335 = -156430197903263930035200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host335).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host335 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged335_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host335 = -3630807370136962745625600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host335).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host335 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged335_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host335 = -707772307276800000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host335).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host335 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged335_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host335 = 1265163344337896573427840 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host335).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host335 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged335_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host335 = -215349086029633318540800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host335).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host335 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged335_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host335 = -883522739523971685657600 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host335).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host335 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged335_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host335 = -3619868080676579404588800 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host335).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked336 : score (matrix 8 0x319b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host336 = matrix 8 0x319b3 :=
    padded_eq 0x319b3 Erdos23Certificate103R1H8Core.padding336 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host336 = 1475370796032000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host336).trans Erdos23Certificate103R1H8Core.value336_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host336 = -2301451173888000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host336).trans Erdos23Certificate103R1H8Core.value336_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host336 = 207830992320000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host336).trans Erdos23Certificate103R1H8Core.value336_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host336 = 14054167728112639354348800 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host336).trans Erdos23Certificate103R1H8Core.value336_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host336 = -1439785876608000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host336).trans Erdos23Certificate103R1H8Core.value336_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host336 = -3990718999274108381568000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host336).trans Erdos23Certificate103R1H8Core.value336_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host336 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host336).trans Erdos23Certificate103R1H8Core.value336_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host336 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host336).trans Erdos23Certificate103R1H8Core.value336_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host336 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host336).trans Erdos23Certificate103R1H8Core.value336_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host336 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host336).trans Erdos23Certificate103R1H8Core.value336_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host336 = -4155086238688173560832000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host336).trans Erdos23Certificate103R1H8Core.value336_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host336 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host336).trans Erdos23Certificate103R1H8Core.value336_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host336 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host336).trans Erdos23Certificate103R1H8Core.value336_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host336 = -4182536989440000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host336).trans Erdos23Certificate103R1H8Core.value336_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host336 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host336).trans Erdos23Certificate103R1H8Core.value336_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host336 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host336).trans Erdos23Certificate103R1H8Core.value336_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host336 = -1813485752640000000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host336).trans Erdos23Certificate103R1H8Core.value336_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host336 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host336).trans Erdos23Certificate103R1H8Core.value336_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host336 = 234357875908098658560000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host336).trans Erdos23Certificate103R1H8Core.value336_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host336 = 1853073150649316194713600 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host336).trans Erdos23Certificate103R1H8Core.value336_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host336 = -58264487516227734777600 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host336).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked337 : score (matrix 8 0x2319b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host337 = matrix 8 0x2319b3 :=
    padded_eq 0x2319b3 Erdos23Certificate103R1H8Core.padding337 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host337 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags337_4, Erdos23Certificate103R1H8Core.tagsOK337_4, Erdos23Certificate103R1H8Core.tagLabelsOK337_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host337 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags337_5, Erdos23Certificate103R1H8Core.tagsOK337_5, Erdos23Certificate103R1H8Core.tagLabelsOK337_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host337 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags337_6, Erdos23Certificate103R1H8Core.tagsOK337_6, Erdos23Certificate103R1H8Core.tagLabelsOK337_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host337 = 6487553794406400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host337).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host337 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged337_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host337 = -356438900736000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host337).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host337 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged337_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host337 = -1395436662720000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host337).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host337 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged337_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host337 = 8082223392607522912120320 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host337).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host337 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged337_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host337 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host337).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host337 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged337_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host337 = -1037128123781295928646400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host337).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host337 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged337_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host337 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host337).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host337 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged337_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host337 = -5606352895974541876224000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host337).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host337 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged337_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host337 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host337).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host337 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged337_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host337 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host337).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host337 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged337_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host337 = -3387032872934693394009600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host337).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host337 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged337_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host337 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host337).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host337 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged337_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host337 = 2369902677194875684492800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host337).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host337 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged337_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host337 = -2824846117056000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host337).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host337 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged337_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host337 = 1747775280187970658662400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host337).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host337 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged337_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host337 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host337).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host337 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged337_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host337 = -1349055290304000000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host337).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host337 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged337_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host337 = -1094525009734408954110720 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host337).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host337 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged337_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host337 = 692097032561699293401600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host337).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host337 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged337_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host337 = -2387018338279270565959680 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host337).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host337 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged337_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host337 = -58282034561742170273280 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host337).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked338 : score (matrix 8 0x4319b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host338 = matrix 8 0x4319b3 :=
    padded_eq 0x4319b3 Erdos23Certificate103R1H8Core.padding338 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host338 = -2665689615360000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host338).trans Erdos23Certificate103R1H8Core.value338_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host338 = -2939520811008000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host338).trans Erdos23Certificate103R1H8Core.value338_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host338 = -8342929834560000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host338).trans Erdos23Certificate103R1H8Core.value338_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host338 = 13279708686059591627140800 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host338).trans Erdos23Certificate103R1H8Core.value338_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host338 = -1447582748832000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host338).trans Erdos23Certificate103R1H8Core.value338_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host338 = -4844065318331054729328000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host338).trans Erdos23Certificate103R1H8Core.value338_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host338 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host338).trans Erdos23Certificate103R1H8Core.value338_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host338 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host338).trans Erdos23Certificate103R1H8Core.value338_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host338 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host338).trans Erdos23Certificate103R1H8Core.value338_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host338 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host338).trans Erdos23Certificate103R1H8Core.value338_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host338 = 11129529035520000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host338).trans Erdos23Certificate103R1H8Core.value338_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host338 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host338).trans Erdos23Certificate103R1H8Core.value338_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host338 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host338).trans Erdos23Certificate103R1H8Core.value338_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host338 = 1452257985076626197088000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host338).trans Erdos23Certificate103R1H8Core.value338_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host338 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host338).trans Erdos23Certificate103R1H8Core.value338_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host338 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host338).trans Erdos23Certificate103R1H8Core.value338_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host338 = -5017413649248000000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host338).trans Erdos23Certificate103R1H8Core.value338_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host338 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host338).trans Erdos23Certificate103R1H8Core.value338_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host338 = 0 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host338).trans Erdos23Certificate103R1H8Core.value338_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host338 = -662503633065314622451200 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host338).trans Erdos23Certificate103R1H8Core.value338_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host338 = -58209903748151527550400 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host338).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked339 : score (matrix 8 0xc319b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host339 = matrix 8 0xc319b3 :=
    padded_eq 0xc319b3 Erdos23Certificate103R1H8Core.padding339 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host339 = -8759808036864000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host339).trans Erdos23Certificate103R1H8Core.value339_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host339 = -3577590448128000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host339).trans Erdos23Certificate103R1H8Core.value339_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host339 = -18081296331840000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host339).trans Erdos23Certificate103R1H8Core.value339_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host339 = 24658183908996217886016000 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host339).trans Erdos23Certificate103R1H8Core.value339_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host339 = -1455379621056000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host339).trans Erdos23Certificate103R1H8Core.value339_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host339 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host339).trans Erdos23Certificate103R1H8Core.value339_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host339 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host339).trans Erdos23Certificate103R1H8Core.value339_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host339 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host339).trans Erdos23Certificate103R1H8Core.value339_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host339 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host339).trans Erdos23Certificate103R1H8Core.value339_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host339 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host339).trans Erdos23Certificate103R1H8Core.value339_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host339 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host339).trans Erdos23Certificate103R1H8Core.value339_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host339 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host339).trans Erdos23Certificate103R1H8Core.value339_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host339 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host339).trans Erdos23Certificate103R1H8Core.value339_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host339 = 18038627864640000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host339).trans Erdos23Certificate103R1H8Core.value339_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host339 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host339).trans Erdos23Certificate103R1H8Core.value339_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host339 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host339).trans Erdos23Certificate103R1H8Core.value339_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host339 = -10880914515840000000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host339).trans Erdos23Certificate103R1H8Core.value339_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host339 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host339).trans Erdos23Certificate103R1H8Core.value339_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host339 = 0 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host339).trans Erdos23Certificate103R1H8Core.value339_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host339 = 0 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host339).trans Erdos23Certificate103R1H8Core.value339_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host339 = -58177180091782113984000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host339).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked340 : score (matrix 8 0x12319b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host340 = matrix 8 0x12319b3 :=
    padded_eq 0x12319b3 Erdos23Certificate103R1H8Core.padding340 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host340 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags340_4, Erdos23Certificate103R1H8Core.tagsOK340_4, Erdos23Certificate103R1H8Core.tagLabelsOK340_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host340 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags340_5, Erdos23Certificate103R1H8Core.tagsOK340_5, Erdos23Certificate103R1H8Core.tagLabelsOK340_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host340 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags340_6, Erdos23Certificate103R1H8Core.tagsOK340_6, Erdos23Certificate103R1H8Core.tagLabelsOK340_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host340 = 5576230940544000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host340).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host340 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged340_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host340 = 151816568832000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host340).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host340 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged340_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host340 = -2998704317760000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host340).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host340 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged340_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host340 = 3619055223086138366284320 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host340).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host340 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged340_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host340 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host340).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host340 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged340_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host340 = 6102426264151911382195200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host340).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host340 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged340_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host340 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host340).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host340 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged340_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host340 = -3192606135919747250496000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host340).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host340 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged340_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host340 = -7741488243189682416268800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host340).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host340 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged340_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host340 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host340).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host340 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged340_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host340 = 92697654484136987769600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host340).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host340 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged340_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host340 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host340).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host340 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged340_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host340 = -8657459634574416985862400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host340).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host340 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged340_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host340 = -1467155244672000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host340).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host340 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged340_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host340 = 12625823674873333527091200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host340).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host340 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged340_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host340 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host340).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host340 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged340_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host340 = -1680507104140800000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host340).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host340 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged340_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host340 = -3520308108879373926140160 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host340).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host340 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged340_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host340 = 1575726237191060686440000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host340).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host340 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged340_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host340 = -543798987940828053020160 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host340).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host340 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged340_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host340 = -58251213914267682007200 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host340).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked341 : score (matrix 8 0x499b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host341 = matrix 8 0x499b3 :=
    padded_eq 0x499b3 Erdos23Certificate103R1H8Core.padding341 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host341 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags341_4, Erdos23Certificate103R1H8Core.tagsOK341_4, Erdos23Certificate103R1H8Core.tagLabelsOK341_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host341 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags341_5, Erdos23Certificate103R1H8Core.tagsOK341_5, Erdos23Certificate103R1H8Core.tagLabelsOK341_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host341 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags341_6, Erdos23Certificate103R1H8Core.tagsOK341_6, Erdos23Certificate103R1H8Core.tagLabelsOK341_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host341 = 9716745727872000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host341).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host341 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged341_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host341 = 239826173952000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host341).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host341 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged341_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host341 = 1051031018304000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host341).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host341 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged341_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host341 = 4754728829675723885590560 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host341).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host341 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged341_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host341 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host341).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host341 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged341_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host341 = -13236182536623804057600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host341).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host341 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged341_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host341 = -5981438993160918120192000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host341).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host341 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged341_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host341 = 2261700900848123770406400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host341).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host341 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged341_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host341 = 303362541685364912179200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host341).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host341 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged341_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host341 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host341).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host341 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged341_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host341 = -1368468924188174498592000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host341).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host341 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged341_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host341 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host341).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host341 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged341_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host341 = -6331696080719336137612800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host341).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host341 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged341_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host341 = 480506202432000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host341).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host341 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged341_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host341 = -8654335499226846455884800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host341).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host341 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged341_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host341 = 4444379507602974251577600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host341).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host341 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged341_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host341 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host341).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host341 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged341_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host341 = -483968535061720486016640 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host341).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host341 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged341_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host341 = -1365152029087348096056000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host341).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host341 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged341_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host341 = 887739884230186641114240 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host341).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host341 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged341_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host341 = -58275457378594137543840 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host341).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked342 : score (matrix 8 0x2499b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host342 = matrix 8 0x2499b3 :=
    padded_eq 0x2499b3 Erdos23Certificate103R1H8Core.padding342 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host342 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags342_4, Erdos23Certificate103R1H8Core.tagsOK342_4, Erdos23Certificate103R1H8Core.tagLabelsOK342_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host342 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags342_5, Erdos23Certificate103R1H8Core.tagsOK342_5, Erdos23Certificate103R1H8Core.tagLabelsOK342_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host342 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags342_6, Erdos23Certificate103R1H8Core.tagsOK342_6, Erdos23Certificate103R1H8Core.tagLabelsOK342_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host342 = 9126599239296000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host342).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host342 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged342_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host342 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host342).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host342 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged342_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host342 = 1398405676896000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host342).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host342 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged342_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host342 = 2987461800660720337170240 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host342).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host342 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged342_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host342 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host342).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host342 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged342_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host342 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host342).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host342 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged342_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host342 = 19842030947317638083673600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host342).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host342 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged342_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host342 = -26116304429149332768000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host342).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host342 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged342_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host342 = -2340247208645535435244800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host342).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host342 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged342_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host342 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host342).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host342 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged342_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host342 = -170217189605886859008000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host342).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host342 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged342_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host342 = -22520262801690795748147200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host342).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host342 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged342_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host342 = -670702733061684892329600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host342).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host342 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged342_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host342 = 973242056736000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host342).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host342 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged342_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host342 = -7999631690234540046796800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host342).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host342 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged342_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host342 = 4105496857118007947068800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host342).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host342 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged342_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host342 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host342).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host342 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged342_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host342 = -1975372729447505554489920 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host342).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host342 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged342_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host342 = -921365496586534929734400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host342).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host342 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged342_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host342 = -1867601692778579704739520 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host342).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host342 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged342_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host342 = -58281268455846135345600 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host342).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked343 : score (matrix 8 0x4499b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host343 = matrix 8 0x4499b3 :=
    padded_eq 0x4499b3 Erdos23Certificate103R1H8Core.padding343 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host343 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags343_4, Erdos23Certificate103R1H8Core.tagsOK343_4, Erdos23Certificate103R1H8Core.tagLabelsOK343_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host343 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags343_5, Erdos23Certificate103R1H8Core.tagsOK343_5, Erdos23Certificate103R1H8Core.tagLabelsOK343_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host343 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags343_6, Erdos23Certificate103R1H8Core.tagsOK343_6, Erdos23Certificate103R1H8Core.tagLabelsOK343_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host343 = 7455667463193600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host343).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host343 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged343_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host343 = 195821371392000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host343).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host343 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged343_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host343 = -736315515648000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host343).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host343 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged343_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host343 = 4176172097418055574959200 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host343).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host343 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged343_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host343 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host343).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host343 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged343_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host343 = -2023801888900735337040000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host343).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host343 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged343_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host343 = -5130155606645840745600000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host343).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host343 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged343_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host343 = -1434381804468125887968000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host343).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host343 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged343_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host343 = -2751589821750703342444800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host343).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host343 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged343_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host343 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host343).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host343 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged343_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host343 = -2301796832832000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host343).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host343 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged343_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host343 = 8983242790209165022502400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host343).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host343 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged343_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host343 = -4759625944533542402937600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host343).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host343 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged343_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host343 = 422152957047325239417600 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host343).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host343 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged343_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host343 = -878122286330540046796800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host343).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host343 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged343_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host343 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host343).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host343 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged343_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host343 = -873498214195200000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host343).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host343 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged343_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host343 = -296735801926432502743680 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host343).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host343 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged343_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host343 = 35152945564920324859200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host343).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host343 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged343_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host343 = -140512787651076520931520 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host343).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host343 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged343_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host343 = -58326880057130624724000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host343).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked344 : score (matrix 8 0x12499b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host344 = matrix 8 0x12499b3 :=
    padded_eq 0x12499b3 Erdos23Certificate103R1H8Core.padding344 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host344 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags344_4, Erdos23Certificate103R1H8Core.tagsOK344_4, Erdos23Certificate103R1H8Core.tagLabelsOK344_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host344 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags344_5, Erdos23Certificate103R1H8Core.tagsOK344_5, Erdos23Certificate103R1H8Core.tagLabelsOK344_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host344 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags344_6, Erdos23Certificate103R1H8Core.tagsOK344_6, Erdos23Certificate103R1H8Core.tagLabelsOK344_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host344 = 7594611878707200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host344).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host344 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged344_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host344 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host344).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host344 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged344_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host344 = 1627019768448000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host344).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host344 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged344_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host344 = 287467733485324291240320 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host344).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host344 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged344_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host344 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host344).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host344 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged344_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host344 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host344).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host344 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged344_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host344 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host344).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host344 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged344_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host344 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host344).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host344 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged344_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host344 = 16563221908394024435558400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host344).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host344 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged344_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host344 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host344).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host344 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged344_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host344 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host344).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host344 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged344_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host344 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host344).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host344 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged344_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host344 = -21361818773051017331788800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host344).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host344 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged344_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host344 = 2931955822080000000000000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host344).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host344 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged344_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host344 = -11651606049118221963878400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host344).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host344 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged344_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host344 = 9005957458515704718950400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host344).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host344 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged344_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host344 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host344).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host344 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged344_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host344 = -2183652691673269907727360 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host344).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host344 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged344_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host344 = -2871423281583971795366400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host344).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host344 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged344_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host344 = 0 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host344).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host344 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged344_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host344 = -58266225796227553011840 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host344).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow330 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[330 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked330
  · exact checked331
  · exact checked332
  · exact checked333
  · exact checked334
  · exact checked335
  · exact checked336
  · exact checked337
  · exact checked338
  · exact checked339
  · exact checked340
  · exact checked341
  · exact checked342
  · exact checked343
  · exact checked344
end Erdos23Certificate103R1H8
