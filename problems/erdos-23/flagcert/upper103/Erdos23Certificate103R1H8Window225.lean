import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8CoreTaggedHost225
import Erdos23Certificate103R1H8CoreTaggedHost226
import Erdos23Certificate103R1H8CoreTaggedHost227
import Erdos23Certificate103R1H8CoreTaggedHost228
import Erdos23Certificate103R1H8CoreTaggedHost229
import Erdos23Certificate103R1H8CoreTaggedHost230
import Erdos23Certificate103R1H8CoreTaggedHost231
import Erdos23Certificate103R1H8CoreTaggedHost232
import Erdos23Certificate103R1H8CoreTaggedHost233
import Erdos23Certificate103R1H8CoreTaggedHost234
import Erdos23Certificate103R1H8CoreTaggedHost235
import Erdos23Certificate103R1H8CoreTaggedHost236
import Erdos23Certificate103R1H8CoreTaggedHost237
import Erdos23Certificate103R1H8CoreTaggedHost238
import Erdos23Certificate103R1H8CoreTaggedHost239

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked225 : score (matrix 8 0x2040473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host225 = matrix 8 0x2040473 :=
    padded_eq 0x2040473 Erdos23Certificate103R1H8Core.padding225 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host225 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags225_4, Erdos23Certificate103R1H8Core.tagsOK225_4, Erdos23Certificate103R1H8Core.tagLabelsOK225_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host225 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags225_5, Erdos23Certificate103R1H8Core.tagsOK225_5, Erdos23Certificate103R1H8Core.tagLabelsOK225_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host225 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags225_6, Erdos23Certificate103R1H8Core.tagsOK225_6, Erdos23Certificate103R1H8Core.tagLabelsOK225_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host225 = -3471568664256000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host225).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host225 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged225_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host225 = 281630736384000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host225).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host225 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged225_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host225 = 344138342688000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host225).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host225 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged225_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host225 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host225).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host225 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged225_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host225 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host225).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host225 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged225_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host225 = 1043716207122802474617600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host225).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host225 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged225_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host225 = -22298918930881893541238400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host225).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host225 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged225_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host225 = 3101862323521784665094400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host225).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host225 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged225_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host225 = 453738839373594060652800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host225).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host225 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged225_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host225 = 27515793064743018832204800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host225).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host225 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged225_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host225 = 3068113627589242597862400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host225).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host225 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged225_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host225 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host225).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host225 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged225_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host225 = -3034617228957608650915200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host225).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host225 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged225_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host225 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host225).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host225 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged225_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host225 = -1066506712746050371975200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host225).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host225 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged225_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host225 = -2420106560108275859452800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host225).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host225 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged225_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host225 = -2923884547103884569062400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host225).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host225 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged225_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host225 = -438345656415404733966720 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host225).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host225 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged225_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host225 = -350480141988361378424640 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host225).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host225 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged225_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host225 = 137151278775247803129600 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host225).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host225 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged225_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host225 = -58284022259788671473760 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host225).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked226 : score (matrix 8 0x8040473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host226 = matrix 8 0x8040473 :=
    padded_eq 0x8040473 Erdos23Certificate103R1H8Core.padding226 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host226 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags226_4, Erdos23Certificate103R1H8Core.tagsOK226_4, Erdos23Certificate103R1H8Core.tagLabelsOK226_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host226 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags226_5, Erdos23Certificate103R1H8Core.tagsOK226_5, Erdos23Certificate103R1H8Core.tagLabelsOK226_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host226 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags226_6, Erdos23Certificate103R1H8Core.tagsOK226_6, Erdos23Certificate103R1H8Core.tagLabelsOK226_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host226 = -2291082472972800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host226).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host226 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged226_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host226 = 281630736384000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host226).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host226 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged226_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host226 = 901650939552000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host226).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host226 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged226_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host226 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host226).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host226 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged226_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host226 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host226).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host226 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged226_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host226 = -716168032583394385900800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host226).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host226 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged226_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host226 = -897466775816240170214400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host226).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host226 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged226_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host226 = -120113436453649124601600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host226).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host226 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged226_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host226 = 9693144484340174041075200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host226).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host226 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged226_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host226 = 791244319289688592070400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host226).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host226 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged226_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host226 = -11344492013203710942336000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host226).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host226 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged226_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host226 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host226).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host226 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged226_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host226 = 661728996642549669926400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host226).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host226 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged226_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host226 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host226).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host226 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged226_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host226 = -689543818725618065126400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host226).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host226 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged226_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host226 = 5720405211113264510457600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host226).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host226 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged226_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host226 = -3121317702753358402252800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host226).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host226 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged226_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host226 = -214278013275119531313600 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host226).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host226 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged226_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host226 = -879180667457042702283840 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host226).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host226 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged226_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host226 = -86117889517083558512640 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host226).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host226 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged226_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host226 = -2309956135436340069012480 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host226).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked227 : score (matrix 8 0x80473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host227 = matrix 8 0x80473 :=
    padded_eq 0x80473 Erdos23Certificate103R1H8Core.padding227 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host227 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags227_4, Erdos23Certificate103R1H8Core.tagsOK227_4, Erdos23Certificate103R1H8Core.tagLabelsOK227_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host227 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags227_5, Erdos23Certificate103R1H8Core.tagsOK227_5, Erdos23Certificate103R1H8Core.tagLabelsOK227_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host227 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags227_6, Erdos23Certificate103R1H8Core.tagsOK227_6, Erdos23Certificate103R1H8Core.tagLabelsOK227_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host227 = -6287230289779200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host227).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host227 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged227_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host227 = 369640341504000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host227).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host227 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged227_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host227 = 940977390048000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host227).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host227 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged227_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host227 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host227).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host227 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged227_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host227 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host227).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host227 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged227_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host227 = -909891967579021583836800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host227).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host227 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged227_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host227 = -9462486263085164351606400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host227).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host227 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged227_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host227 = 3257282367769172671584000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host227).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host227 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged227_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host227 = 1199929564740356384601600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host227).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host227 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged227_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host227 = 1502769344430599506944000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host227).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host227 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged227_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host227 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host227).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host227 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged227_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host227 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host227).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host227 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged227_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host227 = -2219679015651022830192000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host227).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host227 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged227_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host227 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host227).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host227 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged227_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host227 = -313583859786541217503200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host227).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host227 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged227_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host227 = 9977563271956761900028800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host227).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host227 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged227_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host227 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host227).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host227 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged227_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host227 = -138446256266915512108800 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host227).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host227 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged227_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host227 = 501673659580334318521920 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host227).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host227 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged227_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host227 = 1523267749591663124032320 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host227).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host227 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged227_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host227 = -58213962526977589534560 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host227).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked228 : score (matrix 8 0x2080473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host228 = matrix 8 0x2080473 :=
    padded_eq 0x2080473 Erdos23Certificate103R1H8Core.padding228 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host228 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags228_4, Erdos23Certificate103R1H8Core.tagsOK228_4, Erdos23Certificate103R1H8Core.tagLabelsOK228_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host228 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags228_5, Erdos23Certificate103R1H8Core.tagsOK228_5, Erdos23Certificate103R1H8Core.tagLabelsOK228_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host228 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags228_6, Erdos23Certificate103R1H8Core.tagsOK228_6, Erdos23Certificate103R1H8Core.tagLabelsOK228_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host228 = -3092376741004800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host228).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host228 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged228_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host228 = -46205042688000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host228).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host228 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged228_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host228 = 247933979808000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host228).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host228 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged228_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host228 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host228).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host228 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged228_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host228 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host228).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host228 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged228_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host228 = 4447238690663405397292800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host228).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host228 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged228_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host228 = -15232674574229213376576000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host228).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host228 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged228_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host228 = -570946081388836773369600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host228).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host228 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged228_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host228 = -1672371984127832518982400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host228).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host228 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged228_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host228 = 12974298973472838273408000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host228).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host228 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged228_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host228 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host228).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host228 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged228_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host228 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host228).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host228 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged228_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host228 = -470544706036003777747200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host228).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host228 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged228_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host228 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host228).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host228 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged228_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host228 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host228).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host228 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged228_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host228 = 2410813269137198368051200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host228).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host228 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged228_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host228 = -225174809735349498086400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host228).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host228 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged228_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host228 = 700919163304013313451200 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host228).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host228 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged228_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host228 = 1441601557421519223395520 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host228).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host228 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged228_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host228 = -970786511505886277907840 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host228).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host228 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged228_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host228 = -58274816908947647070720 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host228).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked229 : score (matrix 8 0x4080473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host229 = matrix 8 0x4080473 :=
    padded_eq 0x4080473 Erdos23Certificate103R1H8Core.padding229 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host229 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags229_4, Erdos23Certificate103R1H8Core.tagsOK229_4, Erdos23Certificate103R1H8Core.tagLabelsOK229_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host229 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags229_5, Erdos23Certificate103R1H8Core.tagsOK229_5, Erdos23Certificate103R1H8Core.tagLabelsOK229_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host229 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags229_6, Erdos23Certificate103R1H8Core.tagsOK229_6, Erdos23Certificate103R1H8Core.tagLabelsOK229_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host229 = -3280700508595200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host229).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host229 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged229_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host229 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host229).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host229 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged229_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host229 = 975333719616000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host229).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host229 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged229_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host229 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host229).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host229 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged229_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host229 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host229).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host229 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged229_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host229 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host229).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host229 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged229_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host229 = -9553248589774950871372800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host229).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host229 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged229_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host229 = 13217394737151169508505600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host229).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host229 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged229_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host229 = 1133220107414890218470400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host229).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host229 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged229_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host229 = -8231542076846827552032000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host229).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host229 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged229_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host229 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host229).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host229 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged229_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host229 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host229).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host229 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged229_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host229 = 6311033393849954339616000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host229).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host229 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged229_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host229 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host229).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host229 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged229_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host229 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host229).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host229 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged229_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host229 = 6628239094744218844224000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host229).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host229 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged229_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host229 = -7705389592343471610700800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host229).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host229 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged229_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host229 = -725790342720841872718080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host229).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host229 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged229_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host229 = 1536344031928394349767040 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host229).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host229 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged229_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host229 = -363090103959344271146880 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host229).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host229 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged229_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host229 = -58196129536008917387520 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host229).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked230 : score (matrix 8 0x8080473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host230 = matrix 8 0x8080473 :=
    padded_eq 0x8080473 Erdos23Certificate103R1H8Core.padding230 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host230 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags230_4, Erdos23Certificate103R1H8Core.tagsOK230_4, Erdos23Certificate103R1H8Core.tagLabelsOK230_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host230 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags230_5, Erdos23Certificate103R1H8Core.tagsOK230_5, Erdos23Certificate103R1H8Core.tagLabelsOK230_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host230 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags230_6, Erdos23Certificate103R1H8Core.tagsOK230_6, Erdos23Certificate103R1H8Core.tagLabelsOK230_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host230 = -4578863296550400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host230).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host230 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged230_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host230 = 327835779072000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host230).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host230 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged230_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host230 = 656872319232000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host230).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host230 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged230_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host230 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host230).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host230 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged230_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host230 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host230).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host230 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged230_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host230 = -1140614036465055135782400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host230).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host230 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged230_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host230 = -7265148547795109963971200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host230).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host230 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged230_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host230 = 3247297266021675333004800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host230).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host230 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged230_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host230 = 2845082540203372779192000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host230).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host230 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged230_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host230 = -2287465030955312392320000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host230).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host230 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged230_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host230 = 6521579558073007942176000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host230).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host230 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged230_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host230 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host230).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host230 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged230_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host230 = 5923360853359881112656000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host230).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host230 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged230_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host230 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host230).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host230 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged230_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host230 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host230).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host230 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged230_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host230 = -776864972783891727043200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host230).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host230 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged230_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host230 = -3354928158420961028812800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host230).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host230 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged230_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host230 = -614387292792762766251840 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host230).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host230 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged230_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host230 = 261280797664121628136800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host230).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host230 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged230_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host230 = 176698483507053683516160 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host230).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host230 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged230_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host230 = -58263738630380535499680 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host230).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked231 : score (matrix 8 0x180473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host231 = matrix 8 0x180473 :=
    padded_eq 0x180473 Erdos23Certificate103R1H8Core.padding231 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host231 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags231_4, Erdos23Certificate103R1H8Core.tagsOK231_4, Erdos23Certificate103R1H8Core.tagLabelsOK231_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host231 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags231_5, Erdos23Certificate103R1H8Core.tagsOK231_5, Erdos23Certificate103R1H8Core.tagLabelsOK231_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host231 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags231_6, Erdos23Certificate103R1H8Core.tagsOK231_6, Erdos23Certificate103R1H8Core.tagLabelsOK231_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host231 = -457471842508800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host231).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host231 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged231_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host231 = 327835779072000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host231).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host231 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged231_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host231 = 1310516743968000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host231).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host231 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged231_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host231 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host231).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host231 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged231_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host231 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host231).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host231 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged231_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host231 = 307247088369133274284800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host231).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host231 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged231_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host231 = 3052986992267117705740800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host231).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host231 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged231_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host231 = 7497017270161518612441600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host231).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host231 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged231_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host231 = -4995597921088855297651200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host231).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host231 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged231_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host231 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host231).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host231 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged231_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host231 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host231).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host231 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged231_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host231 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host231).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host231 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged231_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host231 = -16619676610304093881305600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host231).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host231 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged231_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host231 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host231).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host231 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged231_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host231 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host231).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host231 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged231_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host231 = 6679537960058299827302400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host231).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host231 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged231_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host231 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host231).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host231 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged231_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host231 = -55163740157498305075200 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host231).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host231 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged231_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host231 = 2335164770838132800394240 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host231).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host231 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged231_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host231 = 559486722729476975043840 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host231).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host231 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged231_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host231 = -58116786595568288824320 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host231).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked232 : score (matrix 8 0x380473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host232 = matrix 8 0x380473 :=
    padded_eq 0x380473 Erdos23Certificate103R1H8Core.padding232 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host232 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags232_4, Erdos23Certificate103R1H8Core.tagsOK232_4, Erdos23Certificate103R1H8Core.tagLabelsOK232_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host232 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags232_5, Erdos23Certificate103R1H8Core.tagsOK232_5, Erdos23Certificate103R1H8Core.tagLabelsOK232_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host232 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags232_6, Erdos23Certificate103R1H8Core.tagsOK232_6, Erdos23Certificate103R1H8Core.tagLabelsOK232_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host232 = 5266443146803200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host232).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host232 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged232_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host232 = 283830976512000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host232).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host232 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged232_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host232 = 397476976416000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host232).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host232 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged232_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host232 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host232).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host232 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged232_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host232 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host232).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host232 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged232_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host232 = -6498448185380162278867200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host232).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host232 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged232_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host232 = -3663600118118325743385600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host232).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host232 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged232_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host232 = -2686555734320449659110400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host232).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host232 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged232_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host232 = -10906691848877708470886400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host232).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host232 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged232_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host232 = 21086527123710773989171200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host232).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host232 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged232_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host232 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host232).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host232 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged232_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host232 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host232).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host232 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged232_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host232 = -1395831652691035321958400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host232).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host232 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged232_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host232 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host232).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host232 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged232_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host232 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host232).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host232 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged232_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host232 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host232).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host232 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged232_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host232 = -939987538444800000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host232).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host232 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged232_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host232 = -390296518969272298126080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host232).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host232 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged232_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host232 = -1511403305016859863701760 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host232).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host232 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged232_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host232 = 900268964300136722275200 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host232).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host232 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged232_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host232 = -58267714076502924589440 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host232).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked233 : score (matrix 8 0x580473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host233 = matrix 8 0x580473 :=
    padded_eq 0x580473 Erdos23Certificate103R1H8Core.padding233 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host233 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags233_4, Erdos23Certificate103R1H8Core.tagsOK233_4, Erdos23Certificate103R1H8Core.tagLabelsOK233_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host233 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags233_5, Erdos23Certificate103R1H8Core.tagsOK233_5, Erdos23Certificate103R1H8Core.tagLabelsOK233_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host233 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags233_6, Erdos23Certificate103R1H8Core.tagsOK233_6, Erdos23Certificate103R1H8Core.tagLabelsOK233_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host233 = 598101163430400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host233).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host233 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged233_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host233 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host233).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host233 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged233_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host233 = -129637248672000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host233).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host233 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged233_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host233 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host233).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host233 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged233_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host233 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host233).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host233 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged233_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host233 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host233).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host233 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged233_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host233 = -3490646930958273149664000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host233).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host233 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged233_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host233 = 10681034197144133135145600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host233).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host233 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged233_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host233 = -5725512322052355050313600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host233).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host233 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged233_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host233 = -3581401211315923596796800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host233).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host233 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged233_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host233 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host233).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host233 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged233_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host233 = 808051821175509363072000 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host233).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host233 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged233_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host233 = -2937458235541283889379200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host233).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host233 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged233_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host233 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host233).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host233 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged233_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host233 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host233).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host233 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged233_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host233 = 2545586830358103484339200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host233).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host233 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged233_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host233 = 166976177994361799193600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host233).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host233 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged233_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host233 = -757462873041229193694720 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host233).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host233 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged233_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host233 = 2526442801641372423716160 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host233).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host233 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged233_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host233 = -762323463939843853968000 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host233).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host233 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged233_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host233 = -58249293777028528349760 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host233).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked234 : score (matrix 8 0xd80473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host234 = matrix 8 0xd80473 :=
    padded_eq 0xd80473 Erdos23Certificate103R1H8Core.padding234 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host234 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags234_4, Erdos23Certificate103R1H8Core.tagsOK234_4, Erdos23Certificate103R1H8Core.tagLabelsOK234_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host234 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags234_5, Erdos23Certificate103R1H8Core.tagsOK234_5, Erdos23Certificate103R1H8Core.tagLabelsOK234_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host234 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags234_6, Erdos23Certificate103R1H8Core.tagsOK234_6, Erdos23Certificate103R1H8Core.tagLabelsOK234_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host234 = 924197336064000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host234).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host234 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged234_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host234 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host234).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host234 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged234_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host234 = -1878231582048000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host234).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host234 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged234_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host234 = -752656435276385467537920 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host234).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host234 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged234_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host234 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host234).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host234 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged234_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host234 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host234).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host234 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged234_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host234 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host234).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host234 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged234_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host234 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host234).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host234 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged234_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host234 = -8615301313852178543520000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host234).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host234 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged234_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host234 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host234).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host234 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged234_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host234 = -1302401477589766565356800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host234).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host234 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged234_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host234 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host234).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host234 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged234_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host234 = 8745858014034432209760000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host234).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host234 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged234_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host234 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host234).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host234 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged234_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host234 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host234).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host234 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged234_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host234 = 999469303661595986841600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host234).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host234 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged234_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host234 = -1880106462180222598195200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host234).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host234 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged234_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host234 = 962543158879323946199040 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host234).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host234 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged234_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host234 = 1479143672237046841576320 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host234).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host234 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged234_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host234 = 1259106085372064120169600 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host234).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host234 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged234_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host234 = -58379700698090070063360 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host234).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked235 : score (matrix 8 0x1180473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host235 = matrix 8 0x1180473 :=
    padded_eq 0x1180473 Erdos23Certificate103R1H8Core.padding235 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host235 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags235_4, Erdos23Certificate103R1H8Core.tagsOK235_4, Erdos23Certificate103R1H8Core.tagLabelsOK235_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host235 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags235_5, Erdos23Certificate103R1H8Core.tagsOK235_5, Erdos23Certificate103R1H8Core.tagLabelsOK235_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host235 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags235_6, Erdos23Certificate103R1H8Core.tagsOK235_6, Erdos23Certificate103R1H8Core.tagLabelsOK235_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host235 = -1716923642803200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host235).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host235 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged235_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host235 = 283830976512000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host235).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host235 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged235_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host235 = -277150374048000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host235).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host235 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged235_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host235 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host235).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host235 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged235_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host235 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host235).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host235 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged235_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host235 = -1206613373768638082966400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host235).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host235 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged235_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host235 = -13189497816356452541606400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host235).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host235 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged235_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host235 = 2531385339714173728281600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host235).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host235 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged235_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host235 = 17088032339494505165548800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host235).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host235 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged235_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host235 = -727122264756023472134400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host235).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host235 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged235_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host235 = -6112361932097344305753600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host235).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host235 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged235_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host235 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host235).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host235 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged235_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host235 = 437100619303609601817600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host235).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host235 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged235_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host235 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host235).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host235 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged235_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host235 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host235).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host235 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged235_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host235 = 5162977367390653953120000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host235).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host235 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged235_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host235 = -1857026349762347235686400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host235).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host235 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged235_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host235 = -75197421956655661975680 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host235).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host235 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged235_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host235 = -1725623853956361016320 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host235).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host235 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged235_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host235 = -397986444903206483703360 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host235).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host235 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged235_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host235 = -58278601890881696074560 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host235).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked236 : score (matrix 8 0x1380473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host236 = matrix 8 0x1380473 :=
    padded_eq 0x1380473 Erdos23Certificate103R1H8Core.padding236 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host236 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags236_4, Erdos23Certificate103R1H8Core.tagsOK236_4, Erdos23Certificate103R1H8Core.tagLabelsOK236_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host236 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags236_5, Erdos23Certificate103R1H8Core.tagsOK236_5, Erdos23Certificate103R1H8Core.tagLabelsOK236_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host236 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags236_6, Erdos23Certificate103R1H8Core.tagsOK236_6, Erdos23Certificate103R1H8Core.tagLabelsOK236_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host236 = 3765638742105600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host236).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host236 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged236_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host236 = 239826173952000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host236).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host236 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged236_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host236 = -2527213076640000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host236).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host236 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged236_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host236 = -878243195977503339422880 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host236).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host236 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged236_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host236 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host236).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host236 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged236_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host236 = -2126396904824933571628800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host236).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host236 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged236_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host236 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host236).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host236 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged236_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host236 = -2948919741290026498752000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host236).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host236 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged236_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host236 = 559059785646356248041600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host236).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host236 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged236_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host236 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host236).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host236 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged236_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host236 = -3899839205673607849862400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host236).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host236 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged236_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host236 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host236).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host236 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged236_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host236 = 6731590841004253586860800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host236).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host236 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged236_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host236 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host236).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host236 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged236_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host236 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host236).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host236 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged236_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host236 = 2237148099603487416960000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host236).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host236 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged236_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host236 = -807008889945600000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host236).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host236 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged236_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host236 = 1267379925430721424708480 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host236).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host236 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged236_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host236 = -267918442808793189148800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host236).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host236 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged236_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host236 = -1403387088477967561000320 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host236).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host236 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged236_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host236 = -58282977896013333244320 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host236).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked237 : score (matrix 8 0x2580473) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host237 = matrix 8 0x2580473 :=
    padded_eq 0x2580473 Erdos23Certificate103R1H8Core.padding237 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host237 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags237_4, Erdos23Certificate103R1H8Core.tagsOK237_4, Erdos23Certificate103R1H8Core.tagLabelsOK237_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host237 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags237_5, Erdos23Certificate103R1H8Core.tagsOK237_5, Erdos23Certificate103R1H8Core.tagLabelsOK237_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host237 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags237_6, Erdos23Certificate103R1H8Core.tagsOK237_6, Erdos23Certificate103R1H8Core.tagLabelsOK237_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host237 = 1851052177382400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host237).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host237 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged237_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host237 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host237).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host237 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged237_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host237 = -487971243456000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host237).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host237 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged237_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host237 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host237).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host237 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged237_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host237 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host237).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host237 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged237_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host237 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host237).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host237 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged237_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host237 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host237).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host237 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged237_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host237 = 11999807785865015023680000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host237).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host237 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged237_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host237 = -1976293076121633540499200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host237).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host237 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged237_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host237 = -19367290112632065088732800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host237).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host237 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged237_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host237 = 7894075197907829505657600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host237).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host237 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged237_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host237 = -6649602077657200019212800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host237).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host237 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged237_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host237 = 1790510265264967348032000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host237).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host237 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged237_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host237 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host237).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host237 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged237_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host237 = 2985438395393451350438400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host237).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host237 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged237_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host237 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host237).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host237 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged237_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host237 = 1680889934753958278995200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host237).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host237 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged237_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host237 = 273760516033781611463040 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host237).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host237 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged237_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host237 = -153235742750466662259360 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host237).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host237 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged237_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host237 = 100630881435780386087040 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host237).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host237 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged237_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host237 = -58227098580181806350880 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host237).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked238 : score (matrix 8 0x873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host238 = matrix 8 0x873 :=
    padded_eq 0x873 Erdos23Certificate103R1H8Core.padding238 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host238 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags238_4, Erdos23Certificate103R1H8Core.tagsOK238_4, Erdos23Certificate103R1H8Core.tagLabelsOK238_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host238 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags238_5, Erdos23Certificate103R1H8Core.tagsOK238_5, Erdos23Certificate103R1H8Core.tagLabelsOK238_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host238 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags238_6, Erdos23Certificate103R1H8Core.tagsOK238_6, Erdos23Certificate103R1H8Core.tagLabelsOK238_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host238 = -14910252910617600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host238).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host238 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged238_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host238 = 167218249728000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host238).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host238 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged238_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host238 = 0 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host238).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host238 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged238_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host238 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host238).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host238 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged238_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host238 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host238).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host238 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged238_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host238 = 5578084062227430134265600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host238).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host238 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged238_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host238 = 165204380225032414905600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host238).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host238 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged238_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host238 = -587958163218086901120000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host238).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host238 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged238_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host238 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host238).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host238 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged238_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host238 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host238).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host238 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged238_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host238 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host238).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host238 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged238_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host238 = 974861741605550456908800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host238).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host238 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged238_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host238 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host238).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host238 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged238_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host238 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host238).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host238 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged238_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host238 = 7109381418838531383292800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host238).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host238 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged238_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host238 = -1827901788732274700390400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host238).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host238 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged238_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host238 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host238).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host238 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged238_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host238 = -451327119930530898226560 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host238).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host238 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged238_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host238 = -872817041388403214572800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host238).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host238 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged238_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host238 = 4597299491410893059940480 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host238).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host238 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged238_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host238 = -58207679851458264996480 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host238).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked239 : score (matrix 8 0x20873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host239 = matrix 8 0x20873 :=
    padded_eq 0x20873 Erdos23Certificate103R1H8Core.padding239 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host239 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags239_4, Erdos23Certificate103R1H8Core.tagsOK239_4, Erdos23Certificate103R1H8Core.tagLabelsOK239_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host239 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags239_5, Erdos23Certificate103R1H8Core.tagsOK239_5, Erdos23Certificate103R1H8Core.tagLabelsOK239_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host239 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags239_6, Erdos23Certificate103R1H8Core.tagsOK239_6, Erdos23Certificate103R1H8Core.tagLabelsOK239_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host239 = -8754249574886400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host239).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host239 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged239_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host239 = -4400480256000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host239).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host239 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged239_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host239 = -177128618112000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host239).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host239 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged239_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host239 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host239).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host239 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged239_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host239 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host239).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host239 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged239_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host239 = 254334644926129516780800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host239).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host239 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged239_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host239 = 5170950349232022821145600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host239).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host239 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged239_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host239 = -506125508280144140534400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host239).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host239 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged239_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host239 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host239).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host239 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged239_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host239 = -533518149357656704454400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host239).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host239 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged239_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host239 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host239).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host239 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged239_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host239 = -3933778640729082466809600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host239).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host239 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged239_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host239 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host239).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host239 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged239_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host239 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host239).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host239 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged239_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host239 = 4256250383843050803993600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host239).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host239 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged239_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host239 = 2300974161292865464430400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host239).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host239 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged239_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host239 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host239).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host239 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged239_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host239 = -376728536551150416623040 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host239).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host239 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged239_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host239 = 96410085558570570672000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host239).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host239 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged239_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host239 = 2148739917270747720414720 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host239).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host239 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged239_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host239 = -58269966049046830984320 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host239).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow225 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[225 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked225
  · exact checked226
  · exact checked227
  · exact checked228
  · exact checked229
  · exact checked230
  · exact checked231
  · exact checked232
  · exact checked233
  · exact checked234
  · exact checked235
  · exact checked236
  · exact checked237
  · exact checked238
  · exact checked239
end Erdos23Certificate103R1H8
