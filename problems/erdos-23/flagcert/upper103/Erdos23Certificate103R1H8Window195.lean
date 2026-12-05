import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8CoreTaggedHost195
import Erdos23Certificate103R1H8CoreTaggedHost196
import Erdos23Certificate103R1H8CoreTaggedHost197
import Erdos23Certificate103R1H8CoreHost198
import Erdos23Certificate103R1H8CoreTaggedHost199
import Erdos23Certificate103R1H8CoreTaggedHost200
import Erdos23Certificate103R1H8CoreTaggedHost201
import Erdos23Certificate103R1H8CoreTaggedHost202
import Erdos23Certificate103R1H8CoreTaggedHost203
import Erdos23Certificate103R1H8CoreTaggedHost204
import Erdos23Certificate103R1H8CoreTaggedHost205
import Erdos23Certificate103R1H8CoreTaggedHost206
import Erdos23Certificate103R1H8CoreTaggedHost207
import Erdos23Certificate103R1H8CoreTaggedHost208
import Erdos23Certificate103R1H8CoreTaggedHost209

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked195 : score (matrix 8 0x8109b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host195 = matrix 8 0x8109b13 :=
    padded_eq 0x8109b13 Erdos23Certificate103R1H8Core.padding195 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host195 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags195_4, Erdos23Certificate103R1H8Core.tagsOK195_4, Erdos23Certificate103R1H8Core.tagLabelsOK195_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host195 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags195_5, Erdos23Certificate103R1H8Core.tagsOK195_5, Erdos23Certificate103R1H8Core.tagLabelsOK195_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host195 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags195_6, Erdos23Certificate103R1H8Core.tagsOK195_6, Erdos23Certificate103R1H8Core.tagLabelsOK195_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host195 = -163240655846400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host195).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host195 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged195_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host195 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host195).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host195 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged195_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host195 = -1124181794112000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host195).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host195 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged195_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host195 = 397467383259974161372800 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host195).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host195 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged195_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host195 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host195).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host195 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged195_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host195 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host195).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host195 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged195_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host195 = 9245632608373109891040000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host195).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host195 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged195_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host195 = -11685982274878786546233600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host195).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host195 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged195_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host195 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host195).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host195 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged195_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host195 = 20262275394062718579321600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host195).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host195 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged195_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host195 = -7065947398296229479936000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host195).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host195 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged195_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host195 = -11024958490088138381905920 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host195).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host195 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged195_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host195 = 3678103152956837179584000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host195).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host195 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged195_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host195 = -5696748812119328629718400 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host195).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host195 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged195_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host195 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host195).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host195 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged195_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host195 = -183411856557356534841600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host195).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host195 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged195_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host195 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host195).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host195 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged195_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host195 = 3023032733726278928880960 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host195).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host195 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged195_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host195 = -179593146986529090245760 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host195).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host195 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged195_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host195 = 459481100599197650360640 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host195).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host195 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged195_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host195 = -58072055906652272321280 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host195).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked196 : score (matrix 8 0x8509b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host196 = matrix 8 0x8509b13 :=
    padded_eq 0x8509b13 Erdos23Certificate103R1H8Core.padding196 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host196 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags196_4, Erdos23Certificate103R1H8Core.tagsOK196_4, Erdos23Certificate103R1H8Core.tagLabelsOK196_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host196 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags196_5, Erdos23Certificate103R1H8Core.tagsOK196_5, Erdos23Certificate103R1H8Core.tagLabelsOK196_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host196 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags196_6, Erdos23Certificate103R1H8Core.tagsOK196_6, Erdos23Certificate103R1H8Core.tagLabelsOK196_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host196 = 847030706150400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host196).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host196 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged196_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host196 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host196).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host196 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged196_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host196 = -834432369888000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host196).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host196 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged196_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host196 = -923575041842391603211200 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host196).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host196 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged196_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host196 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host196).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host196 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged196_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host196 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host196).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host196 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged196_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host196 = 4739138411460210265910400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host196).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host196 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged196_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host196 = -3552762124419592407984000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host196).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host196 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged196_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host196 = 318467675984188213094400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host196).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host196 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged196_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host196 = -1552128346731172081852800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host196).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host196 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged196_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host196 = 5222687513003556992726400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host196).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host196 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged196_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host196 = -3207696158979257837126400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host196).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host196 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged196_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host196 = -436497973521517588521600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host196).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host196 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged196_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host196 = -3963843551877600720960000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host196).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host196 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged196_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host196 = 3747788821258218089366400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host196).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host196 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged196_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host196 = -1401392124581760457833600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host196).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host196 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged196_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host196 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host196).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host196 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged196_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host196 = -61178523540057802430400 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host196).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host196 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged196_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host196 = 86878881055829933239680 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host196).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host196 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged196_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host196 = 913317958629972997025280 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host196).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host196 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged196_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host196 = -58196247838974008557440 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host196).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked197 : score (matrix 8 0x9109b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host197 = matrix 8 0x9109b13 :=
    padded_eq 0x9109b13 Erdos23Certificate103R1H8Core.padding197 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host197 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags197_4, Erdos23Certificate103R1H8Core.tagsOK197_4, Erdos23Certificate103R1H8Core.tagLabelsOK197_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host197 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags197_5, Erdos23Certificate103R1H8Core.tagsOK197_5, Erdos23Certificate103R1H8Core.tagLabelsOK197_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host197 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags197_6, Erdos23Certificate103R1H8Core.tagsOK197_6, Erdos23Certificate103R1H8Core.tagLabelsOK197_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host197 = -1648894136601600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host197).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host197 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged197_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host197 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host197).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host197 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged197_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host197 = 362445929184000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host197).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host197 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged197_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host197 = -903124124900025838627200 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host197).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host197 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged197_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host197 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host197).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host197 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged197_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host197 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host197).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host197 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged197_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host197 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host197).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host197 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged197_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host197 = -5340120010537985163072000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host197).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host197 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged197_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host197 = -18884123322962428080000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host197).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host197 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged197_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host197 = 9333728490976564015526400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host197).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host197 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged197_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host197 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host197).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host197 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged197_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host197 = -3178147172803750327334400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host197).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host197 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged197_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host197 = -9341833062090239657049600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host197).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host197 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged197_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host197 = 3993261860864272637740800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host197).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host197 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged197_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host197 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host197).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host197 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged197_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host197 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host197).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host197 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged197_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host197 = -1575410206464961949145600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host197).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host197 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged197_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host197 = 6818167968040785627605760 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host197).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host197 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged197_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host197 = -795750216826065613724160 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host197).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host197 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged197_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host197 = 2236511954176245672518400 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host197).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host197 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged197_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host197 = -58046850305723023641600 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host197).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked198 : score (matrix 8 0x33) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host198 = matrix 8 0x33 :=
    padded_eq 0x33 Erdos23Certificate103R1H8Core.padding198 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host198 = -27713417971507200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host198).trans Erdos23Certificate103R1H8Core.value198_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host198 = 3053933297664000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host198).trans Erdos23Certificate103R1H8Core.value198_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host198 = 0 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host198).trans Erdos23Certificate103R1H8Core.value198_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host198 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host198).trans Erdos23Certificate103R1H8Core.value198_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host198 = -1376743562880000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host198).trans Erdos23Certificate103R1H8Core.value198_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host198 = -18312085521188839862323200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host198).trans Erdos23Certificate103R1H8Core.value198_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host198 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host198).trans Erdos23Certificate103R1H8Core.value198_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host198 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host198).trans Erdos23Certificate103R1H8Core.value198_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host198 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host198).trans Erdos23Certificate103R1H8Core.value198_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host198 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host198).trans Erdos23Certificate103R1H8Core.value198_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host198 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host198).trans Erdos23Certificate103R1H8Core.value198_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host198 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host198).trans Erdos23Certificate103R1H8Core.value198_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host198 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host198).trans Erdos23Certificate103R1H8Core.value198_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host198 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host198).trans Erdos23Certificate103R1H8Core.value198_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host198 = 16714753116272861181004800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host198).trans Erdos23Certificate103R1H8Core.value198_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host198 = 5766768508381837774848000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host198).trans Erdos23Certificate103R1H8Core.value198_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host198 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host198).trans Erdos23Certificate103R1H8Core.value198_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host198 = -3204692313443058717818880 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host198).trans Erdos23Certificate103R1H8Core.value198_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host198 = 25013225972782341496166400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host198).trans Erdos23Certificate103R1H8Core.value198_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host198 = 0 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host198).trans Erdos23Certificate103R1H8Core.value198_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host198 = -58258473918058128122880 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host198).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked199 : score (matrix 8 0x4033) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host199 = matrix 8 0x4033 :=
    padded_eq 0x4033 Erdos23Certificate103R1H8Core.padding199 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host199 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags199_4, Erdos23Certificate103R1H8Core.tagsOK199_4, Erdos23Certificate103R1H8Core.tagLabelsOK199_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host199 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags199_5, Erdos23Certificate103R1H8Core.tagsOK199_5, Erdos23Certificate103R1H8Core.tagLabelsOK199_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host199 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags199_6, Erdos23Certificate103R1H8Core.tagsOK199_6, Erdos23Certificate103R1H8Core.tagLabelsOK199_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host199 = -24044893617254400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host199).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host199 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged199_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host199 = 1839400747008000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host199).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host199 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged199_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host199 = 1250801302272000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host199).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host199 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged199_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host199 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host199).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host199 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged199_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host199 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host199).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host199 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged199_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host199 = -13846452634268497013990400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host199).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host199 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged199_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host199 = -31760104813740587951539200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host199).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host199 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged199_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host199 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host199).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host199 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged199_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host199 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host199).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host199 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged199_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host199 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host199).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host199 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged199_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host199 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host199).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host199 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged199_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host199 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host199).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host199 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged199_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host199 = 25472822658393310383744000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host199).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host199 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged199_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host199 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host199).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host199 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged199_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host199 = 1225222736133777649075200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host199).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host199 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged199_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host199 = 26727821902985107172083200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host199).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host199 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged199_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host199 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host199).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host199 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged199_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host199 = -1602346156721529358909440 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host199).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host199 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged199_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host199 = 14679500575273637988787200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host199).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host199 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged199_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host199 = 0 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host199).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host199 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged199_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host199 = -58227299919181130749440 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host199).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked200 : score (matrix 8 0x8004033) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host200 = matrix 8 0x8004033 :=
    padded_eq 0x8004033 Erdos23Certificate103R1H8Core.padding200 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host200 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags200_4, Erdos23Certificate103R1H8Core.tagsOK200_4, Erdos23Certificate103R1H8Core.tagLabelsOK200_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host200 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags200_5, Erdos23Certificate103R1H8Core.tagsOK200_5, Erdos23Certificate103R1H8Core.tagLabelsOK200_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host200 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags200_6, Erdos23Certificate103R1H8Core.tagsOK200_6, Erdos23Certificate103R1H8Core.tagLabelsOK200_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host200 = -22607899156684800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host200).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host200 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged200_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host200 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host200).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host200 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged200_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host200 = 624318829440000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host200).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host200 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged200_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host200 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host200).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host200 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged200_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host200 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host200).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host200 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged200_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host200 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host200).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host200 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged200_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host200 = -132130239183016308737740800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host200).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host200 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged200_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host200 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host200).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host200 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged200_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host200 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host200).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host200 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged200_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host200 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host200).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host200 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged200_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host200 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host200).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host200 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged200_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host200 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host200).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host200 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged200_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host200 = 89038915007154620767488000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host200).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host200 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged200_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host200 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host200).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host200 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged200_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host200 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host200).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host200 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged200_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host200 = -9842811013106864963020800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host200).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host200 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged200_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host200 = 67478220113733744926054400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host200).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host200 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged200_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host200 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host200).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host200 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged200_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host200 = 7381226870239359268454400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host200).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host200 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged200_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host200 = 0 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host200).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host200 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged200_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host200 = -58268532240248738764800 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host200).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked201 : score (matrix 8 0xc033) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host201 = matrix 8 0xc033 :=
    padded_eq 0xc033 Erdos23Certificate103R1H8Core.padding201 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host201 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags201_4, Erdos23Certificate103R1H8Core.tagsOK201_4, Erdos23Certificate103R1H8Core.tagLabelsOK201_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host201 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags201_5, Erdos23Certificate103R1H8Core.tagsOK201_5, Erdos23Certificate103R1H8Core.tagLabelsOK201_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host201 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags201_6, Erdos23Certificate103R1H8Core.tagsOK201_6, Erdos23Certificate103R1H8Core.tagLabelsOK201_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host201 = -16625289908505600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host201).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host201 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged201_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host201 = 831690768384000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host201).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host201 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged201_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host201 = 1447416919872000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host201).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host201 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged201_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host201 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host201).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host201 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged201_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host201 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host201).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host201 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged201_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host201 = -3384208190943073639891200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host201).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host201 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged201_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host201 = -3920490712994235897254400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host201).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host201 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged201_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host201 = 12016369691260206526137600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host201).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host201 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged201_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host201 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host201).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host201 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged201_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host201 = -5631449122825409913696000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host201).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host201 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged201_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host201 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host201).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host201 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged201_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host201 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host201).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host201 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged201_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host201 = 9216286332992193260620800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host201).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host201 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged201_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host201 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host201).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host201 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged201_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host201 = 354275410025585301096000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host201).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host201 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged201_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host201 = 2162868519866140319356800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host201).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host201 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged201_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host201 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host201).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host201 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged201_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host201 = 372524138786411669544960 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host201).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host201 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged201_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host201 = 1849529552965525971835200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host201).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host201 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged201_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host201 = 1252228775607163742680320 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host201).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host201 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged201_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host201 = -58247825509092659569920 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host201).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked202 : score (matrix 8 0x20c033) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host202 = matrix 8 0x20c033 :=
    padded_eq 0x20c033 Erdos23Certificate103R1H8Core.padding202 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host202 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags202_4, Erdos23Certificate103R1H8Core.tagsOK202_4, Erdos23Certificate103R1H8Core.tagLabelsOK202_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host202 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags202_5, Erdos23Certificate103R1H8Core.tagsOK202_5, Erdos23Certificate103R1H8Core.tagLabelsOK202_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host202 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags202_6, Erdos23Certificate103R1H8Core.tagsOK202_6, Erdos23Certificate103R1H8Core.tagLabelsOK202_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host202 = -7583753211264000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host202).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host202 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged202_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host202 = 743681163264000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host202).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host202 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged202_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host202 = 1312476471456000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host202).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host202 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged202_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host202 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host202).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host202 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged202_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host202 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host202).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host202 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged202_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host202 = 304029353096404524633600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host202).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host202 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged202_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host202 = 4105177892674521183187200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host202).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host202 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged202_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host202 = -4191260151762214961356800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host202).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host202 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged202_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host202 = 95539026791122899609600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host202).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host202 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged202_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host202 = -22572517216457344972492800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host202).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host202 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged202_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host202 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host202).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host202 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged202_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host202 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host202).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host202 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged202_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host202 = 10059669726409385925350400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host202).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host202 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged202_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host202 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host202).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host202 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged202_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host202 = 104370386095233916435200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host202).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host202 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged202_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host202 = 18280916427115443601872000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host202).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host202 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged202_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host202 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host202).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host202 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged202_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host202 = -21605331702835035841920 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host202).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host202 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged202_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host202 = -628251187254176538552000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host202).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host202 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged202_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host202 = -66661065646205350364160 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host202).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host202 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged202_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host202 = -58187717184664807519680 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host202).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked203 : score (matrix 8 0x40c033) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host203 = matrix 8 0x40c033 :=
    padded_eq 0x40c033 Erdos23Certificate103R1H8Core.padding203 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host203 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags203_4, Erdos23Certificate103R1H8Core.tagsOK203_4, Erdos23Certificate103R1H8Core.tagLabelsOK203_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host203 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags203_5, Erdos23Certificate103R1H8Core.tagsOK203_5, Erdos23Certificate103R1H8Core.tagLabelsOK203_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host203 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags203_6, Erdos23Certificate103R1H8Core.tagsOK203_6, Erdos23Certificate103R1H8Core.tagLabelsOK203_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host203 = -10413657704217600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host203).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host203 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged203_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host203 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host203).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host203 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged203_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host203 = 961888092672000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host203).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host203 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged203_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host203 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host203).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host203 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged203_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host203 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host203).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host203 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged203_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host203 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host203).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host203 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged203_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host203 = -43398749450104689701721600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host203).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host203 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged203_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host203 = -4307536136205502616908800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host203).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host203 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged203_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host203 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host203).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host203 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged203_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host203 = 11219537464973964852134400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host203).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host203 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged203_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host203 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host203).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host203 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged203_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host203 = 13963249828453550456908800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host203).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host203 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged203_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host203 = 3430429984297385925350400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host203).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host203 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged203_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host203 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host203).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host203 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged203_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host203 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host203).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host203 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged203_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host203 = -1957975670691624523737600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host203).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host203 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged203_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host203 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host203).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host203 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged203_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host203 = -151005405321756804689280 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host203).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host203 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged203_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host203 = 37966236778378183142400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host203).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host203 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged203_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host203 = 130993589049289157829120 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host203).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host203 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged203_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host203 = -30484859170316605071692160 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host203).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked204 : score (matrix 8 0x100c033) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host204 = matrix 8 0x100c033 :=
    padded_eq 0x100c033 Erdos23Certificate103R1H8Core.padding204 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host204 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags204_4, Erdos23Certificate103R1H8Core.tagsOK204_4, Erdos23Certificate103R1H8Core.tagLabelsOK204_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host204 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags204_5, Erdos23Certificate103R1H8Core.tagsOK204_5, Erdos23Certificate103R1H8Core.tagLabelsOK204_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host204 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags204_6, Erdos23Certificate103R1H8Core.tagsOK204_6, Erdos23Certificate103R1H8Core.tagLabelsOK204_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host204 = -12937674783744000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host204).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host204 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged204_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host204 = 743681163264000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host204).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host204 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged204_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host204 = -405415938240000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host204).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host204 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged204_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host204 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host204).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host204 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged204_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host204 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host204).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host204 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged204_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host204 = -1510241406651103754112000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host204).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host204 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged204_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host204 = 11224290936630638561011200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host204).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host204 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged204_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host204 = -7868519716160416318272000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host204).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host204 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged204_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host204 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host204).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host204 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged204_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host204 = -3779467442556466083609600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host204).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host204 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged204_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host204 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host204).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host204 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged204_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host204 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host204).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host204 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged204_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host204 = -3198809757814614074649600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host204).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host204 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged204_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host204 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host204).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host204 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged204_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host204 = -239780835916804167696000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host204).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host204 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged204_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host204 = -2182035308988828320985600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host204).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host204 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged204_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host204 = 12662200850966800017561600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host204).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host204 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged204_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host204 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host204).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host204 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged204_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host204 = -95549906605241455334400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host204).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host204 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged204_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host204 = 381918779064835164673920 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host204).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host204 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged204_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host204 = -7205403366751200431412480 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host204).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked205 : score (matrix 8 0x200c033) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host205 = matrix 8 0x200c033 :=
    padded_eq 0x200c033 Erdos23Certificate103R1H8Core.padding205 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host205 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags205_4, Erdos23Certificate103R1H8Core.tagsOK205_4, Erdos23Certificate103R1H8Core.tagLabelsOK205_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host205 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags205_5, Erdos23Certificate103R1H8Core.tagsOK205_5, Erdos23Certificate103R1H8Core.tagLabelsOK205_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host205 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags205_6, Erdos23Certificate103R1H8Core.tagsOK205_6, Erdos23Certificate103R1H8Core.tagLabelsOK205_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host205 = -13581860761267200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host205).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host205 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged205_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host205 = 371840581632000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host205).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host205 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged205_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host205 = 1805055472704000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host205).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host205 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged205_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host205 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host205).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host205 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged205_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host205 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host205).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host205 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged205_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host205 = -1899591751873964210553600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host205).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host205 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged205_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host205 = 14349783858804055123315200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host205).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host205 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged205_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host205 = 2178218018025527497632000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host205).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host205 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged205_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host205 = 14254775876032503925334400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host205).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host205 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged205_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host205 = -16033697833367188942272000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host205).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host205 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged205_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host205 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host205).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host205 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged205_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host205 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host205).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host205 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged205_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host205 = 6835141820286844089638400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host205).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host205 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged205_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host205 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host205).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host205 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged205_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host205 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host205).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host205 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged205_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host205 = -7940347072513062177254400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host205).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host205 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged205_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host205 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host205).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host205 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged205_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host205 = 209825983462640090050560 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host205).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host205 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged205_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host205 = -542346398339840000913600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host205).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host205 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged205_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host205 = -64953896792933547028800 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host205).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host205 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged205_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host205 = -58156103206618152051840 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host205).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked206 : score (matrix 8 0x800c033) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host206 = matrix 8 0x800c033 :=
    padded_eq 0x800c033 Erdos23Certificate103R1H8Core.padding206 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host206 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags206_4, Erdos23Certificate103R1H8Core.tagsOK206_4, Erdos23Certificate103R1H8Core.tagLabelsOK206_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host206 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags206_5, Erdos23Certificate103R1H8Core.tagsOK206_5, Erdos23Certificate103R1H8Core.tagLabelsOK206_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host206 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags206_6, Erdos23Certificate103R1H8Core.tagsOK206_6, Erdos23Certificate103R1H8Core.tagLabelsOK206_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host206 = -13300559991590400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host206).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host206 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged206_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host206 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host206).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host206 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged206_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host206 = 261068014656000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host206).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host206 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged206_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host206 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host206).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host206 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged206_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host206 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host206).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host206 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged206_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host206 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host206).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host206 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged206_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host206 = -31969037695022466625555200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host206).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host206 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged206_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host206 = 2320684253112299813395200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host206).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host206 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged206_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host206 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host206).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host206 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged206_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host206 = 1041915872061394155993600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host206).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host206 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged206_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host206 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host206).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host206 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged206_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host206 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host206).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host206 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged206_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host206 = 23326403085420860091916800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host206).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host206 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged206_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host206 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host206).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host206 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged206_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host206 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host206).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host206 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged206_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host206 = -2491337147769144322387200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host206).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host206 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged206_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host206 = 17284792288275386921126400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host206).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host206 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged206_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host206 = 29377971030416372193600 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host206).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host206 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged206_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host206 = 3228256158955337880918720 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host206).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host206 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged206_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host206 = 210285700190207856654720 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host206).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host206 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged206_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host206 = -58151490680107855743360 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host206).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked207 : score (matrix 8 0x84033) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host207 = matrix 8 0x84033 :=
    padded_eq 0x84033 Erdos23Certificate103R1H8Core.padding207 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host207 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags207_4, Erdos23Certificate103R1H8Core.tagsOK207_4, Erdos23Certificate103R1H8Core.tagLabelsOK207_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host207 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags207_5, Erdos23Certificate103R1H8Core.tagsOK207_5, Erdos23Certificate103R1H8Core.tagLabelsOK207_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host207 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags207_6, Erdos23Certificate103R1H8Core.tagsOK207_6, Erdos23Certificate103R1H8Core.tagLabelsOK207_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host207 = -18540652531968000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host207).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host207 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged207_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host207 = 831690768384000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host207).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host207 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged207_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host207 = 3254906491392000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host207).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host207 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged207_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host207 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host207).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host207 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged207_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host207 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host207).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host207 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged207_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host207 = -9084580646721417310464000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host207).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host207 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged207_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host207 = -5965495327855086573772800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host207).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host207 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged207_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host207 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host207).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host207 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged207_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host207 = -16881067764156063859430400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host207).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host207 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged207_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host207 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host207).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host207 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged207_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host207 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host207).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host207 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged207_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host207 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host207).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host207 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged207_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host207 = 27463065771140959313088000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host207).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host207 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged207_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host207 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host207).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host207 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged207_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host207 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host207).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host207 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged207_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host207 = 11394692827240595636736000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host207).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host207 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged207_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host207 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host207).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host207 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged207_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host207 = -754045250221896168898560 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host207).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host207 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged207_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host207 = 8223405839279028759427200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host207).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host207 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged207_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host207 = 0 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host207).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host207 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged207_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host207 = -58079823485880203314560 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host207).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked208 : score (matrix 8 0x2084033) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host208 = matrix 8 0x2084033 :=
    padded_eq 0x2084033 Erdos23Certificate103R1H8Core.padding208 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host208 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags208_4, Erdos23Certificate103R1H8Core.tagsOK208_4, Erdos23Certificate103R1H8Core.tagLabelsOK208_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host208 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags208_5, Erdos23Certificate103R1H8Core.tagsOK208_5, Erdos23Certificate103R1H8Core.tagLabelsOK208_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host208 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags208_6, Erdos23Certificate103R1H8Core.tagsOK208_6, Erdos23Certificate103R1H8Core.tagLabelsOK208_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host208 = -11822170505472000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host208).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host208 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged208_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host208 = 743681163264000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host208).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host208 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged208_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host208 = 5262257145600000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host208).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host208 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged208_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host208 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host208).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host208 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged208_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host208 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host208).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host208 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged208_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host208 = -615619177379715550464000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host208).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host208 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged208_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host208 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host208).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host208 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged208_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host208 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host208).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host208 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged208_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host208 = -87129556175112032831961600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host208).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host208 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged208_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host208 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host208).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host208 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged208_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host208 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host208).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host208 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged208_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host208 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host208).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host208 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged208_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host208 = 50638296053582394368832000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host208).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host208 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged208_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host208 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host208).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host208 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged208_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host208 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host208).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host208 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged208_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host208 = 38983784277879427116902400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host208).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host208 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged208_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host208 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host208).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host208 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged208_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host208 = -801173078360764679454720 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host208).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host208 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged208_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host208 = 5283495928645930170892800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host208).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host208 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged208_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host208 = -601153059821205394379520 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host208).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host208 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged208_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host208 = -58157427173966799632640 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host208).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked209 : score (matrix 8 0x4084033) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host209 = matrix 8 0x4084033 :=
    padded_eq 0x4084033 Erdos23Certificate103R1H8Core.padding209 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host209 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags209_4, Erdos23Certificate103R1H8Core.tagsOK209_4, Erdos23Certificate103R1H8Core.tagLabelsOK209_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host209 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags209_5, Erdos23Certificate103R1H8Core.tagsOK209_5, Erdos23Certificate103R1H8Core.tagLabelsOK209_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host209 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags209_6, Erdos23Certificate103R1H8Core.tagsOK209_6, Erdos23Certificate103R1H8Core.tagLabelsOK209_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host209 = -14879851918848000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host209).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host209 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged209_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host209 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host209).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host209 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged209_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host209 = 2530433901312000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host209).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host209 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged209_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host209 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host209).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host209 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged209_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host209 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host209).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host209 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged209_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host209 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host209).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host209 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged209_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host209 = -45078902566284244941504000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host209).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host209 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged209_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host209 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host209).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host209 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged209_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host209 = -41236739779348132914470400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host209).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host209 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged209_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host209 = 38530644643623884084121600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host209).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host209 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged209_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host209 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host209).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host209 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged209_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host209 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host209).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host209 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged209_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host209 = 51566530939547150447078400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host209).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host209 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged209_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host209 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host209).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host209 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged209_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host209 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host209).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host209 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged209_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host209 = 6670408116077210688307200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host209).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host209 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged209_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host209 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host209).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host209 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged209_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host209 = 4428083036061644636160 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host209).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host209 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged209_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host209 = 1782429703846718938790400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host209).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host209 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged209_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host209 = 52497333404012858845440 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host209).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host209 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged209_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host209 = -58121543633339194195200 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host209).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow195 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[195 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked195
  · exact checked196
  · exact checked197
  · exact checked198
  · exact checked199
  · exact checked200
  · exact checked201
  · exact checked202
  · exact checked203
  · exact checked204
  · exact checked205
  · exact checked206
  · exact checked207
  · exact checked208
  · exact checked209
end Erdos23Certificate103R1H8
