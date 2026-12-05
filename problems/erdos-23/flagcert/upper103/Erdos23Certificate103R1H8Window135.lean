import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8CoreTaggedHost135
import Erdos23Certificate103R1H8CoreTaggedHost136
import Erdos23Certificate103R1H8CoreTaggedHost137
import Erdos23Certificate103R1H8CoreTaggedHost138
import Erdos23Certificate103R1H8CoreTaggedHost139
import Erdos23Certificate103R1H8CoreTaggedHost140
import Erdos23Certificate103R1H8CoreTaggedHost141
import Erdos23Certificate103R1H8CoreTaggedHost142
import Erdos23Certificate103R1H8CoreTaggedHost143
import Erdos23Certificate103R1H8CoreTaggedHost144
import Erdos23Certificate103R1H8CoreTaggedHost145
import Erdos23Certificate103R1H8CoreTaggedHost146
import Erdos23Certificate103R1H8CoreTaggedHost147
import Erdos23Certificate103R1H8CoreTaggedHost148
import Erdos23Certificate103R1H8CoreTaggedHost149

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked135 : score (matrix 8 0x910713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host135 = matrix 8 0x910713 :=
    padded_eq 0x910713 Erdos23Certificate103R1H8Core.padding135 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host135 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags135_4, Erdos23Certificate103R1H8Core.tagsOK135_4, Erdos23Certificate103R1H8Core.tagLabelsOK135_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host135 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags135_5, Erdos23Certificate103R1H8Core.tagsOK135_5, Erdos23Certificate103R1H8Core.tagLabelsOK135_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host135 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags135_6, Erdos23Certificate103R1H8Core.tagsOK135_6, Erdos23Certificate103R1H8Core.tagLabelsOK135_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host135 = -3384865798272000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host135).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host135 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged135_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host135 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host135).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host135 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged135_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host135 = 134706000576000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host135).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host135 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged135_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host135 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host135).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host135 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged135_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host135 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host135).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host135 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged135_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host135 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host135).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host135 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged135_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host135 = 4017700492587053456284800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host135).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host135 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged135_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host135 = 3023868138896853901411200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host135).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host135 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged135_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host135 = -5121621736492231370606400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host135).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host135 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged135_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host135 = -2311593697199563709544000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host135).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host135 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged135_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host135 = -761898816290202517152000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host135).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host135 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged135_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host135 = -1993079306789361703756800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host135).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host135 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged135_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host135 = 7043931251011994725612800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host135).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host135 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged135_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host135 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host135).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host135 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged135_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host135 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host135).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host135 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged135_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host135 = -1520774344576576050969600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host135).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host135 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged135_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host135 = -1958783787115467288192000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host135).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host135 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged135_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host135 = 858968307640720810464000 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host135).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host135 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged135_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host135 = 2049395012662422973701120 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host135).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host135 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged135_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host135 = -134145049853984552688960 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host135).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host135 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged135_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host135 = -58193333214341325435840 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host135).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked136 : score (matrix 8 0xd10713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host136 = matrix 8 0xd10713 :=
    padded_eq 0xd10713 Erdos23Certificate103R1H8Core.padding136 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host136 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags136_4, Erdos23Certificate103R1H8Core.tagsOK136_4, Erdos23Certificate103R1H8Core.tagLabelsOK136_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host136 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags136_5, Erdos23Certificate103R1H8Core.tagsOK136_5, Erdos23Certificate103R1H8Core.tagLabelsOK136_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host136 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags136_6, Erdos23Certificate103R1H8Core.tagsOK136_6, Erdos23Certificate103R1H8Core.tagLabelsOK136_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host136 = 288275026291200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host136).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host136 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged136_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host136 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host136).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host136 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged136_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host136 = -408008414976000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host136).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host136 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged136_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host136 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host136).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host136 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged136_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host136 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host136).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host136 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged136_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host136 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host136).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host136 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged136_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host136 = 170271804887513687260800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host136).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host136 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged136_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host136 = -4021345136828921383468800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host136).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host136 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged136_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host136 = -297740069260081697664000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host136).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host136 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged136_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host136 = -2284068447413399187100800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host136).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host136 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged136_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host136 = 8522716010416572853180800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host136).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host136 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged136_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host136 = -60299867599941893875200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host136).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host136 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged136_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host136 = 2348522163356740908220800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host136).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host136 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged136_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host136 = -2800783074961658818396800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host136).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host136 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged136_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host136 = 2614445358596540167737600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host136).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host136 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged136_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host136 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host136).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host136 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged136_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host136 = -3406203492878604765398400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host136).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host136 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged136_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host136 = -1356456729168559775084160 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host136).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host136 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged136_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host136 = 157066216287291277731360 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host136).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host136 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged136_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host136 = 475394986539559091313600 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host136).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host136 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged136_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host136 = -58213666711749535543200 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host136).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked137 : score (matrix 8 0x1910713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host137 = matrix 8 0x1910713 :=
    padded_eq 0x1910713 Erdos23Certificate103R1H8Core.padding137 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host137 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags137_4, Erdos23Certificate103R1H8Core.tagsOK137_4, Erdos23Certificate103R1H8Core.tagLabelsOK137_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host137 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags137_5, Erdos23Certificate103R1H8Core.tagsOK137_5, Erdos23Certificate103R1H8Core.tagLabelsOK137_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host137 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags137_6, Erdos23Certificate103R1H8Core.tagsOK137_6, Erdos23Certificate103R1H8Core.tagLabelsOK137_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host137 = -3276715124044800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host137).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host137 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged137_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host137 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host137).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host137 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged137_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host137 = -714627513600000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host137).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host137 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged137_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host137 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host137).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host137 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged137_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host137 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host137).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host137 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged137_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host137 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host137).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host137 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged137_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host137 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host137).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host137 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged137_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host137 = 316415826731784795436800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host137).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host137 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged137_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host137 = -9599703404113711673049600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host137).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host137 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged137_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host137 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host137).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host137 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged137_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host137 = 5513379643575262241280000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host137).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host137 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged137_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host137 = -2060643645088483784947200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host137).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host137 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged137_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host137 = 8275681895052935785939200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host137).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host137 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged137_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host137 = 132451065367410210048000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host137).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host137 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged137_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host137 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host137).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host137 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged137_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host137 = -1575213428582021399961600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host137).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host137 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged137_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host137 = -1597287808756926423360000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host137).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host137 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged137_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host137 = 492782517940359649161600 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host137).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host137 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged137_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host137 = 2431908774368183133966720 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host137).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host137 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged137_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host137 = 1603340170689151948439040 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host137).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host137 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged137_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host137 = -58231030460855517047040 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host137).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked138 : score (matrix 8 0x2110713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host138 = matrix 8 0x2110713 :=
    padded_eq 0x2110713 Erdos23Certificate103R1H8Core.padding138 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host138 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags138_4, Erdos23Certificate103R1H8Core.tagsOK138_4, Erdos23Certificate103R1H8Core.tagLabelsOK138_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host138 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags138_5, Erdos23Certificate103R1H8Core.tagsOK138_5, Erdos23Certificate103R1H8Core.tagLabelsOK138_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host138 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags138_6, Erdos23Certificate103R1H8Core.tagsOK138_6, Erdos23Certificate103R1H8Core.tagLabelsOK138_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host138 = -3747922636492800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host138).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host138 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged138_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host138 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host138).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host138 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged138_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host138 = 730869048000000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host138).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host138 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged138_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host138 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host138).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host138 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged138_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host138 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host138).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host138 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged138_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host138 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host138).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host138 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged138_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host138 = -21359903983542201888345600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host138).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host138 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged138_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host138 = 9862513765126231049856000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host138).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host138 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged138_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host138 = -6837440183332104163132800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host138).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host138 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged138_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host138 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host138).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host138 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged138_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host138 = -14705550296103432934137600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host138).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host138 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged138_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host138 = 12257163172957948884921600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host138).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host138 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged138_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host138 = 3366284774018323588761600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host138).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host138 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged138_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host138 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host138).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host138 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged138_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host138 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host138).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host138 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged138_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host138 = 11775923141698062665625600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host138).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host138 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged138_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host138 = 5304319276453676080588800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host138).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host138 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged138_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host138 = 290234368203173416245120 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host138).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host138 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged138_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host138 = -111629749900002406129920 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host138).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host138 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged138_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host138 = -1866879369449243043960000 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host138).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host138 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged138_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host138 = -5042018672362368749707200 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host138).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked139 : score (matrix 8 0x2310713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host139 = matrix 8 0x2310713 :=
    padded_eq 0x2310713 Erdos23Certificate103R1H8Core.padding139 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host139 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags139_4, Erdos23Certificate103R1H8Core.tagsOK139_4, Erdos23Certificate103R1H8Core.tagLabelsOK139_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host139 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags139_5, Erdos23Certificate103R1H8Core.tagsOK139_5, Erdos23Certificate103R1H8Core.tagLabelsOK139_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host139 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags139_6, Erdos23Certificate103R1H8Core.tagsOK139_6, Erdos23Certificate103R1H8Core.tagLabelsOK139_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host139 = -612445836326400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host139).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host139 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged139_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host139 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host139).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host139 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged139_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host139 = -645119811168000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host139).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host139 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged139_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host139 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host139).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host139 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged139_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host139 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host139).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host139 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged139_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host139 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host139).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host139 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged139_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host139 = -7760180724745702623580800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host139).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host139 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged139_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host139 = -888470384526526002710400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host139).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host139 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged139_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host139 = -5412956743542394892116800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host139).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host139 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged139_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host139 = -395887296106737313142400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host139).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host139 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged139_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host139 = -7343685833295267506995200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host139).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host139 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged139_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host139 = 14073493571520508080921600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host139).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host139 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged139_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host139 = 2376977101979869476835200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host139).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host139 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged139_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host139 = 6391596951154070434224000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host139).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host139 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged139_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host139 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host139).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host139 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged139_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host139 = 2616527698728781682275200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host139).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host139 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged139_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host139 = -1152466265216358061344000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host139).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host139 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged139_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host139 = -1141412301829689310054080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host139).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host139 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged139_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host139 = 837307682741394536996160 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host139).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host139 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged139_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host139 = -1001481915600127803144000 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host139).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host139 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged139_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host139 = -58204106232579301835520 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host139).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked140 : score (matrix 8 0x4110713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host140 = matrix 8 0x4110713 :=
    padded_eq 0x4110713 Erdos23Certificate103R1H8Core.padding140 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host140 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags140_4, Erdos23Certificate103R1H8Core.tagsOK140_4, Erdos23Certificate103R1H8Core.tagLabelsOK140_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host140 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags140_5, Erdos23Certificate103R1H8Core.tagsOK140_5, Erdos23Certificate103R1H8Core.tagLabelsOK140_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host140 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags140_6, Erdos23Certificate103R1H8Core.tagsOK140_6, Erdos23Certificate103R1H8Core.tagLabelsOK140_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host140 = -4390744803379200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host140).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host140 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged140_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host140 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host140).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host140 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged140_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host140 = -385597662048000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host140).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host140 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged140_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host140 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host140).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host140 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged140_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host140 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host140).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host140 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged140_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host140 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host140).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host140 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged140_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host140 = -13391367103547965077840000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host140).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host140 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged140_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host140 = -7005174065037939362284800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host140).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host140 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged140_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host140 = 12105489456474449440982400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host140).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host140 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged140_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host140 = 7653406247925318782481600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host140).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host140 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged140_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host140 = -115483341734908810272000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host140).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host140 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged140_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host140 = 12162951715518004813747200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host140).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host140 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged140_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host140 = -5121478519350375341664000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host140).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host140 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged140_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host140 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host140).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host140 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged140_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host140 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host140).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host140 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged140_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host140 = -1972221290896918357929600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host140).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host140 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged140_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host140 = 1488624533861429676326400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host140).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host140 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged140_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host140 = -195110236708376463750720 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host140).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host140 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged140_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host140 = 125898633276799786273440 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host140).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host140 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged140_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host140 = -1017379147376010975469440 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host140).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host140 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged140_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host140 = -58185583023691889399520 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host140).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked141 : score (matrix 8 0x4510713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host141 = matrix 8 0x4510713 :=
    padded_eq 0x4510713 Erdos23Certificate103R1H8Core.padding141 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host141 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags141_4, Erdos23Certificate103R1H8Core.tagsOK141_4, Erdos23Certificate103R1H8Core.tagLabelsOK141_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host141 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags141_5, Erdos23Certificate103R1H8Core.tagsOK141_5, Erdos23Certificate103R1H8Core.tagLabelsOK141_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host141 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags141_6, Erdos23Certificate103R1H8Core.tagsOK141_6, Erdos23Certificate103R1H8Core.tagLabelsOK141_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host141 = -26314675084800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host141).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host141 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged141_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host141 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host141).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host141 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged141_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host141 = -677602879968000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host141).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host141 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged141_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host141 = -833067216370827908657760 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host141).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host141 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged141_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host141 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host141).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host141 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged141_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host141 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host141).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host141 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged141_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host141 = -1475201028846002258563200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host141).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host141 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged141_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host141 = -1789881709918760029670400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host141).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host141 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged141_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host141 = 7186204687291983820526400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host141).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host141 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged141_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host141 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host141).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host141 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged141_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host141 = -11066792621367886257945600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host141).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host141 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged141_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host141 = 2387394286097911820294400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host141).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host141 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged141_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host141 = 9695355317864560375142400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host141).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host141 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged141_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host141 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host141).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host141 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged141_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host141 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host141).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host141 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged141_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host141 = -1491274696575557308608000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host141).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host141 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged141_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host141 = -900643265852119330406400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host141).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host141 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged141_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host141 = -882382659090174637428480 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host141).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host141 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged141_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host141 = 646618629897790571729280 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host141).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host141 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged141_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host141 = -830594489226079964465280 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host141).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host141 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged141_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host141 = -58182321147961108052640 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host141).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked142 : score (matrix 8 0x4910713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host142 = matrix 8 0x4910713 :=
    padded_eq 0x4910713 Erdos23Certificate103R1H8Core.padding142 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host142 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags142_4, Erdos23Certificate103R1H8Core.tagsOK142_4, Erdos23Certificate103R1H8Core.tagLabelsOK142_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host142 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags142_5, Erdos23Certificate103R1H8Core.tagsOK142_5, Erdos23Certificate103R1H8Core.tagLabelsOK142_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host142 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags142_6, Erdos23Certificate103R1H8Core.tagsOK142_6, Erdos23Certificate103R1H8Core.tagLabelsOK142_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host142 = -2664449984102400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host142).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host142 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged142_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host142 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host142).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host142 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged142_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host142 = 129932275200000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host142).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host142 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged142_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host142 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host142).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host142 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged142_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host142 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host142).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host142 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged142_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host142 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host142).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host142 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged142_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host142 = -1723357374326888698828800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host142).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host142 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged142_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host142 = -1868614879554566904441600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host142).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host142 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged142_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host142 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host142).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host142 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged142_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host142 = 47520090295724262758400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host142).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host142 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged142_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host142 = 13199914124279811370540800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host142).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host142 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged142_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host142 = -6385152320753849521344000 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host142).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host142 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged142_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host142 = -1402941138766470421286400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host142).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host142 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged142_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host142 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host142).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host142 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged142_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host142 = 6655735812489031186099200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host142).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host142 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged142_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host142 = -324419850090052213651200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host142).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host142 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged142_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host142 = -6003304490269087752672000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host142).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host142 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged142_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host142 = -410176578073529473955520 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host142).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host142 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged142_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host142 = 21616678136014980405120 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host142).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host142 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged142_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host142 = 669472671491355648026880 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host142).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host142 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged142_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host142 = -58224964044907538349120 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host142).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked143 : score (matrix 8 0x1b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host143 = matrix 8 0x1b13 :=
    padded_eq 0x1b13 Erdos23Certificate103R1H8Core.padding143 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host143 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags143_4, Erdos23Certificate103R1H8Core.tagsOK143_4, Erdos23Certificate103R1H8Core.tagLabelsOK143_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host143 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags143_5, Erdos23Certificate103R1H8Core.tagsOK143_5, Erdos23Certificate103R1H8Core.tagLabelsOK143_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host143 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags143_6, Erdos23Certificate103R1H8Core.tagsOK143_6, Erdos23Certificate103R1H8Core.tagLabelsOK143_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host143 = -10798421979571200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host143).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host143 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged143_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host143 = -4400480256000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host143).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host143 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged143_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host143 = 0 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host143).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host143 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged143_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host143 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host143).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host143 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged143_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host143 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host143).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host143 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged143_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host143 = -3026653771233190738233600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host143).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host143 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged143_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host143 = 16417648325363451968851200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host143).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host143 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged143_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host143 = -1992729538525519433548800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host143).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host143 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged143_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host143 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host143).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host143 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged143_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host143 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host143).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host143 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged143_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host143 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host143).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host143 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged143_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host143 = -2410168664935601177656320 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host143).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host143 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged143_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host143 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host143).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host143 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged143_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host143 = 1266825595616603562470400 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host143).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host143 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged143_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host143 = -4888514880094455035443200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host143).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host143 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged143_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host143 = 2622185341603267961548800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host143).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host143 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged143_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host143 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host143).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host143 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged143_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host143 = -287627078903294242118400 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host143).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host143 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged143_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host143 = 101171438073329365622400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host143).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host143 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged143_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host143 = 2942588543013560208568320 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host143).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host143 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged143_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host143 = -58097149849047559939200 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host143).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked144 : score (matrix 8 0x8001b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host144 = matrix 8 0x8001b13 :=
    padded_eq 0x8001b13 Erdos23Certificate103R1H8Core.padding144 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host144 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags144_4, Erdos23Certificate103R1H8Core.tagsOK144_4, Erdos23Certificate103R1H8Core.tagLabelsOK144_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host144 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags144_5, Erdos23Certificate103R1H8Core.tagsOK144_5, Erdos23Certificate103R1H8Core.tagLabelsOK144_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host144 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags144_6, Erdos23Certificate103R1H8Core.tagsOK144_6, Erdos23Certificate103R1H8Core.tagLabelsOK144_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host144 = -10115497442073600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host144).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host144 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged144_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host144 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host144).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host144 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged144_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host144 = -1799659325568000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host144).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host144 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged144_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host144 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host144).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host144 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged144_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host144 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host144).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host144 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged144_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host144 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host144).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host144 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged144_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host144 = -42347065280952488105664000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host144).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host144 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged144_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host144 = -2087612895337370193945600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host144).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host144 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged144_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host144 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host144).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host144 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged144_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host144 = 12883798579922670233952000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host144).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host144 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged144_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host144 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host144).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host144 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged144_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host144 = -3732812132455601177656320 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host144).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host144 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged144_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host144 = 15847825087369385925350400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host144).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host144 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged144_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host144 = 17736356136032603562470400 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host144).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host144 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged144_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host144 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host144).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host144 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged144_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host144 = 13790139972011635179225600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host144).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host144 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged144_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host144 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host144).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host144 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged144_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host144 = -186414125334097657363200 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host144).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host144 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged144_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host144 = -5789379980855857900800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host144).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host144 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged144_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host144 = -41444642877389529912960 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host144).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host144 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged144_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host144 = -58175449243107621444480 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host144).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked145 : score (matrix 8 0x9b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host145 = matrix 8 0x9b13 :=
    padded_eq 0x9b13 Erdos23Certificate103R1H8Core.padding145 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host145 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags145_4, Erdos23Certificate103R1H8Core.tagsOK145_4, Erdos23Certificate103R1H8Core.tagLabelsOK145_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host145 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags145_5, Erdos23Certificate103R1H8Core.tagsOK145_5, Erdos23Certificate103R1H8Core.tagLabelsOK145_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host145 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags145_6, Erdos23Certificate103R1H8Core.tagsOK145_6, Erdos23Certificate103R1H8Core.tagLabelsOK145_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host145 = -4444158072268800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host145).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host145 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged145_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host145 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host145).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host145 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged145_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host145 = -19514169792000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host145).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host145 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged145_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host145 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host145).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host145 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged145_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host145 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host145).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host145 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged145_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host145 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host145).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host145 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged145_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host145 = 7773362107962883601932800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host145).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host145 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged145_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host145 = -2450920174850660928192000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host145).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host145 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged145_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host145 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host145).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host145 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged145_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host145 = -5821359406712255720851200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host145).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host145 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged145_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host145 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host145).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host145 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged145_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host145 = 2022852025581149680012800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host145).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host145 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged145_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host145 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host145).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host145 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged145_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host145 = -1985970222851201817523200 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host145).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host145 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged145_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host145 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host145).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host145 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged145_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host145 = 4885811916192207064224000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host145).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host145 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged145_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host145 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host145).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host145 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged145_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host145 = -637848189651859734598080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host145).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host145 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged145_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host145 = 255718635392552423469120 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host145).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host145 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged145_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host145 = 363851515573946650424640 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host145).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host145 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged145_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host145 = -58174035424038781101120 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host145).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked146 : score (matrix 8 0x209b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host146 = matrix 8 0x209b13 :=
    padded_eq 0x209b13 Erdos23Certificate103R1H8Core.padding146 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host146 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags146_4, Erdos23Certificate103R1H8Core.tagsOK146_4, Erdos23Certificate103R1H8Core.tagLabelsOK146_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host146 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags146_5, Erdos23Certificate103R1H8Core.tagsOK146_5, Erdos23Certificate103R1H8Core.tagLabelsOK146_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host146 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags146_6, Erdos23Certificate103R1H8Core.tagsOK146_6, Erdos23Certificate103R1H8Core.tagLabelsOK146_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host146 = -497256902784000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host146).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host146 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged146_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host146 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host146).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host146 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged146_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host146 = -424378835040000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host146).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host146 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged146_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host146 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host146).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host146 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged146_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host146 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host146).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host146 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged146_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host146 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host146).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host146 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged146_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host146 = -4589259116551557450912000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host146).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host146 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged146_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host146 = -562649399607212574624000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host146).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host146 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged146_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host146 = 14466728141614206190080000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host146).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host146 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged146_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host146 = 6118282099512179963020800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host146).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host146 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged146_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host146 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host146).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host146 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged146_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host146 = -14314803877103032651403520 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host146).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host146 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged146_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host146 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host146).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host146 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged146_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host146 = 1029396336526462481280000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host146).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host146 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged146_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host146 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host146).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host146 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged146_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host146 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host146).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host146 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged146_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host146 = 3563929464281947041638400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host146).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host146 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged146_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host146 = -2048150606107787948655360 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host146).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host146 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged146_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host146 = 491119687298837588785920 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host146).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host146 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged146_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host146 = -3291137563411326967848960 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host146).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host146 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged146_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host146 = -58180571371284328638720 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host146).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked147 : score (matrix 8 0x409b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host147 = matrix 8 0x409b13 :=
    padded_eq 0x409b13 Erdos23Certificate103R1H8Core.padding147 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host147 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags147_4, Erdos23Certificate103R1H8Core.tagsOK147_4, Erdos23Certificate103R1H8Core.tagLabelsOK147_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host147 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags147_5, Erdos23Certificate103R1H8Core.tagsOK147_5, Erdos23Certificate103R1H8Core.tagLabelsOK147_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host147 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags147_6, Erdos23Certificate103R1H8Core.tagsOK147_6, Erdos23Certificate103R1H8Core.tagLabelsOK147_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host147 = 537855117580800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host147).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host147 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged147_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host147 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host147).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host147 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged147_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host147 = 95924827584000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host147).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host147 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged147_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host147 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host147).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host147 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged147_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host147 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host147).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host147 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged147_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host147 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host147).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host147 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged147_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host147 = 3463735111273195969593600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host147).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host147 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged147_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host147 = 2691017309928013051104000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host147).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host147 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged147_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host147 = -201816453516213538152000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host147).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host147 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged147_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host147 = -7581941586048975867216000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host147).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host147 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged147_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host147 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host147).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host147 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged147_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host147 = 7995017353719579986476800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host147).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host147 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged147_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host147 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host147).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host147 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged147_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host147 = -2414313433297658818396800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host147).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host147 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged147_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host147 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host147).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host147 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged147_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host147 = -1348712507466852034723200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host147).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host147 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged147_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host147 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host147).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host147 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged147_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host147 = -1196863736375760264741120 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host147).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host147 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged147_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host147 = 190619733452413031661600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host147).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host147 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged147_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host147 = -2288755741869245211922560 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host147).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host147 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged147_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host147 = -58234005036703696315680 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host147).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked148 : score (matrix 8 0x1009b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host148 = matrix 8 0x1009b13 :=
    padded_eq 0x1009b13 Erdos23Certificate103R1H8Core.padding148 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host148 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags148_4, Erdos23Certificate103R1H8Core.tagsOK148_4, Erdos23Certificate103R1H8Core.tagLabelsOK148_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host148 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags148_5, Erdos23Certificate103R1H8Core.tagsOK148_5, Erdos23Certificate103R1H8Core.tagLabelsOK148_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host148 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags148_6, Erdos23Certificate103R1H8Core.tagsOK148_6, Erdos23Certificate103R1H8Core.tagLabelsOK148_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host148 = -2105210853043200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host148).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host148 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged148_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host148 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host148).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host148 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged148_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host148 = -63106600608000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host148).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host148 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged148_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host148 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host148).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host148 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged148_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host148 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host148).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host148 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged148_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host148 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host148).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host148 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged148_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host148 = 13102486469095245304896000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host148).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host148 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged148_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host148 = -2749012131269663283600000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host148).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host148 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged148_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host148 = -2389704552535051107230400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host148).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host148 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged148_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host148 = 388913280378648843211200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host148).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host148 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged148_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host148 = -1323612809503170898291200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host148).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host148 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged148_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host148 = 2607600867038772462984960 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host148).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host148 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged148_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host148 = -2275933607297759341756800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host148).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host148 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged148_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host148 = -2009525029763717978841600 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host148).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host148 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged148_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host148 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host148).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host148 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged148_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host148 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host148).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host148 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged148_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host148 = -2151318292454618393414400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host148).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host148 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged148_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host148 = 736997036753421786354240 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host148).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host148 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged148_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host148 = -454649495025566522132640 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host148).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host148 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged148_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host148 = -1372193953279775135081280 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host148).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host148 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged148_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host148 = -58269671514434262901920 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host148).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked149 : score (matrix 8 0x4009b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host149 = matrix 8 0x4009b13 :=
    padded_eq 0x4009b13 Erdos23Certificate103R1H8Core.padding149 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host149 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags149_4, Erdos23Certificate103R1H8Core.tagsOK149_4, Erdos23Certificate103R1H8Core.tagLabelsOK149_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host149 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags149_5, Erdos23Certificate103R1H8Core.tagsOK149_5, Erdos23Certificate103R1H8Core.tagLabelsOK149_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host149 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags149_6, Erdos23Certificate103R1H8Core.tagsOK149_6, Erdos23Certificate103R1H8Core.tagLabelsOK149_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host149 = -2748033019929600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host149).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host149 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged149_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host149 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host149).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host149 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged149_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host149 = 31522889664000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host149).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host149 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged149_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host149 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host149).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host149 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged149_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host149 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host149).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host149 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged149_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host149 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host149).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host149 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged149_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host149 = 4450198678620865386336000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host149).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host149 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged149_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host149 = 6083768611266452693395200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host149).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host149 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged149_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host149 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host149).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host149 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged149_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host149 = 6912955304204234693184000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host149).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host149 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged149_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host149 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host149).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host149 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged149_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host149 = -11752576808984147756183040 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host149).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host149 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged149_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host149 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host149).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host149 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged149_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host149 = -4890975702286913539200000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host149).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host149 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged149_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host149 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host149).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host149 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged149_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host149 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host149).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host149 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged149_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host149 = 4652900973543451137062400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host149).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host149 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged149_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host149 = -992742071801215903332480 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host149).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host149 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged149_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host149 = -141070407187375310751360 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host149).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host149 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged149_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host149 = -1664198867912213999301120 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host149).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host149 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged149_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host149 = -58250420802462598790400 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host149).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow135 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[135 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked135
  · exact checked136
  · exact checked137
  · exact checked138
  · exact checked139
  · exact checked140
  · exact checked141
  · exact checked142
  · exact checked143
  · exact checked144
  · exact checked145
  · exact checked146
  · exact checked147
  · exact checked148
  · exact checked149
end Erdos23Certificate103R1H8
