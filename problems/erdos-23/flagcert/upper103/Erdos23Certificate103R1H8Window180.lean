import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8CoreTaggedHost180
import Erdos23Certificate103R1H8CoreTaggedHost181
import Erdos23Certificate103R1H8CoreTaggedHost182
import Erdos23Certificate103R1H8CoreTaggedHost183
import Erdos23Certificate103R1H8CoreTaggedHost184
import Erdos23Certificate103R1H8CoreTaggedHost185
import Erdos23Certificate103R1H8CoreTaggedHost186
import Erdos23Certificate103R1H8CoreTaggedHost187
import Erdos23Certificate103R1H8CoreTaggedHost188
import Erdos23Certificate103R1H8CoreTaggedHost189
import Erdos23Certificate103R1H8CoreTaggedHost190
import Erdos23Certificate103R1H8CoreTaggedHost191
import Erdos23Certificate103R1H8CoreTaggedHost192
import Erdos23Certificate103R1H8CoreTaggedHost193
import Erdos23Certificate103R1H8CoreTaggedHost194

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked180 : score (matrix 8 0x6049b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host180 = matrix 8 0x6049b13 :=
    padded_eq 0x6049b13 Erdos23Certificate103R1H8Core.padding180 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host180 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags180_4, Erdos23Certificate103R1H8Core.tagsOK180_4, Erdos23Certificate103R1H8Core.tagLabelsOK180_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host180 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags180_5, Erdos23Certificate103R1H8Core.tagsOK180_5, Erdos23Certificate103R1H8Core.tagLabelsOK180_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host180 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags180_6, Erdos23Certificate103R1H8Core.tagsOK180_6, Erdos23Certificate103R1H8Core.tagLabelsOK180_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host180 = -2261159276544000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host180).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host180 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged180_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host180 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host180).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host180 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged180_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host180 = -194898412800000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host180).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host180 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged180_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host180 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host180).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host180 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged180_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host180 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host180).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host180 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged180_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host180 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host180).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host180 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged180_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host180 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host180).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host180 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged180_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host180 = -1486031662309948432646400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host180).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host180 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged180_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host180 = -1842291885111426519811200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host180).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host180 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged180_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host180 = -663120403513931315865600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host180).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host180 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged180_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host180 = 6526200318384824893728000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host180).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host180 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged180_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host180 = -9728518618396796766220800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host180).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host180 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged180_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host180 = 6664091741467076075500800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host180).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host180 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged180_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host180 = -8415030987282207086899200 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host180).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host180 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged180_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host180 = 8081611618772286717177600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host180).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host180 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged180_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host180 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host180).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host180 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged180_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host180 = 1092601572337049004691200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host180).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host180 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged180_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host180 = -566022083104322974613760 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host180).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host180 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged180_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host180 = -409902463413641703176640 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host180).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host180 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged180_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host180 = 3144204900150935428855680 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host180).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host180 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged180_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host180 = -58265641364102679280320 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host180).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked181 : score (matrix 8 0xc049b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host181 = matrix 8 0xc049b13 :=
    padded_eq 0xc049b13 Erdos23Certificate103R1H8Core.padding181 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host181 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags181_4, Erdos23Certificate103R1H8Core.tagsOK181_4, Erdos23Certificate103R1H8Core.tagLabelsOK181_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host181 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags181_5, Erdos23Certificate103R1H8Core.tagsOK181_5, Erdos23Certificate103R1H8Core.tagLabelsOK181_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host181 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags181_6, Erdos23Certificate103R1H8Core.tagsOK181_6, Erdos23Certificate103R1H8Core.tagLabelsOK181_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host181 = -2054628591206400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host181).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host181 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged181_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host181 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host181).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host181 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged181_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host181 = -184634068032000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host181).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host181 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged181_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host181 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host181).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host181 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged181_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host181 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host181).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host181 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged181_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host181 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host181).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host181 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged181_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host181 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host181).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host181 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged181_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host181 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host181).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host181 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged181_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host181 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host181).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host181 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged181_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host181 = 2530996855762865545843200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host181).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host181 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged181_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host181 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host181).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host181 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged181_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host181 = -15105815032596532581772800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host181).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host181 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged181_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host181 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host181).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host181 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged181_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host181 = 17041524221507600021587200 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host181).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host181 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged181_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host181 = -4924211908938066772704000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host181).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host181 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged181_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host181 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host181).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host181 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged181_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host181 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host181).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host181 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged181_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host181 = -1062345825281239076916480 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host181).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host181 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged181_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host181 = -89633239669289928303360 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host181).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host181 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged181_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host181 = 3790673720718354265276800 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host181).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host181 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged181_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host181 = -58073867734708526989440 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host181).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked182 : score (matrix 8 0x50a4873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host182 = matrix 8 0x50a4873 :=
    padded_eq 0x50a4873 Erdos23Certificate103R1H8Core.padding182 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host182 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags182_4, Erdos23Certificate103R1H8Core.tagsOK182_4, Erdos23Certificate103R1H8Core.tagLabelsOK182_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host182 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags182_5, Erdos23Certificate103R1H8Core.tagsOK182_5, Erdos23Certificate103R1H8Core.tagLabelsOK182_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host182 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags182_6, Erdos23Certificate103R1H8Core.tagsOK182_6, Erdos23Certificate103R1H8Core.tagLabelsOK182_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host182 = 768598328217600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host182).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host182 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged182_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host182 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host182).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host182 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged182_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host182 = -194898412800000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host182).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host182 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged182_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host182 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host182).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host182 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged182_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host182 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host182).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host182 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged182_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host182 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host182).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host182 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged182_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host182 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host182).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host182 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged182_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host182 = -8375863456213278004569600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host182).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host182 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged182_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host182 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host182).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host182 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged182_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host182 = -1405642834118378778681600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host182).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host182 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged182_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host182 = -7047369894255935792601600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host182).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host182 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged182_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host182 = -1383462174467031977318400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host182).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host182 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged182_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host182 = 7952878357636007496038400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host182).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host182 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged182_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host182 = -3713793560629546899417600 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host182).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host182 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged182_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host182 = 17160219402864425244806400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host182).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host182 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged182_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host182 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host182).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host182 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged182_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host182 = -5101086806610605836992000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host182).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host182 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged182_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host182 = -86135818189812603644160 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host182).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host182 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged182_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host182 = 1135539505152596129042880 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host182).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host182 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged182_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host182 = 232680429600820923557760 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host182).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host182 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged182_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host182 = -58336933813140099779520 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host182).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked183 : score (matrix 8 0xe049b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host183 = matrix 8 0xe049b13 :=
    padded_eq 0xe049b13 Erdos23Certificate103R1H8Core.padding183 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host183 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags183_4, Erdos23Certificate103R1H8Core.tagsOK183_4, Erdos23Certificate103R1H8Core.tagLabelsOK183_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host183 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags183_5, Erdos23Certificate103R1H8Core.tagsOK183_5, Erdos23Certificate103R1H8Core.tagLabelsOK183_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host183 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags183_6, Erdos23Certificate103R1H8Core.tagsOK183_6, Erdos23Certificate103R1H8Core.tagLabelsOK183_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host183 = -3130851430195200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host183).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host183 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged183_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host183 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host183).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host183 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged183_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host183 = 0 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host183).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host183 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged183_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host183 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host183).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host183 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged183_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host183 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host183).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host183 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged183_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host183 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host183).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host183 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged183_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host183 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host183).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host183 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged183_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host183 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host183).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host183 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged183_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host183 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host183).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host183 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged183_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host183 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host183).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host183 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged183_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host183 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host183).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host183 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged183_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host183 = 26452857230555239787212800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host183).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host183 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged183_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host183 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host183).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host183 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged183_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host183 = -38627176155144187703040000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host183).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host183 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged183_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host183 = 11392677620183732909184000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host183).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host183 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged183_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host183 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host183).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host183 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged183_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host183 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host183).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host183 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged183_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host183 = -3644675694289525524495360 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host183).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host183 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged183_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host183 = 226320023444553485521920 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host183).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host183 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged183_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host183 = 7272790891775467111342080 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host183).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host183 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged183_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host183 = -58057513669919934274560 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host183).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked184 : score (matrix 8 0xd0a4873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host184 = matrix 8 0xd0a4873 :=
    padded_eq 0xd0a4873 Erdos23Certificate103R1H8Core.padding184 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host184 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags184_4, Erdos23Certificate103R1H8Core.tagsOK184_4, Erdos23Certificate103R1H8Core.tagLabelsOK184_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host184 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags184_5, Erdos23Certificate103R1H8Core.tagsOK184_5, Erdos23Certificate103R1H8Core.tagLabelsOK184_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host184 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags184_6, Erdos23Certificate103R1H8Core.tagsOK184_6, Erdos23Certificate103R1H8Core.tagLabelsOK184_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host184 = -878734209024000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host184).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host184 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged184_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host184 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host184).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host184 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged184_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host184 = 0 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host184).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host184 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged184_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host184 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host184).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host184 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged184_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host184 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host184).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host184 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged184_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host184 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host184).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host184 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged184_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host184 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host184).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host184 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged184_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host184 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host184).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host184 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged184_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host184 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host184).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host184 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged184_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host184 = -7212144797443982377958400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host184).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host184 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged184_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host184 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host184).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host184 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged184_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host184 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host184).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host184 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged184_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host184 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host184).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host184 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged184_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host184 = -70220449799305501109299200 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host184).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host184 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged184_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host184 = 78531942635072492623488000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host184).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host184 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged184_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host184 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host184).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host184 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged184_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host184 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host184).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host184 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged184_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host184 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host184).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host184 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged184_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host184 = -552208222300938459713280 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host184).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host184 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged184_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host184 = 273244433301069570662400 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host184).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host184 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged184_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host184 = -58349959700859752820480 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host184).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked185 : score (matrix 8 0x61b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host185 = matrix 8 0x61b13 :=
    padded_eq 0x61b13 Erdos23Certificate103R1H8Core.padding185 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host185 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags185_4, Erdos23Certificate103R1H8Core.tagsOK185_4, Erdos23Certificate103R1H8Core.tagLabelsOK185_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host185 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags185_5, Erdos23Certificate103R1H8Core.tagsOK185_5, Erdos23Certificate103R1H8Core.tagLabelsOK185_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host185 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags185_6, Erdos23Certificate103R1H8Core.tagsOK185_6, Erdos23Certificate103R1H8Core.tagLabelsOK185_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host185 = -187200954777600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host185).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host185 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged185_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host185 = -90209845248000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host185).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host185 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged185_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host185 = 80163382752000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host185).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host185 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged185_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host185 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host185).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host185 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged185_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host185 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host185).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host185 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged185_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host185 = -17699889656161883750400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host185).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host185 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged185_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host185 = -16988541319131557451379200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host185).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host185 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged185_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host185 = 27279380801335095514713600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host185).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host185 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged185_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host185 = -667875831164710296451200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host185).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host185 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged185_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host185 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host185).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host185 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged185_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host185 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host185).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host185 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged185_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host185 = -10735874816375323108270080 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host185).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host185 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged185_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host185 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host185).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host185 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged185_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host185 = 1702624627446850437004800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host185).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host185 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged185_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host185 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host185).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host185 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged185_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host185 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host185).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host185 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged185_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host185 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host185).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host185 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged185_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host185 = -385177429098125683296000 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host185).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host185 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged185_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host185 = -941366393370243744681600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host185).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host185 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged185_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host185 = 893508800065048440629760 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host185).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host185 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged185_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host185 = -58268867222727775480320 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host185).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked186 : score (matrix 8 0x261b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host186 = matrix 8 0x261b13 :=
    padded_eq 0x261b13 Erdos23Certificate103R1H8Core.padding186 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host186 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags186_4, Erdos23Certificate103R1H8Core.tagsOK186_4, Erdos23Certificate103R1H8Core.tagLabelsOK186_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host186 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags186_5, Erdos23Certificate103R1H8Core.tagsOK186_5, Erdos23Certificate103R1H8Core.tagLabelsOK186_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host186 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags186_6, Erdos23Certificate103R1H8Core.tagsOK186_6, Erdos23Certificate103R1H8Core.tagLabelsOK186_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host186 = 1302632330688000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host186).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host186 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged186_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host186 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host186).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host186 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged186_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host186 = -231035090400000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host186).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host186 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged186_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host186 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host186).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host186 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged186_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host186 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host186).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host186 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged186_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host186 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host186).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host186 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged186_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host186 = -6487362408371281696252800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host186).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host186 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged186_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host186 = 6668714453349729794428800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host186).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host186 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged186_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host186 = -2176298125610246265844800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host186).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host186 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged186_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host186 = -9038469034015023620505600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host186).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host186 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged186_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host186 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host186).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host186 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged186_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host186 = 5669265171849802226968320 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host186).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host186 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged186_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host186 = 1232746548112695188390400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host186).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host186 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged186_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host186 = 4525448204055448986624000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host186).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host186 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged186_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host186 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host186).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host186 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged186_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host186 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host186).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host186 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged186_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host186 = 222723773069574854764800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host186).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host186 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged186_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host186 = -1019460539827371027673920 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host186).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host186 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged186_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host186 = 13147659295632383921280 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host186).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host186 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged186_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host186 = -740307676494071391153600 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host186).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host186 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged186_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host186 = -58254734297110566333120 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host186).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked187 : score (matrix 8 0x461b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host187 = matrix 8 0x461b13 :=
    padded_eq 0x461b13 Erdos23Certificate103R1H8Core.padding187 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host187 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags187_4, Erdos23Certificate103R1H8Core.tagsOK187_4, Erdos23Certificate103R1H8Core.tagLabelsOK187_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host187 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags187_5, Erdos23Certificate103R1H8Core.tagsOK187_5, Erdos23Certificate103R1H8Core.tagLabelsOK187_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host187 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags187_6, Erdos23Certificate103R1H8Core.tagsOK187_6, Erdos23Certificate103R1H8Core.tagLabelsOK187_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host187 = 576548763379200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host187).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host187 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged187_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host187 = -134214647808000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host187).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host187 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged187_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host187 = -708034070976000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host187).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host187 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged187_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host187 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host187).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host187 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged187_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host187 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host187).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host187 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged187_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host187 = 1736840253797453761680000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host187).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host187 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged187_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host187 = -10391456527200588175200000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host187).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host187 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged187_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host187 = -1023125198104303020000000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host187).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host187 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged187_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host187 = 14869446445585674832953600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host187).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host187 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged187_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host187 = -1955286956040418349683200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host187).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host187 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged187_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host187 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host187).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host187 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged187_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host187 = -45763266557424586982400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host187).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host187 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged187_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host187 = 375428782346554916294400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host187).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host187 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged187_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host187 = -1502017691815378757318400 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host187).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host187 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged187_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host187 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host187).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host187 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged187_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host187 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host187).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host187 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged187_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host187 = 459269443611721067558400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host187).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host187 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged187_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host187 = 88181285918953028856000 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host187).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host187 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged187_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host187 = -690011044139881308818880 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host187).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host187 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged187_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host187 = -1714014903968828981377920 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host187).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host187 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged187_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host187 = -58209331971265572038400 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host187).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked188 : score (matrix 8 0x861b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host188 = matrix 8 0x861b13 :=
    padded_eq 0x861b13 Erdos23Certificate103R1H8Core.padding188 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host188 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags188_4, Erdos23Certificate103R1H8Core.tagsOK188_4, Erdos23Certificate103R1H8Core.tagLabelsOK188_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host188 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags188_5, Erdos23Certificate103R1H8Core.tagsOK188_5, Erdos23Certificate103R1H8Core.tagLabelsOK188_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host188 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags188_6, Erdos23Certificate103R1H8Core.tagsOK188_6, Erdos23Certificate103R1H8Core.tagLabelsOK188_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host188 = 4249231879219200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host188).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host188 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged188_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host188 = -134214647808000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host188).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host188 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged188_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host188 = -1915014143520000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host188).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host188 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged188_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host188 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host188).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host188 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged188_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host188 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host188).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host188 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged188_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host188 = -844037890088999093452800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host188).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host188 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged188_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host188 = 6637171879624533048345600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host188).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host188 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged188_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host188 = -4875331648233551992704000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host188).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host188 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged188_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host188 = -7345014176621562232924800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host188).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host188 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged188_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host188 = 2216330145948818698560000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host188).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host188 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged188_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host188 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host188).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host188 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged188_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host188 = 2260528551462786369177600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host188).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host188 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged188_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host188 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host188).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host188 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged188_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host188 = -216520017064071801984000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host188).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host188 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged188_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host188 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host188).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host188 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged188_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host188 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host188).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host188 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged188_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host188 = 3838290540825600000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host188).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host188 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged188_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host188 = -1708914000283404875854080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host188).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host188 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged188_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host188 = -1678780576489779375068160 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host188).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host188 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged188_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host188 = -541977633122338523556480 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host188).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host188 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged188_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host188 = -58251736150769779461120 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host188).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked189 : score (matrix 8 0x4261b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host189 = matrix 8 0x4261b13 :=
    padded_eq 0x4261b13 Erdos23Certificate103R1H8Core.padding189 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host189 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags189_4, Erdos23Certificate103R1H8Core.tagsOK189_4, Erdos23Certificate103R1H8Core.tagLabelsOK189_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host189 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags189_5, Erdos23Certificate103R1H8Core.tagsOK189_5, Erdos23Certificate103R1H8Core.tagLabelsOK189_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host189 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags189_6, Erdos23Certificate103R1H8Core.tagsOK189_6, Erdos23Certificate103R1H8Core.tagLabelsOK189_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host189 = 8790369638400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host189).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host189 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged189_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host189 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host189).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host189 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged189_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host189 = -785707766688000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host189).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host189 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged189_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host189 = -903124124900025838627200 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host189).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host189 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged189_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host189 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host189).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host189 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged189_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host189 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host189).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host189 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged189_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host189 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host189).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host189 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged189_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host189 = 2806719303974729292979200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host189).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host189 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged189_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host189 = -3661387073847931103942400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host189).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host189 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged189_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host189 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host189).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host189 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged189_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host189 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host189).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host189 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged189_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host189 = 5957426513991688617024000 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host189).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host189 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged189_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host189 = 3699779067167431079577600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host189).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host189 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged189_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host189 = -9579536746283435722732800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host189).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host189 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged189_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host189 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host189).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host189 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged189_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host189 = -2734539594986151722649600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host189).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host189 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged189_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host189 = 898109855679034925913600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host189).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host189 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged189_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host189 = 4557049523856876307958400 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host189).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host189 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged189_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host189 = -1645361420959122394962240 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host189).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host189 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged189_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host189 = 1323543816701292495229440 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host189).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host189 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged189_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host189 = -58238276655214064232000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host189).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked190 : score (matrix 8 0x109b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host190 = matrix 8 0x109b13 :=
    padded_eq 0x109b13 Erdos23Certificate103R1H8Core.padding190 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host190 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags190_4, Erdos23Certificate103R1H8Core.tagsOK190_4, Erdos23Certificate103R1H8Core.tagLabelsOK190_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host190 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags190_5, Erdos23Certificate103R1H8Core.tagsOK190_5, Erdos23Certificate103R1H8Core.tagLabelsOK190_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host190 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags190_6, Erdos23Certificate103R1H8Core.tagsOK190_6, Erdos23Certificate103R1H8Core.tagLabelsOK190_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host190 = 2692011318681600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host190).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host190 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged190_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host190 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host190).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host190 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged190_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host190 = 558040546368000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host190).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host190 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged190_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host190 = 547935072883614532462080 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host190).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host190 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged190_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host190 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host190).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host190 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged190_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host190 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host190).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host190 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged190_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host190 = 9737533515867689032416000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host190).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host190 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged190_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host190 = -1959137827331271394809600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host190).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host190 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged190_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host190 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host190).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host190 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged190_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host190 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host190).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host190 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged190_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host190 = 13747413800102524332652800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host190).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host190 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged190_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host190 = -15638864506148158327710720 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host190).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host190 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged190_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host190 = -1386526131627683297241600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host190).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host190 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged190_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host190 = -5310279170455328629718400 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host190).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host190 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged190_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host190 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host190).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host190 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged190_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host190 = -4711804925411065598035200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host190).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host190 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged190_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host190 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host190).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host190 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged190_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host190 = 2243892342939721954921920 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host190).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host190 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged190_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host190 = -1248611517368680322732160 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host190).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host190 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged190_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host190 = 670307001031000770202560 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host190).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host190 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged190_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host190 = -58090480468036947592320 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host190).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked191 : score (matrix 8 0x309b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host191 = matrix 8 0x309b13 :=
    padded_eq 0x309b13 Erdos23Certificate103R1H8Core.padding191 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host191 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags191_4, Erdos23Certificate103R1H8Core.tagsOK191_4, Erdos23Certificate103R1H8Core.tagLabelsOK191_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host191 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags191_5, Erdos23Certificate103R1H8Core.tagsOK191_5, Erdos23Certificate103R1H8Core.tagLabelsOK191_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host191 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags191_6, Erdos23Certificate103R1H8Core.tagsOK191_6, Erdos23Certificate103R1H8Core.tagLabelsOK191_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host191 = 2471795616614400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host191).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host191 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged191_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host191 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host191).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host191 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged191_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host191 = 28829460000000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host191).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host191 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged191_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host191 = 323317249363460019590880 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host191).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host191 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged191_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host191 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host191).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host191 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged191_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host191 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host191).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host191 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged191_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host191 = -654925718534752769817600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host191).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host191 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged191_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host191 = -14542817682850602349075200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host191).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host191 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged191_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host191 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host191).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host191 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged191_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host191 = -1569292793850129042441600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host191).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host191 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged191_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host191 = -1241524722816000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host191).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host191 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged191_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host191 = 17301043483236523154407680 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host191).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host191 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged191_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host191 = -2766819299377142349331200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host191).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host191 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged191_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host191 = -1865438508161254535740800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host191).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host191 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged191_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host191 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host191).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host191 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged191_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host191 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host191).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host191 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged191_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host191 = 3952592274237447573964800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host191).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host191 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged191_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host191 = 658241835079115806224000 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host191).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host191 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged191_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host191 = -321591054525156201267840 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host191).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host191 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged191_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host191 = -1831638703413025720601280 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host191).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host191 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged191_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host191 = -58228564997116414088160 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host191).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked192 : score (matrix 8 0x509b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host192 = matrix 8 0x509b13 :=
    padded_eq 0x509b13 Erdos23Certificate103R1H8Core.padding192 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host192 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags192_4, Erdos23Certificate103R1H8Core.tagsOK192_4, Erdos23Certificate103R1H8Core.tagLabelsOK192_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host192 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags192_5, Erdos23Certificate103R1H8Core.tagsOK192_5, Erdos23Certificate103R1H8Core.tagLabelsOK192_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host192 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags192_6, Erdos23Certificate103R1H8Core.tagsOK192_6, Erdos23Certificate103R1H8Core.tagLabelsOK192_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host192 = 3477674621721600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host192).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host192 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged192_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host192 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host192).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host192 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged192_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host192 = 192928357824000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host192).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host192 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged192_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host192 = 397467383259974161372800 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host192).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host192 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged192_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host192 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host192).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host192 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged192_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host192 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host192).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host192 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged192_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host192 = 2975030945856633434860800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host192).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host192 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged192_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host192 = -2246083674508467142444800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host192).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host192 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged192_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host192 = -3869949564945622305820800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host192).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host192 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged192_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host192 = -7485916746965111487043200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host192).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host192 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged192_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host192 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host192).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host192 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged192_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host192 = -1128306746525684102956800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host192).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host192 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged192_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host192 = 12535421680853679963369600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host192).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host192 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged192_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host192 = -3577373910213600720960000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host192).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host192 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged192_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host192 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host192).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host192 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged192_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host192 = -2635313874877474052889600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host192).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host192 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged192_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host192 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host192).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host192 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged192_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host192 = 3013415522535246280449600 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host192).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host192 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged192_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host192 = -1564449564036682348426080 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host192).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host192 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged192_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host192 = -142787881869159530771520 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host192).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host192 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged192_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host192 = -58243451890667851260000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host192).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked193 : score (matrix 8 0x1109b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host193 = matrix 8 0x1109b13 :=
    padded_eq 0x1109b13 Erdos23Certificate103R1H8Core.padding193 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host193 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags193_4, Erdos23Certificate103R1H8Core.tagsOK193_4, Erdos23Certificate103R1H8Core.tagLabelsOK193_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host193 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags193_5, Erdos23Certificate103R1H8Core.tagsOK193_5, Erdos23Certificate103R1H8Core.tagLabelsOK193_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host193 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags193_6, Erdos23Certificate103R1H8Core.tagsOK193_6, Erdos23Certificate103R1H8Core.tagLabelsOK193_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host193 = -58082513356800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host193).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host193 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged193_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host193 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host193).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host193 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged193_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host193 = -113690740800000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host193).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host193 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged193_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host193 = -752656435276385467537920 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host193).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host193 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged193_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host193 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host193).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host193 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged193_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host193 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host193).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host193 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged193_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host193 = 5853202859007012519187200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host193).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host193 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged193_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host193 = 186503342236064886384000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host193).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host193 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged193_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host193 = -5669112416828794531948800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host193).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host193 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged193_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host193 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host193).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host193 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged193_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host193 = -3561817281074477823456000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host193).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host193 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged193_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host193 = -3516550352639545355539200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host193).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host193 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged193_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host193 = 13656027424722902379100800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host193).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host193 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged193_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host193 = -5252259720529583061552000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host193).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host193 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged193_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host193 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host193).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host193 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged193_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host193 = -2951424436218526280361600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host193).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host193 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged193_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host193 = -786133869610655098195200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host193).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host193 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged193_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host193 = 3217587245551270421436480 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host193).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host193 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged193_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host193 = -564595713101942437010880 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host193).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host193 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged193_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host193 = 254791074924701702261760 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host193).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host193 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged193_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host193 = -58211532994758147231360 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host193).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked194 : score (matrix 8 0x4309b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host194 = matrix 8 0x4309b13 :=
    padded_eq 0x4309b13 Erdos23Certificate103R1H8Core.padding194 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host194 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags194_4, Erdos23Certificate103R1H8Core.tagsOK194_4, Erdos23Certificate103R1H8Core.tagLabelsOK194_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host194 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags194_5, Erdos23Certificate103R1H8Core.tagsOK194_5, Erdos23Certificate103R1H8Core.tagLabelsOK194_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host194 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags194_6, Erdos23Certificate103R1H8Core.tagsOK194_6, Erdos23Certificate103R1H8Core.tagLabelsOK194_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host194 = 2723366487168000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host194).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host194 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged194_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host194 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host194).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host194 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged194_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host194 = -272092781376000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host194).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host194 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged194_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host194 = -1796003824896977752189440 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host194).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host194 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged194_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host194 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host194).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host194 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged194_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host194 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host194).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host194 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged194_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host194 = 13433576099261998790304000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host194).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host194 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged194_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host194 = -4403140715386398397248000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host194).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host194 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged194_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host194 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host194).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host194 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged194_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host194 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host194).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host194 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged194_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host194 = -3230677147793324273625600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host194).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host194 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged194_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host194 = 3007206044780387366361600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host194).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host194 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged194_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host194 = -6652777113194477526086400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host194).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host194 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged194_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host194 = 1542608113410855268473600 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host194).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host194 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged194_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host194 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host194).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host194 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged194_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host194 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host194).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host194 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged194_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host194 = -2743461142101707354726400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host194).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host194 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged194_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host194 = 345822810311780650533120 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host194).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host194 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged194_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host194 = -212333545972739517550080 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host194).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host194 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged194_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host194 = -1800255389311739435118720 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host194).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host194 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged194_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host194 = -58162105100342180872320 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host194).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow180 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[180 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked180
  · exact checked181
  · exact checked182
  · exact checked183
  · exact checked184
  · exact checked185
  · exact checked186
  · exact checked187
  · exact checked188
  · exact checked189
  · exact checked190
  · exact checked191
  · exact checked192
  · exact checked193
  · exact checked194
end Erdos23Certificate103R1H8
