import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8CoreTaggedHost285
import Erdos23Certificate103R1H8CoreTaggedHost286
import Erdos23Certificate103R1H8CoreTaggedHost287
import Erdos23Certificate103R1H8CoreTaggedHost288
import Erdos23Certificate103R1H8CoreTaggedHost289
import Erdos23Certificate103R1H8CoreTaggedHost290
import Erdos23Certificate103R1H8CoreTaggedHost291
import Erdos23Certificate103R1H8CoreHost292
import Erdos23Certificate103R1H8CoreTaggedHost293
import Erdos23Certificate103R1H8CoreTaggedHost294
import Erdos23Certificate103R1H8CoreTaggedHost295
import Erdos23Certificate103R1H8CoreTaggedHost296
import Erdos23Certificate103R1H8CoreTaggedHost297
import Erdos23Certificate103R1H8CoreTaggedHost298
import Erdos23Certificate103R1H8CoreTaggedHost299

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked285 : score (matrix 8 0x4234873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host285 = matrix 8 0x4234873 :=
    padded_eq 0x4234873 Erdos23Certificate103R1H8Core.padding285 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host285 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags285_4, Erdos23Certificate103R1H8Core.tagsOK285_4, Erdos23Certificate103R1H8Core.tagLabelsOK285_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host285 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags285_5, Erdos23Certificate103R1H8Core.tagsOK285_5, Erdos23Certificate103R1H8Core.tagLabelsOK285_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host285 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags285_6, Erdos23Certificate103R1H8Core.tagsOK285_6, Erdos23Certificate103R1H8Core.tagLabelsOK285_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host285 = 4676658466867200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host285).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host285 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged285_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host285 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host285).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host285 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged285_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host285 = -367052300736000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host285).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host285 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged285_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host285 = -1954548517593079960818240 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host285).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host285 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged285_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host285 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host285).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host285 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged285_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host285 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host285).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host285 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged285_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host285 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host285).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host285 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged285_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host285 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host285).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host285 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged285_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host285 = 15774964671490274583878400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host285).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host285 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged285_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host285 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host285).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host285 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged285_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host285 = 2225905807104000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host285).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host285 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged285_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host285 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host285).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host285 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged285_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host285 = -12135044088750806729740800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host285).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host285 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged285_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host285 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host285).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host285 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged285_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host285 = -3860008196904537961881600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host285).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host285 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged285_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host285 = 2946734328588131929190400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host285).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host285 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged285_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host285 = -4270605342486853004006400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host285).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host285 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged285_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host285 = 323297316803818489386240 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host285).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host285 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged285_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host285 = -2400889119288719031934080 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host285).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host285 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged285_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host285 = -1017697529204075138674560 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host285).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host285 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged285_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host285 = -58284504110646824600640 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host285).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked286 : score (matrix 8 0x5034873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host286 = matrix 8 0x5034873 :=
    padded_eq 0x5034873 Erdos23Certificate103R1H8Core.padding286 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host286 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags286_4, Erdos23Certificate103R1H8Core.tagsOK286_4, Erdos23Certificate103R1H8Core.tagLabelsOK286_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host286 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags286_5, Erdos23Certificate103R1H8Core.tagsOK286_5, Erdos23Certificate103R1H8Core.tagLabelsOK286_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host286 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags286_6, Erdos23Certificate103R1H8Core.tagsOK286_6, Erdos23Certificate103R1H8Core.tagLabelsOK286_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host286 = 3441820841049600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host286).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host286 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged286_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host286 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host286).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host286 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged286_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host286 = 79130945856000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host286).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host286 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged286_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host286 = -977274258796539980409120 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host286).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host286 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged286_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host286 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host286).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host286 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged286_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host286 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host286).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host286 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged286_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host286 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host286).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host286 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged286_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host286 = 1064055302553429050371200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host286).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host286 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged286_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host286 = 284942325757114301068800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host286).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host286 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged286_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host286 = 5345211437347955191113600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host286).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host286 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged286_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host286 = 9370715907151687695264000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host286).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host286 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged286_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host286 = -1802778115086036100857600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host286).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host286 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged286_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host286 = -9539761047284339327520000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host286).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host286 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged286_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host286 = -6709208330699189755632000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host286).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host286 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged286_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host286 = 1086656708110197173328000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host286).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host286 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged286_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host286 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host286).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host286 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged286_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host286 = -1104791575341272934873600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host286).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host286 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged286_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host286 = 565260752473850728219200 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host286).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host286 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged286_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host286 = -937475915573776894703040 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host286).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host286 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged286_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host286 = -224734737614268094062720 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host286).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host286 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged286_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host286 = -58229760095588948693280 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host286).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked287 : score (matrix 8 0x9034873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host287 = matrix 8 0x9034873 :=
    padded_eq 0x9034873 Erdos23Certificate103R1H8Core.padding287 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host287 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags287_4, Erdos23Certificate103R1H8Core.tagsOK287_4, Erdos23Certificate103R1H8Core.tagLabelsOK287_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host287 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags287_5, Erdos23Certificate103R1H8Core.tagsOK287_5, Erdos23Certificate103R1H8Core.tagLabelsOK287_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host287 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags287_6, Erdos23Certificate103R1H8Core.tagsOK287_6, Erdos23Certificate103R1H8Core.tagLabelsOK287_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host287 = 2049651892569600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host287).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host287 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged287_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host287 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host287).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host287 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged287_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host287 = -1255467420768000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host287).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host287 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged287_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host287 = -917314394644463303873280 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host287).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host287 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged287_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host287 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host287).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host287 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged287_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host287 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host287).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host287 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged287_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host287 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host287).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host287 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged287_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host287 = 3877351908218745556665600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host287).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host287 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged287_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host287 = -574469540160359303448000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host287).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host287 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged287_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host287 = 1366924318013927549318400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host287).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host287 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged287_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host287 = 1343696209893117083952000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host287).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host287 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged287_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host287 = -6915675373087053603225600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host287).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host287 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged287_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host287 = -2124220541003787663187200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host287).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host287 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged287_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host287 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host287).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host287 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged287_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host287 = 2809285577137123909833600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host287).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host287 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged287_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host287 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host287).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host287 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged287_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host287 = -102352307813128373068800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host287).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host287 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged287_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host287 = -38101744698839800708800 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host287).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host287 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged287_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host287 = -88164825004023758023680 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host287).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host287 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged287_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host287 = 510534656637577971350400 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host287).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host287 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged287_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host287 = -58321584709563734415360 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host287).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked288 : score (matrix 8 0xa4873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host288 = matrix 8 0xa4873 :=
    padded_eq 0xa4873 Erdos23Certificate103R1H8Core.padding288 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host288 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags288_4, Erdos23Certificate103R1H8Core.tagsOK288_4, Erdos23Certificate103R1H8Core.tagLabelsOK288_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host288 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags288_5, Erdos23Certificate103R1H8Core.tagsOK288_5, Erdos23Certificate103R1H8Core.tagLabelsOK288_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host288 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags288_6, Erdos23Certificate103R1H8Core.tagsOK288_6, Erdos23Certificate103R1H8Core.tagLabelsOK288_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host288 = 3334833485568000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host288).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host288 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged288_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host288 = 283830976512000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host288).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host288 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged288_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host288 = 15761444832000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host288).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host288 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged288_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host288 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host288).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host288 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged288_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host288 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host288).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host288 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged288_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host288 = 236473337408198261875200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host288).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host288 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged288_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host288 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host288).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host288 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged288_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host288 = 1394000441804817782265600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host288).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host288 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged288_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host288 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host288).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host288 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged288_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host288 = 315731363589676341014400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host288).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host288 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged288_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host288 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host288).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host288 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged288_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host288 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host288).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host288 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged288_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host288 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host288).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host288 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged288_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host288 = 105721259553181210348800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host288).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host288 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged288_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host288 = -5911026889890056207040000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host288).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host288 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged288_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host288 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host288).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host288 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged288_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host288 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host288).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host288 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged288_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host288 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host288).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host288 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged288_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host288 = 294618632039061769929600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host288).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host288 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged288_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host288 = -128304299962480600653120 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host288).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host288 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged288_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host288 = -58360248545601442259520 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host288).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked289 : score (matrix 8 0x2a4873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host289 = matrix 8 0x2a4873 :=
    padded_eq 0x2a4873 Erdos23Certificate103R1H8Core.padding289 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host289 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags289_4, Erdos23Certificate103R1H8Core.tagsOK289_4, Erdos23Certificate103R1H8Core.tagLabelsOK289_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host289 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags289_5, Erdos23Certificate103R1H8Core.tagsOK289_5, Erdos23Certificate103R1H8Core.tagLabelsOK289_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host289 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags289_6, Erdos23Certificate103R1H8Core.tagsOK289_6, Erdos23Certificate103R1H8Core.tagLabelsOK289_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host289 = 5066585751513600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host289).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host289 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged289_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host289 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host289).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host289 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged289_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host289 = 586309653504000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host289).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host289 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged289_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host289 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host289).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host289 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged289_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host289 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host289).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host289 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged289_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host289 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host289).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host289 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged289_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host289 = -11032292696769834404256000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host289).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host289 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged289_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host289 = 10530287250750722646028800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host289).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host289 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged289_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host289 = -2357684169701047004563200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host289).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host289 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged289_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host289 = -656104850089251050332800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host289).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host289 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged289_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host289 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host289).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host289 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged289_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host289 = -8602064947308680920051200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host289).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host289 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged289_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host289 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host289).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host289 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged289_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host289 = 1105870130721181210348800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host289).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host289 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged289_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host289 = -10820149102394955187056000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host289).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host289 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged289_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host289 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host289).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host289 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged289_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host289 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host289).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host289 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged289_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host289 = -112450029922486741763520 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host289).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host289 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged289_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host289 = -316142982617578898803200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host289).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host289 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged289_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host289 = -1567019953108377213940800 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host289).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host289 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged289_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host289 = -18174855945422707564389120 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host289).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked290 : score (matrix 8 0x4a4873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host290 = matrix 8 0x4a4873 :=
    padded_eq 0x4a4873 Erdos23Certificate103R1H8Core.padding290 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host290 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags290_4, Erdos23Certificate103R1H8Core.tagsOK290_4, Erdos23Certificate103R1H8Core.tagLabelsOK290_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host290 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags290_5, Erdos23Certificate103R1H8Core.tagsOK290_5, Erdos23Certificate103R1H8Core.tagLabelsOK290_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host290 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags290_6, Erdos23Certificate103R1H8Core.tagsOK290_6, Erdos23Certificate103R1H8Core.tagLabelsOK290_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host290 = 1705465911744000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host290).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host290 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged290_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host290 = 239826173952000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host290).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host290 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged290_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host290 = -236303114304000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host290).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host290 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged290_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host290 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host290).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host290 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged290_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host290 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host290).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host290 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged290_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host290 = -1839579900788656274438400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host290).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host290 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged290_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host290 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host290).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host290 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged290_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host290 = -493105505416247021616000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host290).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host290 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged290_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host290 = -1328202818700668722771200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host290).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host290 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged290_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host290 = 769916216185364199600000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host290).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host290 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged290_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host290 = -5016013459250634119520000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host290).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host290 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged290_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host290 = -2577758566673356082323200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host290).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host290 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged290_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host290 = -1540685916241467216998400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host290).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host290 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged290_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host290 = 10463494352366258541532800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host290).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host290 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged290_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host290 = -4780229045169360227990400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host290).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host290 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged290_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host290 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host290).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host290 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged290_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host290 = 5179170779900124839078400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host290).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host290 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged290_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host290 = 76718439210830501418240 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host290).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host290 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged290_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host290 = -888129723578830461794880 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host290).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host290 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged290_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host290 = 207199861014677271432000 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host290).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host290 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged290_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host290 = -58216315749964774391040 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host290).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked291 : score (matrix 8 0x10a4873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host291 = matrix 8 0x10a4873 :=
    padded_eq 0x10a4873 Erdos23Certificate103R1H8Core.padding291 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host291 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags291_4, Erdos23Certificate103R1H8Core.tagsOK291_4, Erdos23Certificate103R1H8Core.tagLabelsOK291_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host291 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags291_5, Erdos23Certificate103R1H8Core.tagsOK291_5, Erdos23Certificate103R1H8Core.tagLabelsOK291_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host291 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags291_6, Erdos23Certificate103R1H8Core.tagsOK291_6, Erdos23Certificate103R1H8Core.tagLabelsOK291_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host291 = 2565940636800000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host291).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host291 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged291_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host291 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host291).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host291 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged291_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host291 = -337049042016000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host291).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host291 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged291_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host291 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host291).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host291 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged291_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host291 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host291).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host291 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged291_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host291 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host291).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host291 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged291_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host291 = -1719437896005909366297600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host291).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host291 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged291_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host291 = -7414499035641610597910400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host291).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host291 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged291_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host291 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host291).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host291 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged291_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host291 = 2908427836381434192700800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host291).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host291 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged291_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host291 = 21235047869855666174572800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host291).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host291 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged291_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host291 = -2578623053598297480441600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host291).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host291 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged291_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host291 = 4471985875601964500697600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host291).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host291 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged291_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host291 = -10196549564363189755632000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host291).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host291 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged291_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host291 = -4952648927755159972588800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host291).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host291 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged291_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host291 = -478614193369981121145600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host291).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host291 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged291_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host291 = -2439554623949294286451200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host291).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host291 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged291_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host291 = -253466486649615341956800 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host291).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host291 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged291_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host291 = -284854004795288564294400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host291).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host291 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged291_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host291 = -584435811129505011856320 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host291).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host291 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged291_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host291 = -58330420634786630603520 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host291).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked292 : score (matrix 8 0x1b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host292 = matrix 8 0x1b3 :=
    padded_eq 0x1b3 Erdos23Certificate103R1H8Core.padding292 (by decide +kernel)
  have h0 : block0 Erdos23Certificate103R1H8Core.host292 = -9307214944128000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host292).trans Erdos23Certificate103R1H8Core.value292_0
  have h1 : block1 Erdos23Certificate103R1H8Core.host292 = 666672758784000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host292).trans Erdos23Certificate103R1H8Core.value292_1
  have h2 : block2 Erdos23Certificate103R1H8Core.host292 = 0 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host292).trans Erdos23Certificate103R1H8Core.value292_2
  have h3 : block3 Erdos23Certificate103R1H8Core.host292 = 2152799203727660680080000 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host292).trans Erdos23Certificate103R1H8Core.value292_3
  have h4 : block4 Erdos23Certificate103R1H8Core.host292 = -1408598387712000000000000 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host292).trans Erdos23Certificate103R1H8Core.value292_4
  have h5 : block5 Erdos23Certificate103R1H8Core.host292 = -4621666465700435176416000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host292).trans Erdos23Certificate103R1H8Core.value292_5
  have h6 : block6 Erdos23Certificate103R1H8Core.host292 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host292).trans Erdos23Certificate103R1H8Core.value292_6
  have h7 : block7 Erdos23Certificate103R1H8Core.host292 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host292).trans Erdos23Certificate103R1H8Core.value292_7
  have h8 : block8 Erdos23Certificate103R1H8Core.host292 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host292).trans Erdos23Certificate103R1H8Core.value292_8
  have h9 : block9 Erdos23Certificate103R1H8Core.host292 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host292).trans Erdos23Certificate103R1H8Core.value292_9
  have h10 : block10 Erdos23Certificate103R1H8Core.host292 = 5505094416795674625849600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host292).trans Erdos23Certificate103R1H8Core.value292_10
  have h11 : block11 Erdos23Certificate103R1H8Core.host292 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host292).trans Erdos23Certificate103R1H8Core.value292_11
  have h12 : block12 Erdos23Certificate103R1H8Core.host292 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host292).trans Erdos23Certificate103R1H8Core.value292_12
  have h13 : block13 Erdos23Certificate103R1H8Core.host292 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host292).trans Erdos23Certificate103R1H8Core.value292_13
  have h14 : block14 Erdos23Certificate103R1H8Core.host292 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host292).trans Erdos23Certificate103R1H8Core.value292_14
  have h15 : block15 Erdos23Certificate103R1H8Core.host292 = -21208647197005877142057600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host292).trans Erdos23Certificate103R1H8Core.value292_15
  have h16 : block16 Erdos23Certificate103R1H8Core.host292 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host292).trans Erdos23Certificate103R1H8Core.value292_16
  have h17 : block17 Erdos23Certificate103R1H8Core.host292 = -1131067875332844253347840 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host292).trans Erdos23Certificate103R1H8Core.value292_17
  have h18 : block18 Erdos23Certificate103R1H8Core.host292 = 21800482528906051483449600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host292).trans Erdos23Certificate103R1H8Core.value292_18
  have h19 : block19 Erdos23Certificate103R1H8Core.host292 = 7493866711466008407592320 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host292).trans Erdos23Certificate103R1H8Core.value292_19
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host292 = -58279250199761374849920 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host292).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked293 : score (matrix 8 0x1001b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host293 = matrix 8 0x1001b3 :=
    padded_eq 0x1001b3 Erdos23Certificate103R1H8Core.padding293 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host293 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags293_4, Erdos23Certificate103R1H8Core.tagsOK293_4, Erdos23Certificate103R1H8Core.tagLabelsOK293_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host293 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags293_5, Erdos23Certificate103R1H8Core.tagsOK293_5, Erdos23Certificate103R1H8Core.tagLabelsOK293_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host293 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags293_6, Erdos23Certificate103R1H8Core.tagsOK293_6, Erdos23Certificate103R1H8Core.tagLabelsOK293_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host293 = -4315383889689600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host293).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host293 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged293_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host293 = 743681163264000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host293).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host293 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged293_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host293 = 2176135285824000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host293).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host293 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged293_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host293 = 852207695567660680080000 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host293).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host293 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged293_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host293 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host293).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host293 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged293_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host293 = -1162473690101091718118400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host293).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host293 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged293_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host293 = 17690856189379611034118400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host293).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host293 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged293_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host293 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host293).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host293 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged293_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host293 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host293).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host293 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged293_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host293 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host293).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host293 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged293_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host293 = 12529858157736902051558400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host293).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host293 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged293_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host293 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host293).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host293 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged293_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host293 = -26172314013507376082918400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host293).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host293 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged293_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host293 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host293).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host293 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged293_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host293 = 1979657582615055837244800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host293).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host293 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged293_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host293 = -16213693861209660106118400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host293).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host293 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged293_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host293 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host293).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host293 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged293_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host293 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host293).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host293 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged293_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host293 = 8406402219983245697971200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host293).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host293 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged293_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host293 = 3426923633163293244919680 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host293).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host293 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged293_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host293 = -58143526973959361262720 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host293).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked294 : score (matrix 8 0x3001b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host294 = matrix 8 0x3001b3 :=
    padded_eq 0x3001b3 Erdos23Certificate103R1H8Core.padding294 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host294 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags294_4, Erdos23Certificate103R1H8Core.tagsOK294_4, Erdos23Certificate103R1H8Core.tagLabelsOK294_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host294 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags294_5, Erdos23Certificate103R1H8Core.tagsOK294_5, Erdos23Certificate103R1H8Core.tagLabelsOK294_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host294 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags294_6, Erdos23Certificate103R1H8Core.tagsOK294_6, Erdos23Certificate103R1H8Core.tagLabelsOK294_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host294 = -1365921603072000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host294).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host294 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged294_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host294 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host294).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host294 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged294_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host294 = 414665763264000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host294).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host294 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged294_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host294 = 699515176986176705364480 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host294).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host294 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged294_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host294 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host294).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host294 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged294_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host294 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host294).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host294 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged294_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host294 = -37323842130223280684928000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host294).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host294 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged294_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host294 = -12837134987791395248908800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host294).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host294 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged294_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host294 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host294).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host294 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged294_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host294 = 198579997819777590374400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host294).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host294 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged294_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host294 = -3003062399687455358803200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host294).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host294 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged294_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host294 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host294).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host294 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged294_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host294 = 7441225823489796173491200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host294).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host294 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged294_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host294 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host294).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host294 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged294_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host294 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host294).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host294 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged294_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host294 = 9923896033542950433580800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host294).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host294 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged294_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host294 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host294).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host294 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged294_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host294 = 634897060988254922511360 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host294).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host294 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged294_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host294 = -419320493182172653440000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host294).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host294 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged294_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host294 = 34335137841868216790400 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host294).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host294 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged294_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host294 = -35602166620023479903967360 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host294).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked295 : score (matrix 8 0x5001b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host295 = matrix 8 0x5001b3 :=
    padded_eq 0x5001b3 Erdos23Certificate103R1H8Core.padding295 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host295 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags295_4, Erdos23Certificate103R1H8Core.tagsOK295_4, Erdos23Certificate103R1H8Core.tagLabelsOK295_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host295 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags295_5, Erdos23Certificate103R1H8Core.tagsOK295_5, Erdos23Certificate103R1H8Core.tagLabelsOK295_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host295 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags295_6, Erdos23Certificate103R1H8Core.tagsOK295_6, Erdos23Certificate103R1H8Core.tagLabelsOK295_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host295 = -1601899852032000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host295).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host295 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged295_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host295 = 655671558144000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host295).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host295 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged295_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host295 = 112077607968000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host295).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host295 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged295_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host295 = 612843748693805964906720 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host295).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host295 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged295_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host295 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host295).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host295 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged295_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host295 = -2824599195782094887654400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host295).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host295 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged295_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host295 = -29792381250802235885913600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host295).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host295 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged295_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host295 = -3705324055531465098470400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host295).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host295 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged295_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host295 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host295).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host295 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged295_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host295 = 24675707303304668845113600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host295).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host295 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged295_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host295 = -5467423432075731791136000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host295).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host295 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged295_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host295 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host295).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host295 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged295_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host295 = -8475411764340259677619200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host295).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host295 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged295_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host295 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host295).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host295 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged295_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host295 = 454213969774080416769600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host295).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host295 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged295_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host295 = -2762456944512912221779200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host295).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host295 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged295_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host295 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host295).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host295 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged295_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host295 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host295).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host295 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged295_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host295 = -128794142530553971708800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host295).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host295 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged295_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host295 = -359512719262719235200960 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host295).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host295 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged295_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host295 = -28607289168985417542692640 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host295).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked296 : score (matrix 8 0x41001b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host296 = matrix 8 0x41001b3 :=
    padded_eq 0x41001b3 Erdos23Certificate103R1H8Core.padding296 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host296 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags296_4, Erdos23Certificate103R1H8Core.tagsOK296_4, Erdos23Certificate103R1H8Core.tagLabelsOK296_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host296 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags296_5, Erdos23Certificate103R1H8Core.tagsOK296_5, Erdos23Certificate103R1H8Core.tagLabelsOK296_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host296 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags296_6, Erdos23Certificate103R1H8Core.tagsOK296_6, Erdos23Certificate103R1H8Core.tagLabelsOK296_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host296 = -5244148997452800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host296).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host296 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged296_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host296 = 327835779072000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host296).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host296 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged296_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host296 = 1169390476800000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host296).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host296 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged296_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host296 = -448383812592339319920000 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host296).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host296 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged296_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host296 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host296).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host296 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged296_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host296 = -4747921700556527424806400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host296).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host296 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged296_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host296 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host296).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host296 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged296_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host296 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host296).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host296 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged296_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host296 = 26435864179258715432736000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host296).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host296 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged296_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host296 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host296).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host296 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged296_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host296 = 7148155752868367009030400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host296).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host296 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged296_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host296 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host296).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host296 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged296_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host296 = -39836344033073999954880000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host296).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host296 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged296_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host296 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host296).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host296 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged296_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host296 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host296).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host296 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged296_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host296 = -8547414251462486652412800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host296).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host296 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged296_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host296 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host296).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host296 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged296_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host296 = 23563914069434255278080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host296).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host296 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged296_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host296 = 762398025119222382144000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host296).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host296 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged296_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host296 = 670390776909160126905600 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host296).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host296 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged296_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host296 = -22286613891041254145925120 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host296).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked297 : score (matrix 8 0x5b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host297 = matrix 8 0x5b3 :=
    padded_eq 0x5b3 Erdos23Certificate103R1H8Core.padding297 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host297 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags297_4, Erdos23Certificate103R1H8Core.tagsOK297_4, Erdos23Certificate103R1H8Core.tagLabelsOK297_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host297 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags297_5, Erdos23Certificate103R1H8Core.tagsOK297_5, Erdos23Certificate103R1H8Core.tagLabelsOK297_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host297 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags297_6, Erdos23Certificate103R1H8Core.tagsOK297_6, Erdos23Certificate103R1H8Core.tagLabelsOK297_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host297 = -3761860836096000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host297).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host297 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged297_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host297 = 367440101376000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host297).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host297 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged297_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host297 = 0 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host297).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host297 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged297_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host297 = 2000106685146176705364480 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host297).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host297 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged297_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host297 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host297).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host297 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged297_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host297 = 5435005565539978358918400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host297).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host297 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged297_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host297 = -2898250577460967001702400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host297).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host297 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged297_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host297 = -8201689093960307964633600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host297).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host297 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged297_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host297 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host297).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host297 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged297_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host297 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host297).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host297 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged297_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host297 = -1000673010329205696307200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host297).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host297 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged297_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host297 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host297).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host297 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged297_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host297 = 1968936399035094652876800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host297).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host297 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged297_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host297 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host297).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host297 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged297_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host297 = 5343477619434513525196800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host297).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host297 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged297_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host297 = -8409442085435652978614400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host297).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host297 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged297_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host297 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host297).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host297 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged297_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host297 = -115353062457800843627520 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host297).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host297 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged297_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host297 = 4458153509096532384360000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host297).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host297 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged297_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host297 = 4755980849567693129967360 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host297).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host297 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged297_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host297 = -58167936543945728201280 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host297).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked298 : score (matrix 8 0x85b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host298 = matrix 8 0x85b3 :=
    padded_eq 0x85b3 Erdos23Certificate103R1H8Core.padding298 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host298 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags298_4, Erdos23Certificate103R1H8Core.tagsOK298_4, Erdos23Certificate103R1H8Core.tagLabelsOK298_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host298 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags298_5, Erdos23Certificate103R1H8Core.tagsOK298_5, Erdos23Certificate103R1H8Core.tagLabelsOK298_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host298 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags298_6, Erdos23Certificate103R1H8Core.tagsOK298_6, Erdos23Certificate103R1H8Core.tagLabelsOK298_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host298 = 818729285760000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host298).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host298 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged298_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host298 = -92410085376000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host298).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host298 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged298_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host298 = 644276076192000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host298).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host298 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged298_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host298 = 1848526581043614532462080 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host298).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host298 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged298_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host298 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host298).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host298 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged298_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host298 = -3983941512562732110259200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host298).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host298 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged298_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host298 = 11322467122728043427328000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host298).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host298 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged298_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host298 = -11247136270213470007334400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host298).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host298 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged298_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host298 = -5797454361675119187206400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host298).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host298 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged298_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host298 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host298).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host298 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged298_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host298 = -1117782373593475667347200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host298).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host298 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged298_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host298 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host298).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host298 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged298_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host298 = 2351416717491867715449600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host298).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host298 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged298_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host298 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host298).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host298 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged298_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host298 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host298).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host298 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged298_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host298 = 3390892828402758582700800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host298).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host298 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged298_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host298 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host298).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host298 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged298_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host298 = 265250060011851868149120 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host298).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host298 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged298_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host298 = -492630932789355750801600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host298).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host298 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged298_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host298 = 2031572726606032419795840 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host298).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host298 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged298_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host298 = -58224137973984177063360 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host298).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked299 : score (matrix 8 0x2085b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host299 = matrix 8 0x2085b3 :=
    padded_eq 0x2085b3 Erdos23Certificate103R1H8Core.padding299 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host299 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags299_4, Erdos23Certificate103R1H8Core.tagsOK299_4, Erdos23Certificate103R1H8Core.tagLabelsOK299_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host299 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags299_5, Erdos23Certificate103R1H8Core.tagsOK299_5, Erdos23Certificate103R1H8Core.tagLabelsOK299_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host299 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags299_6, Erdos23Certificate103R1H8Core.tagsOK299_6, Erdos23Certificate103R1H8Core.tagLabelsOK299_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host299 = 5274414248601600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host299).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host299 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged299_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host299 = -180419690496000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host299).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host299 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged299_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host299 = 905549323680000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host299).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host299 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged299_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host299 = 1698058891419974161372800 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host299).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host299 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged299_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host299 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host299).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host299 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged299_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host299 = -2040358500822422594073600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host299).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host299 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged299_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host299 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host299).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host299 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged299_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host299 = 1465287320191136284800000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host299).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host299 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged299_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host299 = -3174531997103058942086400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host299).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host299 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged299_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host299 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host299).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host299 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged299_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host299 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host299).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host299 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged299_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host299 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host299).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host299 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged299_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host299 = 2236008841681761172857600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host299).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host299 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged299_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host299 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host299).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host299 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged299_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host299 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host299).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host299 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged299_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host299 = -4592058464643407786188800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host299).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host299 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged299_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host299 = -939987538444800000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host299).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host299 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged299_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host299 = 1520186062029169934762880 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host299).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host299 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged299_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host299 = -1490280987741252633216000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host299).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host299 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged299_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host299 = -740150580986951305799040 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host299).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host299 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged299_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host299 = -58283072634251707570560 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host299).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow285 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[285 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked285
  · exact checked286
  · exact checked287
  · exact checked288
  · exact checked289
  · exact checked290
  · exact checked291
  · exact checked292
  · exact checked293
  · exact checked294
  · exact checked295
  · exact checked296
  · exact checked297
  · exact checked298
  · exact checked299
end Erdos23Certificate103R1H8
