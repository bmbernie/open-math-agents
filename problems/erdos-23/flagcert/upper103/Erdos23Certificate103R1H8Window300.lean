import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8CoreTaggedHost300
import Erdos23Certificate103R1H8CoreTaggedHost301
import Erdos23Certificate103R1H8CoreTaggedHost302
import Erdos23Certificate103R1H8CoreTaggedHost303
import Erdos23Certificate103R1H8CoreTaggedHost304
import Erdos23Certificate103R1H8CoreTaggedHost305
import Erdos23Certificate103R1H8CoreTaggedHost306
import Erdos23Certificate103R1H8CoreTaggedHost307
import Erdos23Certificate103R1H8CoreTaggedHost308
import Erdos23Certificate103R1H8CoreTaggedHost309
import Erdos23Certificate103R1H8CoreTaggedHost310
import Erdos23Certificate103R1H8CoreTaggedHost311
import Erdos23Certificate103R1H8CoreTaggedHost312
import Erdos23Certificate103R1H8CoreTaggedHost313
import Erdos23Certificate103R1H8CoreTaggedHost314

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked300 : score (matrix 8 0x4085b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host300 = matrix 8 0x4085b3 :=
    padded_eq 0x4085b3 Erdos23Certificate103R1H8Core.padding300 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host300 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags300_4, Erdos23Certificate103R1H8Core.tagsOK300_4, Erdos23Certificate103R1H8Core.tagLabelsOK300_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host300 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags300_5, Erdos23Certificate103R1H8Core.tagsOK300_5, Erdos23Certificate103R1H8Core.tagLabelsOK300_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host300 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags300_6, Erdos23Certificate103R1H8Core.tagsOK300_6, Erdos23Certificate103R1H8Core.tagLabelsOK300_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host300 = 3278371251110400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host300).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host300 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged300_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host300 = -464250667008000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host300).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host300 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged300_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host300 = 1169791585344000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host300).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host300 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged300_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host300 = 1623908757523460019590880 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host300).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host300 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged300_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host300 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host300).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host300 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged300_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host300 = 5052656057462727808972800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host300).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host300 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged300_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host300 = -14714594061141163256064000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host300).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host300 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged300_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host300 = 5406790050485976754944000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host300).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host300 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged300_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host300 = 15152975777900105366227200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host300).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host300 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged300_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host300 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host300).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host300 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged300_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host300 = 1623058379712000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host300).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host300 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged300_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host300 = -12994488798200371971648000 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host300).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host300 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged300_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host300 = -3071296693488814802150400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host300).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host300 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged300_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host300 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host300).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host300 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged300_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host300 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host300).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host300 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged300_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host300 = 1322364825736032461875200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host300).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host300 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged300_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host300 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host300).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host300 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged300_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host300 = 764961614936156689584000 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host300).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host300 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged300_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host300 = -1465301544675973300560000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host300).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host300 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged300_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host300 = -2743249217979488697841920 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host300).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host300 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged300_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host300 = -58302682282952927070240 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host300).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked301 : score (matrix 8 0x10085b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host301 = matrix 8 0x10085b3 :=
    padded_eq 0x10085b3 Erdos23Certificate103R1H8Core.padding301 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host301 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags301_4, Erdos23Certificate103R1H8Core.tagsOK301_4, Erdos23Certificate103R1H8Core.tagLabelsOK301_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host301 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags301_5, Erdos23Certificate103R1H8Core.tagsOK301_5, Erdos23Certificate103R1H8Core.tagLabelsOK301_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host301 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags301_6, Erdos23Certificate103R1H8Core.tagsOK301_6, Erdos23Certificate103R1H8Core.tagLabelsOK301_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host301 = 2705529321216000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host301).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host301 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged301_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host301 = 283830976512000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host301).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host301 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged301_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host301 = -424378835040000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host301).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host301 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged301_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host301 = 1698058891419974161372800 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host301).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host301 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged301_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host301 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host301).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host301 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged301_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host301 = -28405844552631675043200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host301).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host301 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged301_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host301 = 23515770805738502015059200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host301).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host301 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged301_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host301 = -12028799471652508684262400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host301).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host301 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged301_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host301 = -1798360144927280571801600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host301).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host301 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged301_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host301 = -6704114215866851027923200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host301).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host301 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged301_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host301 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host301).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host301 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged301_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host301 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host301).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host301 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged301_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host301 = -3408988419844507787040000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host301).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host301 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged301_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host301 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host301).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host301 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged301_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host301 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host301).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host301 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged301_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host301 = -2850678164847935038003200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host301).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host301 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged301_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host301 = -259547907600988768281600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host301).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host301 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged301_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host301 = 2204092474174885325938560 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host301).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host301 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged301_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host301 = -2445896218628654489770560 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host301).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host301 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged301_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host301 = -516299622339223138331520 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host301).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host301 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged301_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host301 = -58186376239219678086720 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host301).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked302 : score (matrix 8 0x40085b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host302 = matrix 8 0x40085b3 :=
    padded_eq 0x40085b3 Erdos23Certificate103R1H8Core.padding302 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host302 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags302_4, Erdos23Certificate103R1H8Core.tagsOK302_4, Erdos23Certificate103R1H8Core.tagLabelsOK302_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host302 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags302_5, Erdos23Certificate103R1H8Core.tagsOK302_5, Erdos23Certificate103R1H8Core.tagLabelsOK302_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host302 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags302_6, Erdos23Certificate103R1H8Core.tagsOK302_6, Erdos23Certificate103R1H8Core.tagLabelsOK302_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host302 = 3829922239680000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host302).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host302 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged302_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host302 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host302).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host302 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged302_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host302 = 629035615008000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host302).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host302 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged302_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host302 = 547935072883614532462080 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host302).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host302 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged302_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host302 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host302).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host302 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged302_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host302 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host302).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host302 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged302_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host302 = 2794549914428188965753600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host302).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host302 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged302_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host302 = -7144538946152763027744000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host302).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host302 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged302_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host302 = -11892343321374526269792000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host302).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host302 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged302_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host302 = 14689376664758727454080000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host302).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host302 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged302_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host302 = -1217715881064392244787200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host302).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host302 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged302_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host302 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host302).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host302 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged302_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host302 = -1384659645613252613510400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host302).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host302 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged302_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host302 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host302).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host302 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged302_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host302 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host302).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host302 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged302_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host302 = -424975422287937138652800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host302).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host302 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged302_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host302 = -712618979464766291558400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host302).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host302 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged302_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host302 = 887300799840996556521600 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host302).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host302 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged302_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host302 = -874497815219147951729280 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host302).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host302 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged302_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host302 = 214995240303964683003840 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host302).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host302 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged302_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host302 = -58234464273293345952960 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host302).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked303 : score (matrix 8 0x105b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host303 = matrix 8 0x105b3 :=
    padded_eq 0x105b3 Erdos23Certificate103R1H8Core.padding303 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host303 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags303_4, Erdos23Certificate103R1H8Core.tagsOK303_4, Erdos23Certificate103R1H8Core.tagLabelsOK303_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host303 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags303_5, Erdos23Certificate103R1H8Core.tagsOK303_5, Erdos23Certificate103R1H8Core.tagLabelsOK303_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host303 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags303_6, Erdos23Certificate103R1H8Core.tagsOK303_6, Erdos23Certificate103R1H8Core.tagLabelsOK303_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host303 = 847962301017600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host303).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host303 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged303_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host303 = -92410085376000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host303).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host303 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged303_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host303 = 644276076192000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host303).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host303 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged303_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host303 = 1768115799949172091342240 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host303).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host303 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged303_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host303 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host303).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host303 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged303_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host303 = -2153742752344651663305600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host303).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host303 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged303_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host303 = -3866610581095065754406400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host303).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host303 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged303_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host303 = 5184758545775902017734400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host303).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host303 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged303_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host303 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host303).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host303 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged303_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host303 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host303).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host303 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged303_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host303 = -114438170118926467526400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host303).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host303 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged303_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host303 = -4387951532180886566918400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host303).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host303 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged303_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host303 = -1515690116125361595619200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host303).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host303 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged303_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host303 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host303).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host303 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged303_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host303 = 2717754411704224865728800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host303).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host303 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged303_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host303 = 1052670923338278619094400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host303).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host303 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged303_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host303 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host303).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host303 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged303_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host303 = 166148136999806863912320 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host303).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host303 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged303_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host303 = -916171061190784505620800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host303).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host303 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged303_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host303 = 607015018706939719674240 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host303).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host303 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged303_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host303 = -58313084747752375910400 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host303).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked304 : score (matrix 8 0x4105b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host304 = matrix 8 0x4105b3 :=
    padded_eq 0x4105b3 Erdos23Certificate103R1H8Core.padding304 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host304 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags304_4, Erdos23Certificate103R1H8Core.tagsOK304_4, Erdos23Certificate103R1H8Core.tagLabelsOK304_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host304 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags304_5, Erdos23Certificate103R1H8Core.tagsOK304_5, Erdos23Certificate103R1H8Core.tagLabelsOK304_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host304 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags304_6, Erdos23Certificate103R1H8Core.tagsOK304_6, Erdos23Certificate103R1H8Core.tagLabelsOK304_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host304 = 5332880279116800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host304).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host304 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged304_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host304 = -180419690496000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host304).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host304 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged304_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host304 = 905549323680000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host304).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host304 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged304_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host304 = 1584993425114712888163680 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host304).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host304 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged304_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host304 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host304).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host304 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged304_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host304 = -1088068943747819058931200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host304).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host304 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged304_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host304 = -13803355758930958437465600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host304).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host304 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged304_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host304 = -297122150535164303904000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host304).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host304 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged304_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host304 = 1117220974770724592140800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host304).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host304 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged304_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host304 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host304).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host304 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged304_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host304 = 2191115203200000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host304).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host304 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged304_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host304 = 277080008691036428121600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host304).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host304 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged304_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host304 = 4880299398759168613804800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host304).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host304 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged304_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host304 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host304).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host304 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged304_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host304 = 1942443353608818599424000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host304).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host304 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged304_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host304 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host304).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host304 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged304_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host304 = -641282983027200000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host304).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host304 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged304_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host304 = 1055280329875971688948800 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host304).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host304 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged304_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host304 = -585892067395407727876800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host304).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host304 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged304_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host304 = -2749002513519469615958400 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host304).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host304 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged304_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host304 = -58281810834786333532320 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host304).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked305 : score (matrix 8 0x8105b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host305 = matrix 8 0x8105b3 :=
    padded_eq 0x8105b3 Erdos23Certificate103R1H8Core.padding305 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host305 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags305_4, Erdos23Certificate103R1H8Core.tagsOK305_4, Erdos23Certificate103R1H8Core.tagLabelsOK305_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host305 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags305_5, Erdos23Certificate103R1H8Core.tagsOK305_5, Erdos23Certificate103R1H8Core.tagLabelsOK305_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host305 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags305_6, Erdos23Certificate103R1H8Core.tagsOK305_6, Erdos23Certificate103R1H8Core.tagLabelsOK305_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host305 = 2390748318720000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host305).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host305 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged305_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host305 = -180419690496000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host305).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host305 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged305_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host305 = 37987931808000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host305).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host305 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged305_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host305 = 1584993425114712888163680 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host305).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host305 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged305_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host305 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host305).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host305 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged305_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host305 = -5183611435565928608044800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host305).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host305 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged305_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host305 = -1136994155833845407500800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host305).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host305 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged305_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host305 = -170285498335285943270400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host305).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host305 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged305_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host305 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host305).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host305 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged305_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host305 = 4194389099364145897305600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host305).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host305 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged305_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host305 = 3246116759424000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host305).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host305 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged305_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host305 = 7480950363239024792217600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host305).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host305 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged305_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host305 = -8445451112484748691155200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host305).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host305 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged305_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host305 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host305).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host305 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged305_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host305 = -1684181505435397931044800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host305).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host305 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged305_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host305 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host305).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host305 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged305_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host305 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host305).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host305 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged305_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host305 = -425308526141233803358080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host305).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host305 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged305_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host305 = 68522059691926944816000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host305).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host305 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged305_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host305 = -1835792060448052077244800 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host305).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host305 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged305_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host305 = -58336027378681939116000 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host305).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked306 : score (matrix 8 0x10105b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host306 = matrix 8 0x10105b3 :=
    padded_eq 0x10105b3 Erdos23Certificate103R1H8Core.padding306 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host306 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags306_4, Erdos23Certificate103R1H8Core.tagsOK306_4, Erdos23Certificate103R1H8Core.tagLabelsOK306_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host306 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags306_5, Erdos23Certificate103R1H8Core.tagsOK306_5, Erdos23Certificate103R1H8Core.tagLabelsOK306_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host306 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags306_6, Erdos23Certificate103R1H8Core.tagsOK306_6, Erdos23Certificate103R1H8Core.tagLabelsOK306_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host306 = 4686730304486400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host306).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host306 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged306_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host306 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host306).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host306 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged306_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host306 = 722996071200000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host306).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host306 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged306_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host306 = 1623908757523460019590880 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host306).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host306 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged306_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host306 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host306).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host306 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged306_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host306 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host306).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host306 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged306_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host306 = 7993773016055319006489600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host306).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host306 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged306_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host306 = -8542586837860995518064000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host306).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host306 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged306_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host306 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host306).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host306 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged306_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host306 = 537251413341278640153600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host306).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host306 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged306_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host306 = 1623058379712000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host306).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host306 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged306_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host306 = 1946823599953456721683200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host306).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host306 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged306_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host306 = -3904662151430619607065600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host306).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host306 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged306_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host306 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host306).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host306 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged306_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host306 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host306).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host306 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged306_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host306 = -5204819366310255112368000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host306).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host306 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged306_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host306 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host306).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host306 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged306_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host306 = 253252217792157101215680 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host306).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host306 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged306_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host306 = 326113268155521765446400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host306).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host306 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged306_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host306 = -2120183864662198298819520 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host306).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host306 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged306_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host306 = -58345192044475281737760 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host306).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked307 : score (matrix 8 0x40105b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host307 = matrix 8 0x40105b3 :=
    padded_eq 0x40105b3 Erdos23Certificate103R1H8Core.padding307 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host307 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags307_4, Erdos23Certificate103R1H8Core.tagsOK307_4, Erdos23Certificate103R1H8Core.tagLabelsOK307_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host307 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags307_5, Erdos23Certificate103R1H8Core.tagsOK307_5, Erdos23Certificate103R1H8Core.tagLabelsOK307_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host307 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags307_6, Erdos23Certificate103R1H8Core.tagsOK307_6, Erdos23Certificate103R1H8Core.tagLabelsOK307_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host307 = 872075266560000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host307).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host307 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged307_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host307 = 283830976512000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host307).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host307 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged307_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host307 = 44860597824000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host307).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host307 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged307_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host307 = 467524291789172091342240 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host307).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host307 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged307_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host307 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host307).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host307 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged307_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host307 = -1413298622174084500310400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host307).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host307 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged307_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host307 = -7547758977692656261468800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host307).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host307 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged307_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host307 = -1806503556830842710921600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host307).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host307 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged307_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host307 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host307).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host307 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged307_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host307 = 12770673564441262569264000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host307).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host307 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged307_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host307 = -2999194568354309374310400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host307).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host307 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged307_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host307 = -3468424640668767668793600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host307).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host307 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged307_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host307 = -3006077085290487338294400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host307).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host307 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged307_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host307 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host307).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host307 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged307_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host307 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host307).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host307 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged307_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host307 = -776864972783891727043200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host307).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host307 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged307_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host307 = 4779269357396178520339200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host307).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host307 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged307_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host307 = -163794667587182656150080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host307).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host307 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged307_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host307 = 1452230676435277623568800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host307).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host307 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged307_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host307 = 453095407960955389075200 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host307).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host307 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged307_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host307 = -58356952463376043703040 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host307).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked308 : score (matrix 8 0x80105b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host308 = matrix 8 0x80105b3 :=
    padded_eq 0x80105b3 Erdos23Certificate103R1H8Core.padding308 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host308 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags308_4, Erdos23Certificate103R1H8Core.tagsOK308_4, Erdos23Certificate103R1H8Core.tagLabelsOK308_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host308 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags308_5, Erdos23Certificate103R1H8Core.tagsOK308_5, Erdos23Certificate103R1H8Core.tagLabelsOK308_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host308 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags308_6, Erdos23Certificate103R1H8Core.tagsOK308_6, Erdos23Certificate103R1H8Core.tagLabelsOK308_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host308 = 3859155254937600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host308).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host308 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged308_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host308 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host308).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host308 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged308_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host308 = 629035615008000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host308).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host308 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged308_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host308 = 467524291789172091342240 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host308).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host308 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged308_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host308 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host308).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host308 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged308_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host308 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host308).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host308 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged308_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host308 = -12426406513459809804460800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host308).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host308 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged308_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host308 = -1046978423444653995657600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host308).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host308 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged308_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host308 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host308).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host308 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged308_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host308 = -2443810621608207878140800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host308).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host308 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged308_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host308 = -211333881576623319936000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host308).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host308 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged308_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host308 = -4031525238047433381024000 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host308).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host308 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged308_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host308 = 10620787858645328053804800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host308).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host308 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged308_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host308 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host308).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host308 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged308_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host308 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host308).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host308 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged308_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host308 = 5386936871670735569385600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host308).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host308 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged308_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host308 = 260084599574090218214400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host308).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host308 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged308_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host308 = -24377754819927518639040 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host308).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host308 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged308_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host308 = -149223451361854719043680 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host308).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host308 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged308_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host308 = -948119561316727271859840 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host308).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host308 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged308_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host308 = -58250954010311956014720 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host308).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked309 : score (matrix 8 0x405b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host309 = matrix 8 0x405b3 :=
    padded_eq 0x405b3 Erdos23Certificate103R1H8Core.padding309 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host309 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags309_4, Erdos23Certificate103R1H8Core.tagsOK309_4, Erdos23Certificate103R1H8Core.tagLabelsOK309_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host309 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags309_5, Erdos23Certificate103R1H8Core.tagsOK309_5, Erdos23Certificate103R1H8Core.tagLabelsOK309_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host309 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags309_6, Erdos23Certificate103R1H8Core.tagsOK309_6, Erdos23Certificate103R1H8Core.tagLabelsOK309_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host309 = 675515611468800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host309).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host309 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged309_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host309 = 327835779072000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host309).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host309 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged309_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host309 = -19514169792000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host309).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host309 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged309_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host309 = 1848526581043614532462080 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host309).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host309 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged309_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host309 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host309).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host309 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged309_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host309 = 322632968490051682137600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host309).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host309 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged309_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host309 = 3886584614216858004134400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host309).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host309 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged309_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host309 = -12329210394556621880256000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host309).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host309 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged309_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host309 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host309).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host309 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged309_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host309 = -394979248715465016000000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host309).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host309 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged309_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host309 = -1117782373593475667347200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host309).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host309 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged309_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host309 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host309).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host309 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged309_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host309 = -2545969016517989634489600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host309).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host309 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged309_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host309 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host309).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host309 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged309_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host309 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host309).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host309 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged309_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host309 = 7905851034162463264320000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host309).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host309 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged309_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host309 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host309).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host309 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged309_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host309 = 1699935619724647168176000 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host309).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host309 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged309_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host309 = -1745306179914127034712000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host309).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host309 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged309_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host309 = 1427729739340254912668160 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host309).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host309 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged309_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host309 = -58149435570989668906560 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host309).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked310 : score (matrix 8 0x20405b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host310 = matrix 8 0x20405b3 :=
    padded_eq 0x20405b3 Erdos23Certificate103R1H8Core.padding310 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host310 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags310_4, Erdos23Certificate103R1H8Core.tagsOK310_4, Erdos23Certificate103R1H8Core.tagLabelsOK310_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host310 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags310_5, Erdos23Certificate103R1H8Core.tagsOK310_5, Erdos23Certificate103R1H8Core.tagLabelsOK310_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host310 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags310_6, Erdos23Certificate103R1H8Core.tagsOK310_6, Erdos23Certificate103R1H8Core.tagLabelsOK310_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host310 = 454753204070400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host310).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host310 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged310_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host310 = 283830976512000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host310).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host310 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged310_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host310 = 31522889664000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host310).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host310 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged310_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host310 = 1698058891419974161372800 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host310).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host310 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged310_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host310 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host310).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host310 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged310_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host310 = 2185568919104198261875200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host310).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host310 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged310_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host310 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host310).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host310 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged310_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host310 = -26916132670759769483635200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host310).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host310 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged310_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host310 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host310).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host310 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged310_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host310 = 19152362081678438114380800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host310).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host310 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged310_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host310 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host310).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host310 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged310_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host310 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host310).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host310 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged310_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host310 = -9652584922457526002822400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host310).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host310 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged310_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host310 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host310).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host310 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged310_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host310 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host310).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host310 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged310_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host310 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host310).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host310 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged310_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host310 = 10328233795815451137062400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host310).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host310 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged310_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host310 = 2023585366036176073267200 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host310).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host310 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged310_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host310 = 883445715398973683577600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host310).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host310 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged310_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host310 = -530820165624945929089920 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host310).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host310 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged310_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host310 = -58175919142629984011520 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host310).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked311 : score (matrix 8 0x40405b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host311 = matrix 8 0x40405b3 :=
    padded_eq 0x40405b3 Erdos23Certificate103R1H8Core.padding311 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host311 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags311_4, Erdos23Certificate103R1H8Core.tagsOK311_4, Erdos23Certificate103R1H8Core.tagLabelsOK311_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host311 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags311_5, Erdos23Certificate103R1H8Core.tagsOK311_5, Erdos23Certificate103R1H8Core.tagLabelsOK311_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host311 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags311_6, Erdos23Certificate103R1H8Core.tagsOK311_6, Erdos23Certificate103R1H8Core.tagLabelsOK311_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host311 = 1216089284313600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host311).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host311 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged311_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host311 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host311).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host311 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged311_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host311 = -162320871744000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host311).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host311 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged311_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host311 = 547935072883614532462080 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host311).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host311 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged311_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host311 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host311).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host311 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged311_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host311 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host311).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host311 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged311_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host311 = 11200510608117651708537600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host311).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host311 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged311_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host311 = -9139156947938334734380800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host311).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host311 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged311_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host311 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host311).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host311 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged311_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host311 = 3429677574428851840089600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host311).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host311 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged311_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host311 = -5961774371602376266214400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host311).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host311 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged311_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host311 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host311).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host311 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged311_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host311 = -899596270520030028326400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host311).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host311 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged311_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host311 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host311).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host311 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged311_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host311 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host311).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host311 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged311_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host311 = -4426538039416423920556800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host311).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host311 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged311_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host311 = 2389371487622406549964800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host311).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host311 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged311_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host311 = 1135108653538190562891840 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host311).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host311 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged311_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host311 = 106727510168804909238720 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host311).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host311 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged311_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host311 = 505803854127855333096000 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host311).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host311 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged311_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host311 = -58162456020189513197760 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host311).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked312 : score (matrix 8 0x1005b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host312 = matrix 8 0x1005b3 :=
    padded_eq 0x1005b3 Erdos23Certificate103R1H8Core.padding312 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host312 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags312_4, Erdos23Certificate103R1H8Core.tagsOK312_4, Erdos23Certificate103R1H8Core.tagLabelsOK312_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host312 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags312_5, Erdos23Certificate103R1H8Core.tagsOK312_5, Erdos23Certificate103R1H8Core.tagLabelsOK312_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host312 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags312_6, Erdos23Certificate103R1H8Core.tagsOK312_6, Erdos23Certificate103R1H8Core.tagLabelsOK312_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host312 = 165675045772800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host312).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host312 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged312_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host312 = 327835779072000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host312).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host312 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged312_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host312 = 1218452837376000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host312).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host312 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged312_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host312 = 699515176986176705364480 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host312).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host312 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged312_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host312 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host312).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host312 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged312_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host312 = -202452089274233028556800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host312).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host312 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged312_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host312 = -3785775852043903650048000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host312).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host312 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged312_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host312 = -1894568945277792629376000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host312).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host312 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged312_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host312 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host312).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host312 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged312_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host312 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host312).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host312 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged312_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host312 = 8749817806179973871174400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host312).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host312 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged312_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host312 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host312).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host312 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged312_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host312 = -5989977857431175376326400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host312).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host312 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged312_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host312 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host312).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host312 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged312_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host312 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host312).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host312 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged312_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host312 = -4813200573030683971084800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host312).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host312 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged312_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host312 = -3428828497104338189145600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host312).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host312 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged312_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host312 = 562147728680840209114560 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host312).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host312 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged312_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host312 = 4783170142209164135099520 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host312).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host312 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged312_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host312 = 3549989913253271799329280 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host312).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host312 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged312_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host312 = -58199384631900124455360 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host312).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked313 : score (matrix 8 0x41005b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host313 = matrix 8 0x41005b3 :=
    padded_eq 0x41005b3 Erdos23Certificate103R1H8Core.padding313 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host313 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags313_4, Erdos23Certificate103R1H8Core.tagsOK313_4, Erdos23Certificate103R1H8Core.tagLabelsOK313_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host313 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags313_5, Erdos23Certificate103R1H8Core.tagsOK313_5, Erdos23Certificate103R1H8Core.tagLabelsOK313_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host313 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags313_6, Erdos23Certificate103R1H8Core.tagsOK313_6, Erdos23Certificate103R1H8Core.tagLabelsOK313_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host313 = -1157401552435200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host313).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host313 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged313_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host313 = 283830976512000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host313).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host313 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged313_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host313 = 194898412800000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host313).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host313 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged313_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host313 = -601076331173823294635520 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host313).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host313 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged313_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host313 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host313).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host313 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged313_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host313 = -1300355457662364213849600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host313).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host313 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged313_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host313 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host313).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host313 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged313_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host313 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host313).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host313 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged313_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host313 = -369472355929089315590400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host313).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host313 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged313_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host313 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host313).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host313 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged313_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host313 = -1011199172638846561344000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host313).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host313 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged313_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host313 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host313).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host313 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged313_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host313 = -1176349274039568993753600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host313).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host313 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged313_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host313 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host313).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host313 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged313_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host313 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host313).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host313 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged313_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host313 = -4109466499314438361392000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host313).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host313 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged313_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host313 = -732079035433140461568000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host313).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host313 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged313_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host313 = 493475652988261495891200 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host313).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host313 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged313_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host313 = 4405450657347794374115520 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host313).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host313 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged313_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host313 = 5021415893998857192702720 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host313).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host313 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged313_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host313 = -58328084979558139423680 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host313).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked314 : score (matrix 8 0x81005b3) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host314 = matrix 8 0x81005b3 :=
    padded_eq 0x81005b3 Erdos23Certificate103R1H8Core.padding314 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host314 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags314_4, Erdos23Certificate103R1H8Core.tagsOK314_4, Erdos23Certificate103R1H8Core.tagLabelsOK314_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host314 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags314_5, Erdos23Certificate103R1H8Core.tagsOK314_5, Erdos23Certificate103R1H8Core.tagLabelsOK314_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host314 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags314_6, Erdos23Certificate103R1H8Core.tagsOK314_6, Erdos23Certificate103R1H8Core.tagLabelsOK314_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host314 = -2044766644185600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host314).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host314 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged314_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host314 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host314).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host314 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged314_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host314 = -552212169600000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host314).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host314 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged314_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host314 = -601076331173823294635520 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host314).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host314 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged314_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host314 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host314).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host314 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged314_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host314 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host314).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host314 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged314_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host314 = -10349227610129776630118400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host314).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host314 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged314_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host314 = -5973112426573207834617600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host314).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host314 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged314_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host314 = 4127868454058844876201600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host314).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host314 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged314_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host314 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host314).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host314 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged314_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host314 = -12249066741312085221196800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host314).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host314 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged314_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host314 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host314).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host314 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged314_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host314 = 794638368618192687225600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host314).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host314 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged314_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host314 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host314).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host314 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged314_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host314 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host314).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host314 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged314_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host314 = -3044348968036923164995200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host314).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host314 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged314_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host314 = 4169326130584106475801600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host314).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host314 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged314_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host314 = 449840775924153623571840 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host314).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host314 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged314_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host314 = -1505002766541054717903360 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host314).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host314 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged314_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host314 = -506408605999257874815360 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host314).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host314 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged314_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host314 = -27283548534366431075481600 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host314).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow300 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[300 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked300
  · exact checked301
  · exact checked302
  · exact checked303
  · exact checked304
  · exact checked305
  · exact checked306
  · exact checked307
  · exact checked308
  · exact checked309
  · exact checked310
  · exact checked311
  · exact checked312
  · exact checked313
  · exact checked314
end Erdos23Certificate103R1H8
