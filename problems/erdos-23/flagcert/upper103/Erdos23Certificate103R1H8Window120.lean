import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8CoreTaggedHost120
import Erdos23Certificate103R1H8CoreTaggedHost121
import Erdos23Certificate103R1H8CoreTaggedHost122
import Erdos23Certificate103R1H8CoreTaggedHost123
import Erdos23Certificate103R1H8CoreTaggedHost124
import Erdos23Certificate103R1H8CoreTaggedHost125
import Erdos23Certificate103R1H8CoreTaggedHost126
import Erdos23Certificate103R1H8CoreTaggedHost127
import Erdos23Certificate103R1H8CoreTaggedHost128
import Erdos23Certificate103R1H8CoreTaggedHost129
import Erdos23Certificate103R1H8CoreTaggedHost130
import Erdos23Certificate103R1H8CoreTaggedHost131
import Erdos23Certificate103R1H8CoreTaggedHost132
import Erdos23Certificate103R1H8CoreTaggedHost133
import Erdos23Certificate103R1H8CoreTaggedHost134

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked120 : score (matrix 8 0x4008713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host120 = matrix 8 0x4008713 :=
    padded_eq 0x4008713 Erdos23Certificate103R1H8Core.padding120 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host120 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags120_4, Erdos23Certificate103R1H8Core.tagsOK120_4, Erdos23Certificate103R1H8Core.tagLabelsOK120_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host120 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags120_5, Erdos23Certificate103R1H8Core.tagsOK120_5, Erdos23Certificate103R1H8Core.tagLabelsOK120_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host120 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags120_6, Erdos23Certificate103R1H8Core.tagsOK120_6, Erdos23Certificate103R1H8Core.tagLabelsOK120_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host120 = -4835383293427200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host120).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host120 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged120_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host120 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host120).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host120 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged120_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host120 = 531084866976000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host120).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host120 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged120_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host120 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host120).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host120 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged120_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host120 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host120).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host120 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged120_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host120 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host120).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host120 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged120_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host120 = 13543634050258829091091200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host120).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host120 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged120_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host120 = -2309588701968134398118400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host120).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host120 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged120_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host120 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host120).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host120 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged120_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host120 = -11563751456825693734684800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host120).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host120 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged120_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host120 = 3173147307366732310579200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host120).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host120 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged120_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host120 = 1000627157341359309991680 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host120).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host120 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged120_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host120 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host120).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host120 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged120_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host120 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host120).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host120 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged120_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host120 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host120).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host120 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged120_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host120 = 5230982505426910671456000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host120).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host120 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged120_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host120 = -2155416153532009778073600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host120).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host120 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged120_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host120 = -820786127667343852236480 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host120).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host120 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged120_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host120 = 163518095136833240872320 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host120).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host120 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged120_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host120 = -2016348434680295610019200 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host120).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host120 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged120_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host120 = -58280185594012749142080 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host120).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked121 : score (matrix 8 0xc008713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host121 = matrix 8 0xc008713 :=
    padded_eq 0xc008713 Erdos23Certificate103R1H8Core.padding121 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host121 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags121_4, Erdos23Certificate103R1H8Core.tagsOK121_4, Erdos23Certificate103R1H8Core.tagLabelsOK121_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host121 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags121_5, Erdos23Certificate103R1H8Core.tagsOK121_5, Erdos23Certificate103R1H8Core.tagLabelsOK121_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host121 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags121_6, Erdos23Certificate103R1H8Core.tagsOK121_6, Erdos23Certificate103R1H8Core.tagLabelsOK121_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host121 = -3610365902668800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host121).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host121 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged121_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host121 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host121).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host121 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged121_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host121 = -840830352672000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host121).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host121 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged121_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host121 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host121).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host121 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged121_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host121 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host121).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host121 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged121_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host121 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host121).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host121 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged121_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host121 = -10585675914357119742201600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host121).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host121 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged121_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host121 = -4551165177159594866515200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host121).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host121 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged121_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host121 = 13006072249709683464115200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host121).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host121 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged121_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host121 = -12973835801923022557843200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host121).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host121 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged121_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host121 = 8770127822239014506304000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host121).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host121 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged121_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host121 = 2854899295466090549656320 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host121).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host121 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged121_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host121 = 11926357776483042986438400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host121).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host121 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged121_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host121 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host121).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host121 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged121_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host121 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host121).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host121 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged121_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host121 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host121).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host121 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged121_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host121 = -2375436258307931659545600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host121).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host121 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged121_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host121 = -597719516973978600382080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host121).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host121 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged121_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host121 = -223827305501780402283840 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host121).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host121 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged121_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host121 = -856847925860513005884480 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host121).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host121 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged121_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host121 = -58247011526909328142080 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host121).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked122 : score (matrix 8 0x10713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host122 = matrix 8 0x10713 :=
    padded_eq 0x10713 Erdos23Certificate103R1H8Core.padding122 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host122 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags122_4, Erdos23Certificate103R1H8Core.tagsOK122_4, Erdos23Certificate103R1H8Core.tagLabelsOK122_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host122 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags122_5, Erdos23Certificate103R1H8Core.tagsOK122_5, Erdos23Certificate103R1H8Core.tagLabelsOK122_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host122 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags122_6, Erdos23Certificate103R1H8Core.tagsOK122_6, Erdos23Certificate103R1H8Core.tagLabelsOK122_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host122 = -12112453652889600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host122).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host122 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged122_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host122 = -2200240128000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host122).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host122 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged122_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host122 = -354257236224000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host122).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host122 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged122_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host122 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host122).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host122 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged122_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host122 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host122).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host122 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged122_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host122 = 3948695004679254400896000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host122).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host122 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged122_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host122 = 23826643410185453070316800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host122).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host122 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged122_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host122 = -8024140765095537723033600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host122).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host122 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged122_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host122 = -106900531063557454785600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host122).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host122 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged122_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host122 = -1055644629877594812729600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host122).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host122 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged122_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host122 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host122).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host122 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged122_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host122 = -1629594075606629874370560 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host122).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host122 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged122_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host122 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host122).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host122 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged122_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host122 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host122).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host122 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged122_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host122 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host122).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host122 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged122_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host122 = -8007217803667312936214400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host122).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host122 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged122_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host122 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host122).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host122 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged122_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host122 = 2024787116579550314167680 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host122).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host122 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged122_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host122 = -387327719552291942074560 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host122).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host122 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged122_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host122 = 1821446479434540603024000 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host122).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host122 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged122_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host122 = -58164643225726354803840 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host122).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked123 : score (matrix 8 0x810713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host123 = matrix 8 0x810713 :=
    padded_eq 0x810713 Erdos23Certificate103R1H8Core.padding123 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host123 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags123_4, Erdos23Certificate103R1H8Core.tagsOK123_4, Erdos23Certificate103R1H8Core.tagLabelsOK123_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host123 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags123_5, Erdos23Certificate103R1H8Core.tagsOK123_5, Erdos23Certificate103R1H8Core.tagLabelsOK123_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host123 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags123_6, Erdos23Certificate103R1H8Core.tagsOK123_6, Erdos23Certificate103R1H8Core.tagLabelsOK123_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host123 = -5970759391411200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host123).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host123 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged123_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host123 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host123).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host123 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged123_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host123 = -206521515360000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host123).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host123 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged123_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host123 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host123).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host123 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged123_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host123 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host123).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host123 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged123_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host123 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host123).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host123 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged123_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host123 = 1558028825643307693305600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host123).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host123 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged123_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host123 = -909887795246215103961600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host123).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host123 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged123_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host123 = 1244161676379105708336000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host123).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host123 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged123_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host123 = 1668045708921842753472000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host123).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host123 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged123_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host123 = 11366294705496043541740800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host123).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host123 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged123_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host123 = 66932103603554066073600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host123).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host123 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged123_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host123 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host123).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host123 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged123_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host123 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host123).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host123 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged123_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host123 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host123).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host123 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged123_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host123 = -9842809605407792935776000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host123).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host123 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged123_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host123 = -930098668094220022732800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host123).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host123 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged123_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host123 = 2961228477138049465957440 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host123).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host123 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged123_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host123 = -509925340226100512651040 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host123).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host123 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged123_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host123 = -553007492319350081019840 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host123).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host123 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged123_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host123 = -58318310882975427255840 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host123).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked124 : score (matrix 8 0x2010713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host124 = matrix 8 0x2010713 :=
    padded_eq 0x2010713 Erdos23Certificate103R1H8Core.padding124 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host124 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags124_4, Erdos23Certificate103R1H8Core.tagsOK124_4, Erdos23Certificate103R1H8Core.tagLabelsOK124_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host124 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags124_5, Erdos23Certificate103R1H8Core.tagsOK124_5, Erdos23Certificate103R1H8Core.tagLabelsOK124_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host124 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags124_6, Erdos23Certificate103R1H8Core.tagsOK124_6, Erdos23Certificate103R1H8Core.tagLabelsOK124_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host124 = -7414296350284800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host124).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host124 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged124_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host124 = -46205042688000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host124).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host124 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged124_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host124 = 452896945536000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host124).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host124 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged124_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host124 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host124).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host124 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged124_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host124 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host124).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host124 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged124_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host124 = 3528314275936724969203200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host124).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host124 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged124_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host124 = -9446642337009345980774400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host124).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host124 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged124_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host124 = -2589679560959080157260800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host124).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host124 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged124_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host124 = 5435662244104442545214400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host124).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host124 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged124_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host124 = -1704557301603700707532800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host124).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host124 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged124_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host124 = -2042364539390341796582400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host124).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host124 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged124_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host124 = 2138910916710789759916800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host124).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host124 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged124_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host124 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host124).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host124 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged124_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host124 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host124).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host124 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged124_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host124 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host124).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host124 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged124_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host124 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host124).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host124 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged124_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host124 = 9461004987477797825702400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host124).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host124 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged124_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host124 = 2074526685054106055827200 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host124).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host124 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged124_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host124 = -205108685727318047672640 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host124).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host124 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged124_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host124 = 299313282518070818038080 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host124).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host124 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged124_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host124 = -58224480324654715920960 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host124).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked125 : score (matrix 8 0x4010713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host125 = matrix 8 0x4010713 :=
    padded_eq 0x4010713 Erdos23Certificate103R1H8Core.padding125 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host125 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags125_4, Erdos23Certificate103R1H8Core.tagsOK125_4, Erdos23Certificate103R1H8Core.tagLabelsOK125_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host125 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags125_5, Erdos23Certificate103R1H8Core.tagsOK125_5, Erdos23Certificate103R1H8Core.tagLabelsOK125_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host125 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags125_6, Erdos23Certificate103R1H8Core.tagsOK125_6, Erdos23Certificate103R1H8Core.tagLabelsOK125_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host125 = -9672844158604800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host125).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host125 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged125_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host125 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host125).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host125 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged125_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host125 = -700312818144000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host125).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host125 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged125_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host125 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host125).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host125 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged125_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host125 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host125).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host125 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged125_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host125 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host125).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host125 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged125_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host125 = -1120821513895421867865600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host125).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host125 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged125_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host125 = -1033144865449234732166400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host125).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host125 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged125_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host125 = -2628865034528517884404800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host125).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host125 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged125_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host125 = 14418781522778281051065600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host125).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host125 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged125_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host125 = -810131531825914840454400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host125).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host125 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged125_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host125 = 4421447667252608387961600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host125).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host125 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged125_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host125 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host125).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host125 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged125_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host125 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host125).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host125 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged125_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host125 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host125).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host125 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged125_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host125 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host125).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host125 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged125_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host125 = -3884690699854493440531200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host125).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host125 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged125_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host125 = 1931823125307467047707840 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host125).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host125 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged125_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host125 = -120771414637805210675040 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host125).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host125 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged125_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host125 = -858694671655683506166720 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host125).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host125 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged125_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host125 = -58224393257514995529120 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host125).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked126 : score (matrix 8 0xc010713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host126 = matrix 8 0xc010713 :=
    padded_eq 0xc010713 Erdos23Certificate103R1H8Core.padding126 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host126 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags126_4, Erdos23Certificate103R1H8Core.tagsOK126_4, Erdos23Certificate103R1H8Core.tagLabelsOK126_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host126 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags126_5, Erdos23Certificate103R1H8Core.tagsOK126_5, Erdos23Certificate103R1H8Core.tagLabelsOK126_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host126 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags126_6, Erdos23Certificate103R1H8Core.tagsOK126_6, Erdos23Certificate103R1H8Core.tagLabelsOK126_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host126 = -9271267051622400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host126).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host126 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged126_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host126 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host126).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host126 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged126_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host126 = -1708525066176000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host126).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host126 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged126_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host126 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host126).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host126 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged126_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host126 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host126).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host126 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged126_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host126 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host126).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host126 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged126_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host126 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host126).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host126 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged126_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host126 = 2337420801168159993792000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host126).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host126 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged126_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host126 = 9550892500768754745724800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host126).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host126 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged126_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host126 = -1824437027353251207052800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host126).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host126 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged126_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host126 = 8269024957708508452224000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host126).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host126 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged126_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host126 = -10010325049876031356569600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host126).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host126 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged126_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host126 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host126).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host126 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged126_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host126 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host126).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host126 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged126_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host126 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host126).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host126 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged126_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host126 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host126).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host126 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged126_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host126 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host126).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host126 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged126_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host126 = 2923158056166038803077120 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host126).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host126 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged126_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host126 = -294143361954241980150720 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host126).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host126 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged126_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host126 = -30020499932026304701440 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host126).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host126 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged126_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host126 = -58221741102488853656640 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host126).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked127 : score (matrix 8 0xc084073) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host127 = matrix 8 0xc084073 :=
    padded_eq 0xc084073 Erdos23Certificate103R1H8Core.padding127 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host127 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags127_4, Erdos23Certificate103R1H8Core.tagsOK127_4, Erdos23Certificate103R1H8Core.tagLabelsOK127_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host127 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags127_5, Erdos23Certificate103R1H8Core.tagsOK127_5, Erdos23Certificate103R1H8Core.tagLabelsOK127_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host127 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags127_6, Erdos23Certificate103R1H8Core.tagsOK127_6, Erdos23Certificate103R1H8Core.tagLabelsOK127_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host127 = -5305820735692800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host127).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host127 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged127_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host127 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host127).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host127 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged127_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host127 = -779593651200000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host127).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host127 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged127_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host127 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host127).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host127 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged127_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host127 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host127).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host127 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged127_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host127 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host127).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host127 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged127_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host127 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host127).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host127 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged127_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host127 = 1043637886570354687756800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host127).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host127 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged127_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host127 = -15598497465443026920153600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host127).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host127 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged127_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host127 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host127).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host127 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged127_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host127 = -47516464688253144192000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host127).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host127 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged127_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host127 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host127).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host127 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged127_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host127 = 24501344686482316707072000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host127).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host127 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged127_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host127 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host127).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host127 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged127_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host127 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host127).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host127 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged127_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host127 = -933578577480020868403200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host127).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host127 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged127_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host127 = -4990795328871922698547200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host127).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host127 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged127_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host127 = 104567768377394940829440 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host127).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host127 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged127_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host127 = 1403825472833340238496640 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host127).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host127 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged127_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host127 = 544156611585982690375680 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host127).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host127 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged127_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host127 = -58269797526634366765440 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host127).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked128 : score (matrix 8 0x40713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host128 = matrix 8 0x40713 :=
    padded_eq 0x40713 Erdos23Certificate103R1H8Core.padding128 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host128 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags128_4, Erdos23Certificate103R1H8Core.tagsOK128_4, Erdos23Certificate103R1H8Core.tagLabelsOK128_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host128 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags128_5, Erdos23Certificate103R1H8Core.tagsOK128_5, Erdos23Certificate103R1H8Core.tagLabelsOK128_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host128 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags128_6, Erdos23Certificate103R1H8Core.tagsOK128_6, Erdos23Certificate103R1H8Core.tagLabelsOK128_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host128 = -12012447582259200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host128).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host128 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged128_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host128 = -4400480256000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host128).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host128 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged128_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host128 = 385138262112000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host128).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host128 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged128_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host128 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host128).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host128 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged128_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host128 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host128).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host128 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged128_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host128 = -2800507489671197280403200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host128).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host128 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged128_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host128 = -4925216335920356118931200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host128).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host128 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged128_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host128 = 14177737825399398927974400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host128).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host128 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged128_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host128 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host128).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host128 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged128_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host128 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host128).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host128 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged128_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host128 = 3040183358424043541740800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host128).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host128 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged128_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host128 = 4186993108308339495064320 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host128).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host128 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged128_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host128 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host128).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host128 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged128_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host128 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host128).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host128 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged128_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host128 = -5022554314873523064499200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host128).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host128 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged128_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host128 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host128).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host128 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged128_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host128 = -460343646368024723596800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host128).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host128 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged128_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host128 = 804032358867722052684480 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host128).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host128 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged128_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host128 = 55015102258843834398240 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host128).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host128 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged128_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host128 = 2518189548378776041182720 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host128).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host128 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged128_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host128 = -58180285599177294385440 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host128).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked129 : score (matrix 8 0x4040713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host129 = matrix 8 0x4040713 :=
    padded_eq 0x4040713 Erdos23Certificate103R1H8Core.padding129 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host129 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags129_4, Erdos23Certificate103R1H8Core.tagsOK129_4, Erdos23Certificate103R1H8Core.tagLabelsOK129_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host129 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags129_5, Erdos23Certificate103R1H8Core.tagsOK129_5, Erdos23Certificate103R1H8Core.tagLabelsOK129_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host129 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags129_6, Erdos23Certificate103R1H8Core.tagsOK129_6, Erdos23Certificate103R1H8Core.tagLabelsOK129_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host129 = -8492357967321600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host129).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host129 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged129_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host129 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host129).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host129 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged129_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host129 = 489524837280000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host129).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host129 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged129_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host129 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host129).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host129 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged129_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host129 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host129).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host129 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged129_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host129 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host129).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host129 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged129_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host129 = -9350155635553996512710400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host129).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host129 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged129_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host129 = -642634055052901363411200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host129).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host129 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged129_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host129 = 9113424724226829124310400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host129).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host129 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged129_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host129 = 1950110608338285328396800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host129).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host129 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged129_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host129 = 3793603250103955290432000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host129).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host129 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged129_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host129 = 611791608828724795964160 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host129).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host129 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged129_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host129 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host129).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host129 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged129_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host129 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host129).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host129 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged129_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host129 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host129).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host129 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged129_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host129 = 1325772564988993060118400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host129).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host129 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged129_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host129 = 1081078744793456427840000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host129).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host129 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged129_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host129 = 1178471508121161689497920 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host129).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host129 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged129_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host129 = -199734819121122378413760 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host129).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host129 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged129_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host129 = -917122305268866852221760 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host129).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host129 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged129_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host129 = -58226935637081390197440 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host129).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked130 : score (matrix 8 0x100713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host130 = matrix 8 0x100713 :=
    padded_eq 0x100713 Erdos23Certificate103R1H8Core.padding130 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host130 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags130_4, Erdos23Certificate103R1H8Core.tagsOK130_4, Erdos23Certificate103R1H8Core.tagLabelsOK130_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host130 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags130_5, Erdos23Certificate103R1H8Core.tagsOK130_5, Erdos23Certificate103R1H8Core.tagLabelsOK130_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host130 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags130_6, Erdos23Certificate103R1H8Core.tagsOK130_6, Erdos23Certificate103R1H8Core.tagLabelsOK130_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host130 = -13381211795212800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host130).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host130 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged130_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host130 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host130).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host130 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged130_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host130 = 371121192384000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host130).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host130 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged130_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host130 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host130).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host130 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged130_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host130 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host130).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host130 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged130_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host130 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host130).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host130 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged130_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host130 = 8977390239355273981728000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host130).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host130 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged130_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host130 = 1934641156620272463417600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host130).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host130 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged130_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host130 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host130).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host130 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged130_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host130 = -1067947855042054838832000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host130).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host130 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged130_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host130 = -541393798821522069772800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host130).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host130 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged130_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host130 = 6002422993813975132619520 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host130).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host130 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged130_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host130 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host130).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host130 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged130_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host130 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host130).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host130 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged130_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host130 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host130).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host130 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged130_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host130 = -4457912917499935243430400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host130).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host130 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged130_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host130 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host130).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host130 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged130_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host130 = 645666323716984944913920 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host130).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host130 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged130_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host130 = 197859485824326857416320 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host130).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host130 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged130_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host130 = 1261174567111755527520000 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host130).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host130 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged130_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host130 = -58190407749723244419840 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host130).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked131 : score (matrix 8 0x4100713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host131 = matrix 8 0x4100713 :=
    padded_eq 0x4100713 Erdos23Certificate103R1H8Core.padding131 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host131 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags131_4, Erdos23Certificate103R1H8Core.tagsOK131_4, Erdos23Certificate103R1H8Core.tagLabelsOK131_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host131 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags131_5, Erdos23Certificate103R1H8Core.tagsOK131_5, Erdos23Certificate103R1H8Core.tagLabelsOK131_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host131 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags131_6, Erdos23Certificate103R1H8Core.tagsOK131_6, Erdos23Certificate103R1H8Core.tagLabelsOK131_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host131 = -9527469987686400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host131).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host131 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged131_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host131 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host131).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host131 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged131_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host131 = -386983590144000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host131).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host131 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged131_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host131 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host131).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host131 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged131_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host131 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host131).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host131 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged131_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host131 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host131).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host131 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged131_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host131 = -26381073659913411861484800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host131).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host131 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged131_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host131 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host131).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host131 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged131_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host131 = 53504080563542796855964800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host131).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host131 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged131_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host131 = -19334471096713435499692800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host131).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host131 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged131_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host131 = -11138948550393705317606400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host131).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host131 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged131_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host131 = 9791250271152775001729280 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host131).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host131 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged131_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host131 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host131).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host131 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged131_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host131 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host131).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host131 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged131_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host131 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host131).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host131 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged131_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host131 = 342741870689208177139200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host131).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host131 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged131_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host131 = 3204516168177248180966400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host131).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host131 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged131_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host131 = 1258808394525947565797760 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host131).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host131 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged131_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host131 = -159202261025080472715840 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host131).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host131 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged131_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host131 = -1231512533037649816654080 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host131).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host131 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged131_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host131 = -58264410825707186556480 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host131).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked132 : score (matrix 8 0x8100713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host132 = matrix 8 0x8100713 :=
    padded_eq 0x8100713 Erdos23Certificate103R1H8Core.padding132 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host132 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags132_4, Erdos23Certificate103R1H8Core.tagsOK132_4, Erdos23Certificate103R1H8Core.tagLabelsOK132_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host132 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags132_5, Erdos23Certificate103R1H8Core.tagsOK132_5, Erdos23Certificate103R1H8Core.tagLabelsOK132_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host132 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags132_6, Erdos23Certificate103R1H8Core.tagsOK132_6, Erdos23Certificate103R1H8Core.tagLabelsOK132_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host132 = -13229554754880000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host132).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host132 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged132_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host132 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host132).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host132 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged132_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host132 = -1412066275008000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host132).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host132 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged132_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host132 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host132).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host132 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged132_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host132 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host132).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host132 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged132_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host132 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host132).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host132 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged132_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host132 = -8980579701826796078092800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host132).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host132 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged132_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host132 = -3800435719719463012166400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host132).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host132 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged132_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host132 = 30407072351310156015504000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host132).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host132 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged132_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host132 = -16201637053628570116185600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host132).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host132 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged132_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host132 = 2603146058556202495411200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host132).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host132 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged132_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host132 = 7611291280252375132619520 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host132).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host132 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged132_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host132 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host132).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host132 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged132_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host132 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host132).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host132 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged132_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host132 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host132).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host132 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged132_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host132 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host132).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host132 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged132_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host132 = 2858214620117153005286400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host132).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host132 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged132_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host132 = 692427370024163559430080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host132).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host132 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged132_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host132 = -220239627534986192904960 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host132).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host132 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged132_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host132 = -385862357511787061121600 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host132).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host132 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged132_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host132 = -58223809849552252220160 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host132).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked133 : score (matrix 8 0x110713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host133 = matrix 8 0x110713 :=
    padded_eq 0x110713 Erdos23Certificate103R1H8Core.padding133 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host133 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags133_4, Erdos23Certificate103R1H8Core.tagsOK133_4, Erdos23Certificate103R1H8Core.tagLabelsOK133_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host133 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags133_5, Erdos23Certificate103R1H8Core.tagsOK133_5, Erdos23Certificate103R1H8Core.tagLabelsOK133_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host133 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags133_6, Erdos23Certificate103R1H8Core.tagsOK133_6, Erdos23Certificate103R1H8Core.tagLabelsOK133_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host133 = -4370966513280000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host133).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host133 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged133_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host133 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host133).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host133 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged133_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host133 = 914542936896000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host133).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host133 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged133_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host133 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host133).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host133 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged133_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host133 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host133).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host133 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged133_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host133 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host133).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host133 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged133_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host133 = -4625917794529769672409600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host133).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host133 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged133_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host133 = 15813645567881889725856000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host133).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host133 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged133_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host133 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host133).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host133 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged133_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host133 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host133).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host133 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged133_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host133 = -4759759232210356493126400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host133).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host133 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged133_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host133 = -1860178759596911980546560 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host133).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host133 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged133_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host133 = -1639946377990066456281600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host133).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host133 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged133_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host133 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host133).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host133 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged133_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host133 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host133).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host133 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged133_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host133 = -752941020764625438873600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host133).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host133 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged133_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host133 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host133).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host133 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged133_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host133 = -100268727280701078190080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host133).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host133 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged133_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host133 = 1474294379958458584992960 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host133).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host133 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged133_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host133 = -150603763584531844185600 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host133).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host133 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged133_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host133 = -58099304500614652764480 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host133).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked134 : score (matrix 8 0x310713) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host134 = matrix 8 0x310713 :=
    padded_eq 0x310713 Erdos23Certificate103R1H8Core.padding134 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host134 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags134_4, Erdos23Certificate103R1H8Core.tagsOK134_4, Erdos23Certificate103R1H8Core.tagLabelsOK134_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host134 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags134_5, Erdos23Certificate103R1H8Core.tagsOK134_5, Erdos23Certificate103R1H8Core.tagLabelsOK134_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host134 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags134_6, Erdos23Certificate103R1H8Core.tagsOK134_6, Erdos23Certificate103R1H8Core.tagLabelsOK134_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host134 = -741799827648000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host134).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host134 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged134_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host134 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host134).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host134 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged134_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host134 = 293737428768000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host134).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host134 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged134_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host134 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host134).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host134 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged134_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host134 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host134).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host134 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged134_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host134 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host134).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host134 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged134_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host134 = 3699741123875145311913600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host134).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host134 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged134_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host134 = -8368732087736670149126400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host134).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host134 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged134_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host134 = -5658897076421456491387200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host134).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host134 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged134_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host134 = 4204421130726815813438400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host134).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host134 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged134_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host134 = -6117252116195846579212800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host134).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host134 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged134_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host134 = 14983116135730073999308800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host134).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host134 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged134_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host134 = 1415894976699415924924800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host134).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host134 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged134_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host134 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host134).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host134 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged134_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host134 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host134).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host134 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged134_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host134 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host134).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host134 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged134_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host134 = -1310856285375281102054400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host134).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host134 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged134_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host134 = -909601924083807242869440 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host134).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host134 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged134_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host134 = 464539088271688031502720 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host134).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host134 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged134_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host134 = -2012556854640356270141760 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host134).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host134 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged134_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host134 = -58246288030278753703680 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host134).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow120 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[120 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked120
  · exact checked121
  · exact checked122
  · exact checked123
  · exact checked124
  · exact checked125
  · exact checked126
  · exact checked127
  · exact checked128
  · exact checked129
  · exact checked130
  · exact checked131
  · exact checked132
  · exact checked133
  · exact checked134
end Erdos23Certificate103R1H8
