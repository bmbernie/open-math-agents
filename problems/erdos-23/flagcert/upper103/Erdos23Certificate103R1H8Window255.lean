import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8CoreTaggedHost255
import Erdos23Certificate103R1H8CoreTaggedHost256
import Erdos23Certificate103R1H8CoreTaggedHost257
import Erdos23Certificate103R1H8CoreTaggedHost258
import Erdos23Certificate103R1H8CoreTaggedHost259
import Erdos23Certificate103R1H8CoreTaggedHost260
import Erdos23Certificate103R1H8CoreTaggedHost261
import Erdos23Certificate103R1H8CoreTaggedHost262
import Erdos23Certificate103R1H8CoreTaggedHost263
import Erdos23Certificate103R1H8CoreTaggedHost264
import Erdos23Certificate103R1H8CoreTaggedHost265
import Erdos23Certificate103R1H8CoreTaggedHost266
import Erdos23Certificate103R1H8CoreTaggedHost267
import Erdos23Certificate103R1H8CoreTaggedHost268
import Erdos23Certificate103R1H8CoreTaggedHost269

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked255 : score (matrix 8 0x4084073) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host255 = matrix 8 0x4084073 :=
    padded_eq 0x4084073 Erdos23Certificate103R1H8Core.padding255 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host255 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags255_4, Erdos23Certificate103R1H8Core.tagsOK255_4, Erdos23Certificate103R1H8Core.tagLabelsOK255_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host255 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags255_5, Erdos23Certificate103R1H8Core.tagsOK255_5, Erdos23Certificate103R1H8Core.tagLabelsOK255_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host255 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags255_6, Erdos23Certificate103R1H8Core.tagsOK255_6, Erdos23Certificate103R1H8Core.tagLabelsOK255_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host255 = -5786422006464000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host255).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host255 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged255_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host255 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host255).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host255 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged255_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host255 = 683888819904000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host255).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host255 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged255_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host255 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host255).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host255 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged255_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host255 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host255).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host255 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged255_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host255 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host255).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host255 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged255_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host255 = -1729363574777548531420800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host255).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host255 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged255_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host255 = -5954501587550098692873600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host255).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host255 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged255_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host255 = -8311264626068855532216000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host255).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host255 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged255_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host255 = 9572699953924480971936000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host255).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host255 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged255_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host255 = -5084370908139978068601600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host255).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host255 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged255_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host255 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host255).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host255 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged255_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host255 = 10990807701377209688563200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host255).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host255 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged255_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host255 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host255).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host255 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged255_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host255 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host255).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host255 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged255_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host255 = 4289933490036068031897600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host255).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host255 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged255_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host255 = -2863316445418592789875200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host255).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host255 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged255_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host255 = 550024761235400240813760 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host255).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host255 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged255_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host255 = 3641134868388829233426240 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host255).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host255 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged255_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host255 = -57488783858076901695360 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host255).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host255 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged255_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host255 = -58238337411162350045760 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host255).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked256 : score (matrix 8 0x104073) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host256 = matrix 8 0x104073 :=
    padded_eq 0x104073 Erdos23Certificate103R1H8Core.padding256 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host256 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags256_4, Erdos23Certificate103R1H8Core.tagsOK256_4, Erdos23Certificate103R1H8Core.tagLabelsOK256_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host256 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags256_5, Erdos23Certificate103R1H8Core.tagsOK256_5, Erdos23Certificate103R1H8Core.tagLabelsOK256_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host256 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags256_6, Erdos23Certificate103R1H8Core.tagsOK256_6, Erdos23Certificate103R1H8Core.tagLabelsOK256_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host256 = -10215113799052800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host256).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host256 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged256_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host256 = 371840581632000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host256).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host256 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged256_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host256 = 1779455432064000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host256).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host256 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged256_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host256 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host256).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host256 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged256_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host256 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host256).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host256 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged256_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host256 = -2043438310178854075008000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host256).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host256 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged256_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host256 = -10188107668379513426716800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host256).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host256 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged256_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host256 = 1736508078724456694102400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host256).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host256 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged256_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host256 = -4995358353400983605409600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host256).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host256 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged256_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host256 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host256).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host256 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged256_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host256 = 6298585163686355172192000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host256).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host256 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged256_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host256 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host256).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host256 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged256_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host256 = 6860521826868855330777600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host256).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host256 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged256_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host256 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host256).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host256 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged256_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host256 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host256).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host256 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged256_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host256 = 3762881576956255111372800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host256).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host256 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged256_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host256 = 1177685696562757636320000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host256).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host256 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged256_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host256 = 219848334418209062213760 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host256).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host256 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged256_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host256 = 2804584017335166804018240 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host256).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host256 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged256_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host256 = 681216122010363406608960 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host256).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host256 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged256_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host256 = -1748891300753731889528640 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host256).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked257 : score (matrix 8 0x4104073) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host257 = matrix 8 0x4104073 :=
    padded_eq 0x4104073 Erdos23Certificate103R1H8Core.padding257 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host257 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags257_4, Erdos23Certificate103R1H8Core.tagsOK257_4, Erdos23Certificate103R1H8Core.tagLabelsOK257_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host257 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags257_5, Erdos23Certificate103R1H8Core.tagsOK257_5, Erdos23Certificate103R1H8Core.tagLabelsOK257_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host257 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags257_6, Erdos23Certificate103R1H8Core.tagsOK257_6, Erdos23Certificate103R1H8Core.tagLabelsOK257_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host257 = -7084584794419200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host257).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host257 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged257_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host257 = 327835779072000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host257).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host257 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged257_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host257 = 2208848678400000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host257).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host257 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged257_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host257 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host257).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host257 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged257_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host257 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host257).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host257 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged257_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host257 = -1191674124989792198515200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host257).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host257 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged257_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host257 = -10406830473643682938348800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host257).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host257 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged257_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host257 = 3905976873088164358195200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host257).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host257 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged257_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host257 = -5156578233883117581292800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host257).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host257 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged257_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host257 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host257).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host257 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged257_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host257 = 7585208822722198051929600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host257).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host257 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged257_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host257 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host257).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host257 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged257_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host257 = 13537057549814290779840000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host257).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host257 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged257_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host257 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host257).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host257 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged257_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host257 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host257).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host257 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged257_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host257 = 4408318966510937521382400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host257).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host257 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged257_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host257 = -8402822643437824758912000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host257).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host257 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged257_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host257 = 232330886043716296043520 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host257).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host257 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged257_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host257 = -143213434926450748323840 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host257).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host257 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged257_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host257 = 121926281880912677244480 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host257).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host257 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged257_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host257 = -58199867767848540757440 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host257).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked258 : score (matrix 8 0x8104073) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host258 = matrix 8 0x8104073 :=
    padded_eq 0x8104073 Erdos23Certificate103R1H8Core.padding258 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host258 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags258_4, Erdos23Certificate103R1H8Core.tagsOK258_4, Erdos23Certificate103R1H8Core.tagLabelsOK258_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host258 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags258_5, Erdos23Certificate103R1H8Core.tagsOK258_5, Erdos23Certificate103R1H8Core.tagLabelsOK258_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host258 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags258_6, Erdos23Certificate103R1H8Core.tagsOK258_6, Erdos23Certificate103R1H8Core.tagLabelsOK258_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host258 = -9343132602739200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host258).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host258 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged258_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host258 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host258).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host258 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged258_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host258 = 651940181280000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host258).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host258 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged258_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host258 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host258).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host258 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged258_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host258 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host258).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host258 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged258_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host258 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host258).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host258 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged258_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host258 = -22855519495372315185417600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host258).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host258 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged258_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host258 = 3978078333581093168188800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host258).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host258 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged258_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host258 = 2052292602384255335601600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host258).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host258 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged258_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host258 = 3911049662184465675436800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host258).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host258 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged258_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host258 = -786524680818231464736000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host258).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host258 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged258_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host258 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host258).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host258 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged258_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host258 = 17823879968478202035302400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host258).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host258 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged258_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host258 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host258).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host258 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged258_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host258 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host258).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host258 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged258_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host258 = -3320686091100361263552000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host258).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host258 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged258_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host258 = 2930253775379159104512000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host258).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host258 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged258_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host258 = 3403007984293072686720 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host258).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host258 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged258_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host258 = -231034051240580423187360 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host258).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host258 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged258_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host258 = -399311976102029350462080 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host258).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host258 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged258_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host258 = -5585311366101249295626720 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host258).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked259 : score (matrix 8 0x4873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host259 = matrix 8 0x4873 :=
    padded_eq 0x4873 Erdos23Certificate103R1H8Core.padding259 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host259 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags259_4, Erdos23Certificate103R1H8Core.tagsOK259_4, Erdos23Certificate103R1H8Core.tagLabelsOK259_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host259 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags259_5, Erdos23Certificate103R1H8Core.tagsOK259_5, Erdos23Certificate103R1H8Core.tagLabelsOK259_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host259 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags259_6, Erdos23Certificate103R1H8Core.tagsOK259_6, Erdos23Certificate103R1H8Core.tagLabelsOK259_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host259 = -6114185908992000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host259).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host259 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged259_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host259 = 743681163264000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host259).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host259 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged259_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host259 = -49535969472000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host259).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host259 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged259_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host259 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host259).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host259 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged259_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host259 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host259).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host259 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged259_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host259 = -3159690577860650866483200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host259).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host259 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged259_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host259 = 21884525273794097568499200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host259).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host259 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged259_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host259 = -40990942564856955996940800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host259).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host259 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged259_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host259 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host259).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host259 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged259_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host259 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host259).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host259 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged259_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host259 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host259).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host259 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged259_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host259 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host259).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host259 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged259_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host259 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host259).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host259 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged259_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host259 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host259).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host259 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged259_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host259 = -970317382150884956947200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host259).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host259 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged259_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host259 = 26540025305321301035011200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host259).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host259 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged259_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host259 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host259).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host259 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged259_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host259 = 1015093550269595940126720 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host259).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host259 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged259_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host259 = 57793773704070480755520 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host259).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host259 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged259_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host259 = 985409247141208629354240 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host259).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host259 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged259_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host259 = -58144089838218166624320 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host259).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked260 : score (matrix 8 0x8004873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host260 = matrix 8 0x8004873 :=
    padded_eq 0x8004873 Erdos23Certificate103R1H8Core.padding260 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host260 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags260_4, Erdos23Certificate103R1H8Core.tagsOK260_4, Erdos23Certificate103R1H8Core.tagLabelsOK260_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host260 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags260_5, Erdos23Certificate103R1H8Core.tagsOK260_5, Erdos23Certificate103R1H8Core.tagLabelsOK260_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host260 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags260_6, Erdos23Certificate103R1H8Core.tagsOK260_6, Erdos23Certificate103R1H8Core.tagLabelsOK260_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host260 = -5791417336166400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host260).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host260 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged260_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host260 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host260).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host260 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged260_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host260 = -756590731200000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host260).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host260 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged260_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host260 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host260).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host260 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged260_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host260 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host260).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host260 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged260_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host260 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host260).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host260 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged260_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host260 = -97352265529158957273600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host260).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host260 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged260_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host260 = -29654226403023335826931200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host260).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host260 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged260_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host260 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host260).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host260 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged260_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host260 = -32524639269052466428761600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host260).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host260 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged260_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host260 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host260).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host260 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged260_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host260 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host260).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host260 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged260_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host260 = -6686805052077228149299200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host260).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host260 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged260_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host260 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host260).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host260 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged260_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host260 = 6802063931833115043052800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host260).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host260 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged260_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host260 = 98624732093310369254400 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host260).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host260 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged260_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host260 = 6850814880086800017561600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host260).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host260 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged260_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host260 = 0 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host260).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host260 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged260_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host260 = -388421235154357051001280 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host260).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host260 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged260_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host260 = 5692915782349075480320 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host260).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host260 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged260_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host260 = -62142255832407371907917760 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host260).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked261 : score (matrix 8 0xc873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host261 = matrix 8 0xc873 :=
    padded_eq 0xc873 Erdos23Certificate103R1H8Core.padding261 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host261 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags261_4, Erdos23Certificate103R1H8Core.tagsOK261_4, Erdos23Certificate103R1H8Core.tagLabelsOK261_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host261 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags261_5, Erdos23Certificate103R1H8Core.tagsOK261_5, Erdos23Certificate103R1H8Core.tagLabelsOK261_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host261 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags261_6, Erdos23Certificate103R1H8Core.tagsOK261_6, Erdos23Certificate103R1H8Core.tagLabelsOK261_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host261 = 52368723187200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host261).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host261 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged261_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host261 = 327835779072000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host261).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host261 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged261_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host261 = 752354555040000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host261).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host261 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged261_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host261 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host261).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host261 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged261_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host261 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host261).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host261 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged261_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host261 = -90336660595339931366400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host261).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host261 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged261_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host261 = 15533995955395469581152000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host261).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host261 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged261_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host261 = -6347600610309897727824000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host261).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host261 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged261_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host261 = 1188987843023788513363200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host261).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host261 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged261_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host261 = 230301064623010773945600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host261).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host261 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged261_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host261 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host261).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host261 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged261_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host261 = -3223304034581845198713600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host261).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host261 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged261_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host261 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host261).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host261 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged261_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host261 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host261).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host261 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged261_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host261 = -1579358467934591919062400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host261).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host261 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged261_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host261 = -6675434224608178400644800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host261).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host261 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged261_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host261 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host261).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host261 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged261_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host261 = 122624165811075140878080 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host261).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host261 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged261_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host261 = -702749332449584848946880 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host261).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host261 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged261_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host261 = 352079574358131099584640 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host261).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host261 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged261_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host261 = -58235669968762917634560 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host261).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked262 : score (matrix 8 0x20c873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host262 = matrix 8 0x20c873 :=
    padded_eq 0x20c873 Erdos23Certificate103R1H8Core.padding262 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host262 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags262_4, Erdos23Certificate103R1H8Core.tagsOK262_4, Erdos23Certificate103R1H8Core.tagLabelsOK262_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host262 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags262_5, Erdos23Certificate103R1H8Core.tagsOK262_5, Erdos23Certificate103R1H8Core.tagLabelsOK262_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host262 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags262_6, Erdos23Certificate103R1H8Core.tagsOK262_6, Erdos23Certificate103R1H8Core.tagLabelsOK262_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host262 = 6094018196352000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host262).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host262 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged262_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host262 = 283830976512000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host262).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host262 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged262_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host262 = 1171242250848000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host262).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host262 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged262_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host262 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host262).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host262 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged262_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host262 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host262).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host262 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged262_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host262 = -1274513738567477722675200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host262).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host262 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged262_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host262 = 8298744457760050467340800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host262).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host262 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged262_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host262 = -8990609449032826304256000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host262).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host262 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged262_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host262 = 35326606675370522054400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host262).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host262 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged262_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host262 = 2535368485221784809158400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host262).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host262 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged262_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host262 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host262).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host262 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged262_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host262 = 84132166530804347404800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host262).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host262 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged262_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host262 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host262).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host262 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged262_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host262 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host262).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host262 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged262_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host262 = 301544760009955933555200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host262).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host262 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged262_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host262 = -5145450007806029163988800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host262).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host262 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged262_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host262 = -939987538444800000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host262).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host262 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged262_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host262 = 60605657137925476070400 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host262).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host262 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged262_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host262 = -1419477478586805357737280 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host262).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host262 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged262_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host262 = -1153003115158551754515840 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host262).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host262 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged262_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host262 = -58227770548598747589120 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host262).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked263 : score (matrix 8 0x40c873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host263 = matrix 8 0x40c873 :=
    padded_eq 0x40c873 Erdos23Certificate103R1H8Core.padding263 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host263 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags263_4, Erdos23Certificate103R1H8Core.tagsOK263_4, Erdos23Certificate103R1H8Core.tagLabelsOK263_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host263 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags263_5, Erdos23Certificate103R1H8Core.tagsOK263_5, Erdos23Certificate103R1H8Core.tagLabelsOK263_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host263 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags263_6, Erdos23Certificate103R1H8Core.tagsOK263_6, Erdos23Certificate103R1H8Core.tagLabelsOK263_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host263 = 4068742183603200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host263).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host263 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged263_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host263 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host263).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host263 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged263_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host263 = 1435484512512000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host263).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host263 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged263_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host263 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host263).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host263 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged263_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host263 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host263).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host263 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged263_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host263 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host263).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host263 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged263_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host263 = -3557164589141386423564800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host263).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host263 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged263_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host263 = -1145519383288343635756800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host263).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host263 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged263_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host263 = 4693167295054770511180800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host263).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host263 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged263_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host263 = -4573281402785978452108800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host263).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host263 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged263_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host263 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host263).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host263 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged263_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host263 = -1863556299066838185561600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host263).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host263 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged263_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host263 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host263).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host263 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged263_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host263 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host263).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host263 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged263_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host263 = -3063776139808491721766400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host263).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host263 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged263_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host263 = 6907722452290093321209600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host263).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host263 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged263_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host263 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host263).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host263 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged263_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host263 = -859106263610438834363520 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host263).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host263 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged263_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host263 = 671187356971539409984320 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host263).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host263 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged263_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host263 = -2772197179059724958459520 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host263).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host263 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged263_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host263 = -58297456329598969206720 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host263).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked264 : score (matrix 8 0x80c873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host264 = matrix 8 0x80c873 :=
    padded_eq 0x80c873 Erdos23Certificate103R1H8Core.padding264 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host264 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags264_4, Erdos23Certificate103R1H8Core.tagsOK264_4, Erdos23Certificate103R1H8Core.tagLabelsOK264_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host264 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags264_5, Erdos23Certificate103R1H8Core.tagsOK264_5, Erdos23Certificate103R1H8Core.tagLabelsOK264_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host264 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags264_6, Erdos23Certificate103R1H8Core.tagsOK264_6, Erdos23Certificate103R1H8Core.tagLabelsOK264_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host264 = 2460788233344000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host264).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host264 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged264_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host264 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host264).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host264 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged264_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host264 = 484626870144000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host264).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host264 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged264_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host264 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host264).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host264 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged264_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host264 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host264).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host264 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged264_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host264 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host264).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host264 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged264_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host264 = -14099204193465659943484800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host264).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host264 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged264_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host264 = 10139450565863982313785600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host264).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host264 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged264_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host264 = -3381679983804240343219200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host264).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host264 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged264_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host264 = 12458029089451995895219200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host264).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host264 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged264_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host264 = -2277563212574665542172800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host264).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host264 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged264_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host264 = -1176896190711205047628800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host264).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host264 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged264_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host264 = -250952049273407813596800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host264).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host264 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged264_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host264 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host264).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host264 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged264_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host264 = -1875600717183274324780800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host264).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host264 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged264_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host264 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host264).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host264 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged264_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host264 = 190983328360626827894400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host264).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host264 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged264_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host264 = -525887246321001506559360 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host264).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host264 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged264_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host264 = -138379845100732208454240 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host264).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host264 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged264_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host264 = -2065994807609950238359680 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host264).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host264 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged264_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host264 = -58280158879531931357280 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host264).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked265 : score (matrix 8 0x100c873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host265 = matrix 8 0x100c873 :=
    padded_eq 0x100c873 Erdos23Certificate103R1H8Core.padding265 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host265 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags265_4, Erdos23Certificate103R1H8Core.tagsOK265_4, Erdos23Certificate103R1H8Core.tagLabelsOK265_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host265 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags265_5, Erdos23Certificate103R1H8Core.tagsOK265_5, Erdos23Certificate103R1H8Core.tagLabelsOK265_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host265 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags265_6, Erdos23Certificate103R1H8Core.tagsOK265_6, Erdos23Certificate103R1H8Core.tagLabelsOK265_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host265 = 508820265331200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host265).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host265 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged265_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host265 = 283830976512000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host265).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host265 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged265_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host265 = 144649430784000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host265).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host265 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged265_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host265 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host265).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host265 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged265_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host265 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host265).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host265 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged265_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host265 = -788523297262817763254400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host265).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host265 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged265_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host265 = 5843021890555380870316800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host265).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host265 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged265_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host265 = 1701574587105084828864000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host265).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host265 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged265_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host265 = -69607487838440104704000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host265).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host265 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged265_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host265 = -10997327669917302587188800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host265).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host265 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged265_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host265 = 3234612655457157487824000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host265).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host265 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged265_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host265 = -1825228003235714792179200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host265).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host265 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged265_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host265 = 2978355826161471677184000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host265).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host265 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged265_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host265 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host265).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host265 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged265_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host265 = -753874556283459832262400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host265).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host265 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged265_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host265 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host265).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host265 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged265_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host265 = 621107767197030834633600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host265).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host265 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged265_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host265 = -166282174186775572449600 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host265).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host265 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged265_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host265 = -635924738066543538423840 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host265).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host265 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged265_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host265 = -137520420292728535179840 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host265).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host265 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged265_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host265 = -58314947980457026819680 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host265).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked266 : score (matrix 8 0x800c873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host266 = matrix 8 0x800c873 :=
    padded_eq 0x800c873 Erdos23Certificate103R1H8Core.padding266 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host266 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags266_4, Erdos23Certificate103R1H8Core.tagsOK266_4, Erdos23Certificate103R1H8Core.tagLabelsOK266_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host266 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags266_5, Erdos23Certificate103R1H8Core.tagsOK266_5, Erdos23Certificate103R1H8Core.tagLabelsOK266_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host266 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags266_6, Erdos23Certificate103R1H8Core.tagsOK266_6, Erdos23Certificate103R1H8Core.tagLabelsOK266_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host266 = 990391016908800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host266).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host266 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged266_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host266 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host266).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host266 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged266_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host266 = 485295904224000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host266).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host266 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged266_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host266 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host266).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host266 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged266_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host266 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host266).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host266 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged266_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host266 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host266).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host266 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged266_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host266 = 1660744428737569639833600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host266).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host266 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged266_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host266 = -7538274338143220179286400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host266).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host266 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged266_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host266 = 1018627191582585422803200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host266).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host266 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged266_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host266 = -3659494854055779537321600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host266).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host266 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged266_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host266 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host266).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host266 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged266_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host266 = -2399502912203163918355200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host266).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host266 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged266_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host266 = 7416722186424626930092800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host266).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host266 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged266_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host266 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host266).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host266 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged266_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host266 = 6193022846049408080937600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host266).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host266 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged266_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host266 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host266).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host266 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged266_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host266 = -3640989435291747256416000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host266).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host266 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged266_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host266 = -430295083390214938625280 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host266).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host266 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged266_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host266 = -42953040041266140868800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host266).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host266 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged266_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host266 = -111449165511982669677120 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host266).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host266 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged266_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host266 = -58155254710384566883200 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host266).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked267 : score (matrix 8 0x840c873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host267 = matrix 8 0x840c873 :=
    padded_eq 0x840c873 Erdos23Certificate103R1H8Core.padding267 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host267 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags267_4, Erdos23Certificate103R1H8Core.tagsOK267_4, Erdos23Certificate103R1H8Core.tagLabelsOK267_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host267 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags267_5, Erdos23Certificate103R1H8Core.tagsOK267_5, Erdos23Certificate103R1H8Core.tagLabelsOK267_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host267 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags267_6, Erdos23Certificate103R1H8Core.tagsOK267_6, Erdos23Certificate103R1H8Core.tagLabelsOK267_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host267 = 5386809312460800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host267).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host267 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged267_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host267 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host267).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host267 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged267_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host267 = 1938175198848000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host267).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host267 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged267_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host267 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host267).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host267 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged267_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host267 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host267).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host267 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged267_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host267 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host267).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host267 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged267_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host267 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host267).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host267 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged267_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host267 = -5891880471692991622675200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host267).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host267 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged267_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host267 = 10705814859118043581401600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host267).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host267 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged267_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host267 = -24594190555251878778240000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host267).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host267 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged267_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host267 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host267).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host267 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged267_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host267 = -12662993260495807002662400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host267).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host267 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged267_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host267 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host267).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host267 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged267_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host267 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host267).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host267 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged267_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host267 = 14125815522526524834700800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host267).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host267 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged267_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host267 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host267).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host267 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged267_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host267 = 9920074349991451137062400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host267).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host267 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged267_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host267 = 1639491930971842238092800 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host267).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host267 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged267_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host267 = -733305768411135062629440 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host267).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host267 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged267_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host267 = 107996114850702186113280 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host267).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host267 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged267_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host267 = -58192767084448488836160 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host267).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked268 : score (matrix 8 0x24873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host268 = matrix 8 0x24873 :=
    padded_eq 0x24873 Erdos23Certificate103R1H8Core.padding268 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host268 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags268_4, Erdos23Certificate103R1H8Core.tagsOK268_4, Erdos23Certificate103R1H8Core.tagLabelsOK268_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host268 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags268_5, Erdos23Certificate103R1H8Core.tagsOK268_5, Erdos23Certificate103R1H8Core.tagLabelsOK268_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host268 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags268_6, Erdos23Certificate103R1H8Core.tagsOK268_6, Erdos23Certificate103R1H8Core.tagLabelsOK268_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host268 = -1563614925235200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host268).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host268 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged268_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host268 = 327835779072000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host268).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host268 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged268_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host268 = 471876685152000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host268).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host268 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged268_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host268 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host268).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host268 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged268_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host268 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host268).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host268 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged268_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host268 = -1507070350814076222355200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host268).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host268 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged268_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host268 = 18310846564988757312912000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host268).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host268 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged268_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host268 = -10915904872808370771638400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host268).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host268 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged268_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host268 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host268).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host268 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged268_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host268 = 113391293260997979878400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host268).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host268 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged268_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host268 = -1975132672766665542172800 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host268).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host268 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged268_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host268 = -2877094376233098489561600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host268).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host268 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged268_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host268 = -678548134319937595948800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host268).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host268 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged268_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host268 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host268).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host268 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged268_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host268 = -1384919298905517614390400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host268).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host268 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged268_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host268 = 541956726683670515788800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host268).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host268 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged268_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host268 = -219172298292082249142400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host268).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host268 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged268_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host268 = 80059920072818154414720 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host268).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host268 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged268_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host268 = 898287074264752077622560 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host268).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host268 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged268_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host268 = 318961108858613768272320 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host268).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host268 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged268_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host268 = -58241777021338676320800 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host268).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked269 : score (matrix 8 0x824873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host269 = matrix 8 0x824873 :=
    padded_eq 0x824873 Erdos23Certificate103R1H8Core.padding269 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host269 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags269_4, Erdos23Certificate103R1H8Core.tagsOK269_4, Erdos23Certificate103R1H8Core.tagLabelsOK269_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host269 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags269_5, Erdos23Certificate103R1H8Core.tagsOK269_5, Erdos23Certificate103R1H8Core.tagLabelsOK269_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host269 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags269_6, Erdos23Certificate103R1H8Core.tagsOK269_6, Erdos23Certificate103R1H8Core.tagLabelsOK269_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host269 = 1151642432217600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host269).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host269 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged269_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host269 = 283830976512000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host269).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host269 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged269_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host269 = -51013735968000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host269).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host269 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged269_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host269 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host269).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host269 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged269_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host269 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host269).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host269 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged269_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host269 = -1255284261075879206774400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host269).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host269 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged269_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host269 = -845974571547104454355200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host269).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host269 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged269_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host269 = -1449455193651170782425600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host269).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host269 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged269_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host269 = -6523672412090939556355200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host269).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host269 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged269_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host269 = -575159366499234825427200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host269).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host269 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged269_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host269 = 4072452372058789346400000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host269).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host269 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged269_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host269 = -5174586706390227890380800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host269).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host269 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged269_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host269 = 1992567807911085991603200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host269).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host269 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged269_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host269 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host269).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host269 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged269_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host269 = 1865926137622611657139200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host269).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host269 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged269_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host269 = 4709888324870675059209600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host269).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host269 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged269_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host269 = 1945811623929059540332800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host269).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host269 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged269_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host269 = -677400874935039497311680 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host269).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host269 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged269_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host269 = 1463706890264325078539520 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host269).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host269 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged269_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host269 = -991485042355764436184640 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host269).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host269 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged269_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host269 = -58205599127213975990400 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host269).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow255 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[255 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked255
  · exact checked256
  · exact checked257
  · exact checked258
  · exact checked259
  · exact checked260
  · exact checked261
  · exact checked262
  · exact checked263
  · exact checked264
  · exact checked265
  · exact checked266
  · exact checked267
  · exact checked268
  · exact checked269
end Erdos23Certificate103R1H8
