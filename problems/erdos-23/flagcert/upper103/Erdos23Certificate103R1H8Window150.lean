import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8CoreTaggedHost150
import Erdos23Certificate103R1H8CoreTaggedHost151
import Erdos23Certificate103R1H8CoreTaggedHost152
import Erdos23Certificate103R1H8CoreTaggedHost153
import Erdos23Certificate103R1H8CoreTaggedHost154
import Erdos23Certificate103R1H8CoreTaggedHost155
import Erdos23Certificate103R1H8CoreTaggedHost156
import Erdos23Certificate103R1H8CoreTaggedHost157
import Erdos23Certificate103R1H8CoreTaggedHost158
import Erdos23Certificate103R1H8CoreTaggedHost159
import Erdos23Certificate103R1H8CoreTaggedHost160
import Erdos23Certificate103R1H8CoreTaggedHost161
import Erdos23Certificate103R1H8CoreTaggedHost162
import Erdos23Certificate103R1H8CoreTaggedHost163
import Erdos23Certificate103R1H8CoreTaggedHost164

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked150 : score (matrix 8 0x8009b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host150 = matrix 8 0x8009b13 :=
    padded_eq 0x8009b13 Erdos23Certificate103R1H8Core.padding150 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host150 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags150_4, Erdos23Certificate103R1H8Core.tagsOK150_4, Erdos23Certificate103R1H8Core.tagLabelsOK150_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host150 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags150_5, Erdos23Certificate103R1H8Core.tagsOK150_5, Erdos23Certificate103R1H8Core.tagLabelsOK150_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host150 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags150_6, Erdos23Certificate103R1H8Core.tagsOK150_6, Erdos23Certificate103R1H8Core.tagLabelsOK150_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host150 = -5616599094950400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host150).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host150 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged150_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host150 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host150).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host150 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged150_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host150 = -1506743625216000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host150).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host150 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged150_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host150 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host150).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host150 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged150_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host150 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host150).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host150 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged150_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host150 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host150).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host150 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged150_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host150 = -1107336545234113973472000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host150).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host150 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged150_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host150 = -127864537100565400627200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host150).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host150 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged150_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host150 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host150).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host150 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged150_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host150 = 5096803479226649237001600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host150).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host150 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged150_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host150 = 1909523506689692388864000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host150).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host150 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged150_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host150 = -393691626505175495155200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host150).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host150 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged150_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host150 = 4226024560014720446976000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host150).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host150 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged150_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host150 = -2372439864515201817523200 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host150).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host150 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged150_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host150 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host150).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host150 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged150_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host150 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host150).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host150 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged150_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host150 = -34814240941025740492800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host150).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host150 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged150_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host150 = -513477799589632558541760 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host150).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host150 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged150_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host150 = 320615532308961465307200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host150).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host150 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged150_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host150 = 61843994725663601592960 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host150).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host150 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged150_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host150 = -58156261086427846070400 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host150).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked151 : score (matrix 8 0xc009b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host151 = matrix 8 0xc009b13 :=
    padded_eq 0xc009b13 Erdos23Certificate103R1H8Core.padding151 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host151 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags151_4, Erdos23Certificate103R1H8Core.tagsOK151_4, Erdos23Certificate103R1H8Core.tagLabelsOK151_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host151 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags151_5, Erdos23Certificate103R1H8Core.tagsOK151_5, Erdos23Certificate103R1H8Core.tagLabelsOK151_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host151 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags151_6, Erdos23Certificate103R1H8Core.tagsOK151_6, Erdos23Certificate103R1H8Core.tagLabelsOK151_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host151 = -5079041575372800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host151).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host151 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged151_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host151 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host151).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host151 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged151_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host151 = -1598702212224000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host151).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host151 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged151_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host151 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host151).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host151 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged151_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host151 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host151).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host151 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged151_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host151 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host151).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host151 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged151_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host151 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host151).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host151 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged151_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host151 = 0 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host151).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host151 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged151_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host151 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host151).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host151 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged151_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host151 = 15585259204829352380428800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host151).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host151 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged151_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host151 = -3596235919292340943257600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host151).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host151 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged151_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host151 = -28653841255340591226501120 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host151).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host151 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged151_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host151 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host151).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host151 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged151_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host151 = 23157109676258172921600000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host151).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host151 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged151_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host151 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host151).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host151 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged151_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host151 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host151).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host151 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged151_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host151 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host151).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host151 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged151_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host151 = -1212253845934703920304640 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host151).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host151 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged151_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host151 = 80156421006910934849280 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host151).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host151 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged151_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host151 = 1259302988949814151312640 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host151).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host151 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged151_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host151 = -58246517120185701872640 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host151).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked152 : score (matrix 8 0x9024873) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host152 = matrix 8 0x9024873 :=
    padded_eq 0x9024873 Erdos23Certificate103R1H8Core.padding152 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host152 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags152_4, Erdos23Certificate103R1H8Core.tagsOK152_4, Erdos23Certificate103R1H8Core.tagLabelsOK152_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host152 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags152_5, Erdos23Certificate103R1H8Core.tagsOK152_5, Erdos23Certificate103R1H8Core.tagLabelsOK152_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host152 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags152_6, Erdos23Certificate103R1H8Core.tagsOK152_6, Erdos23Certificate103R1H8Core.tagLabelsOK152_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host152 = -1684704957696000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host152).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host152 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged152_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host152 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host152).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host152 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged152_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host152 = -1299322752000000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host152).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host152 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged152_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host152 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host152).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host152 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged152_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host152 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host152).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host152 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged152_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host152 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host152).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host152 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged152_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host152 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host152).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host152 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged152_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host152 = -1923945724998448197811200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host152).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host152 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged152_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host152 = -8686220499755385586617600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host152).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host152 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged152_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host152 = -896427114099862631731200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host152).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host152 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged152_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host152 = 2108510907154746011251200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host152).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host152 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged152_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host152 = -6678974524547031977318400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host152).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host152 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged152_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host152 = 17876562703405043291136000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host152).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host152 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged152_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host152 = 0 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host152).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host152 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged152_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host152 = 7206571021537665079603200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host152).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host152 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged152_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host152 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host152).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host152 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged152_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host152 = -5810873508143924147596800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host152).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host152 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged152_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host152 = -86135818189812603644160 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host152).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host152 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged152_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host152 = -717020177524857551126400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host152).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host152 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged152_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host152 = 533647236207798785913600 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host152).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host152 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged152_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host152 = -58333208650069527941760 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host152).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked153 : score (matrix 8 0x11b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host153 = matrix 8 0x11b13 :=
    padded_eq 0x11b13 Erdos23Certificate103R1H8Core.padding153 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host153 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags153_4, Erdos23Certificate103R1H8Core.tagsOK153_4, Erdos23Certificate103R1H8Core.tagLabelsOK153_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host153 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags153_5, Erdos23Certificate103R1H8Core.tagsOK153_5, Erdos23Certificate103R1H8Core.tagLabelsOK153_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host153 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags153_6, Erdos23Certificate103R1H8Core.tagsOK153_6, Erdos23Certificate103R1H8Core.tagLabelsOK153_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host153 = -3674257316121600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host153).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host153 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged153_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host153 = -92410085376000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host153).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host153 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged153_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host153 = 2193932736000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host153).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host153 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged153_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host153 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host153).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host153 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged153_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host153 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host153).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host153 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged153_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host153 = -3046405917111807740812800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host153).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host153 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged153_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host153 = 267759684512857390320000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host153).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host153 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged153_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host153 = 9234838919100035380204800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host153).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host153 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged153_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host153 = 407599466088992761094400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host153).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host153 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged153_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host153 = 125238629802484456560000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host153).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host153 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged153_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host153 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host153).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host153 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged153_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host153 = 674861868197477639435520 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host153).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host153 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged153_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host153 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host153).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host153 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged153_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host153 = -1236587160820148653507200 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host153).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host153 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged153_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host153 = -2123371098168883568152800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host153).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host153 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged153_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host153 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host153).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host153 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged153_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host153 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host153).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host153 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged153_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host153 = -713927386377338592712320 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host153).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host153 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged153_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host153 = -382277572241552186692320 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host153).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host153 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged153_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host153 = 498562697315058554110080 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host153).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host153 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged153_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host153 = -58181338464424560152640 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host153).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked154 : score (matrix 8 0x411b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host154 = matrix 8 0x411b13 :=
    padded_eq 0x411b13 Erdos23Certificate103R1H8Core.padding154 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host154 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags154_4, Erdos23Certificate103R1H8Core.tagsOK154_4, Erdos23Certificate103R1H8Core.tagLabelsOK154_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host154 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags154_5, Erdos23Certificate103R1H8Core.tagsOK154_5, Erdos23Certificate103R1H8Core.tagLabelsOK154_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host154 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags154_6, Erdos23Certificate103R1H8Core.tagsOK154_6, Erdos23Certificate103R1H8Core.tagLabelsOK154_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host154 = 3897051299827200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host154).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host154 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged154_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host154 = -180419690496000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host154).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host154 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged154_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host154 = -821032696800000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host154).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host154 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged154_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host154 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host154).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host154 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged154_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host154 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host154).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host154 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged154_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host154 = 271645424876409798844800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host154).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host154 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged154_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host154 = -12301838836090588837555200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host154).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host154 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged154_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host154 = 9086162831381889192960000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host154).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host154 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged154_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host154 = 24779188265039614886400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host154).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host154 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged154_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host154 = 2070336253030467851404800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host154).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host154 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged154_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host154 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host154).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host154 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged154_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host154 = 4312557066142683179596800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host154).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host154 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged154_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host154 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host154).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host154 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged154_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host154 = -929322574735834364486400 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host154).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host154 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged154_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host154 = -2778425753970582589747200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host154).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host154 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged154_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host154 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host154).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host154 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged154_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host154 = 1967753701507542947481600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host154).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host154 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged154_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host154 = -1477538345804145637415040 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host154).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host154 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged154_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host154 = -1115718938974210822056000 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host154).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host154 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged154_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host154 = -2084275814196849184900800 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host154).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host154 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged154_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host154 = -58286886036978850986240 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host154).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked155 : score (matrix 8 0x811b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host155 = matrix 8 0x811b13 :=
    padded_eq 0x811b13 Erdos23Certificate103R1H8Core.padding155 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host155 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags155_4, Erdos23Certificate103R1H8Core.tagsOK155_4, Erdos23Certificate103R1H8Core.tagLabelsOK155_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host155 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags155_5, Erdos23Certificate103R1H8Core.tagsOK155_5, Erdos23Certificate103R1H8Core.tagLabelsOK155_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host155 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags155_6, Erdos23Certificate103R1H8Core.tagsOK155_6, Erdos23Certificate103R1H8Core.tagLabelsOK155_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host155 = -80192680934400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host155).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host155 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged155_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host155 = -180419690496000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host155).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host155 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged155_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host155 = -264442815936000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host155).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host155 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged155_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host155 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host155).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host155 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged155_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host155 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host155).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host155 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged155_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host155 = -85664078322950698636800 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host155).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host155 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged155_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host155 = -5024040027808907998598400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host155).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host155 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged155_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host155 = 11762963755644849528384000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host155).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host155 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged155_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host155 = 939770563151514666700800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host155).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host155 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged155_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host155 = -2421509580675367591276800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host155).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host155 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged155_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host155 = 1600470883478766530534400 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host155).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host155 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged155_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host155 = 3770749203523605152640000 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host155).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host155 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged155_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host155 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host155).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host155 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged155_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host155 = -2211471652101256564243200 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host155).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host155 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged155_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host155 = 76902633229648244558400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host155).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host155 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged155_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host155 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host155).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host155 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged155_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host155 = -4107691823588927880652800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host155).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host155 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged155_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host155 = -1155715352284772997217920 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host155).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host155 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged155_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host155 = -840079006255956018738240 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host155).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host155 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged155_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host155 = -1837880161758195075648000 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host155).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host155 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged155_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host155 = -58249831134350702194560 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host155).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked156 : score (matrix 8 0x1011b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host156 = matrix 8 0x1011b13 :=
    padded_eq 0x1011b13 Erdos23Certificate103R1H8Core.padding156 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host156 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags156_4, Erdos23Certificate103R1H8Core.tagsOK156_4, Erdos23Certificate103R1H8Core.tagLabelsOK156_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host156 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags156_5, Erdos23Certificate103R1H8Core.tagsOK156_5, Erdos23Certificate103R1H8Core.tagLabelsOK156_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host156 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags156_6, Erdos23Certificate103R1H8Core.tagsOK156_6, Erdos23Certificate103R1H8Core.tagLabelsOK156_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host156 = -1443345865689600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host156).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host156 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged156_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host156 = -90209845248000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host156).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host156 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged156_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host156 = -15426286656000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host156).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host156 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged156_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host156 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host156).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host156 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged156_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host156 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host156).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host156 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged156_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host156 = 2985264315419166815750400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host156).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host156 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged156_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host156 = -14902615255264674745968000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host156).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host156 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged156_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host156 = 3112637323438575442425600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host156).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host156 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged156_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host156 = 5722482769418420699025600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host156).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host156 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged156_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host156 = 1001843284696728307516800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host156).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host156 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged156_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host156 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host156).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host156 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged156_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host156 = 4090589388713945395584000 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host156).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host156 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged156_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host156 = -1853925926191304811609600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host156).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host156 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged156_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host156 = -1649933498221929565776000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host156).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host156 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged156_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host156 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host156).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host156 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged156_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host156 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host156).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host156 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged156_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host156 = 2076005944061617816742400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host156).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host156 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged156_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host156 = 1665379247601053224504320 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host156).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host156 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged156_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host156 = 325138550834726724800160 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host156).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host156 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged156_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host156 = -1082078979025145071010880 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host156).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host156 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged156_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host156 = -58194832112419768015200 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host156).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked157 : score (matrix 8 0x2011b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host157 = matrix 8 0x2011b13 :=
    padded_eq 0x2011b13 Erdos23Certificate103R1H8Core.padding157 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host157 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags157_4, Erdos23Certificate103R1H8Core.tagsOK157_4, Erdos23Certificate103R1H8Core.tagLabelsOK157_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host157 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags157_5, Erdos23Certificate103R1H8Core.tagsOK157_5, Erdos23Certificate103R1H8Core.tagLabelsOK157_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host157 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags157_6, Erdos23Certificate103R1H8Core.tagsOK157_6, Erdos23Certificate103R1H8Core.tagLabelsOK157_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host157 = -771290683545600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host157).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host157 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged157_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host157 = -90209845248000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host157).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host157 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged157_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host157 = 192609280032000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host157).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host157 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged157_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host157 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host157).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host157 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged157_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host157 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host157).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host157 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged157_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host157 = -1028394541692500683449600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host157).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host157 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged157_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host157 = -4973553897556225153910400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host157).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host157 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged157_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host157 = 4337723717897282326627200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host157).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host157 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged157_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host157 = 3739450338159036694920000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host157).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host157 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged157_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host157 = 412658901928482948489600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host157).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host157 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged157_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host157 = -2350407355463400867763200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host157).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host157 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged157_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host157 = 2790562215773894671756800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host157).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host157 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged157_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host157 = -712292913633355422134400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host157).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host157 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged157_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host157 = -861801071956880475830400 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host157).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host157 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged157_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host157 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host157).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host157 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged157_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host157 = -85404703259843492601600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host157).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host157 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged157_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host157 = 634994661147278722732800 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host157).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host157 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged157_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host157 = 333498070238637552319680 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host157).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host157 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged157_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host157 = -760033002489125010603840 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host157).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host157 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged157_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host157 = -866279604549097103167680 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host157).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host157 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged157_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host157 = -58170434217415292615040 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host157).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked158 : score (matrix 8 0x8011b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host158 = matrix 8 0x8011b13 :=
    padded_eq 0x8011b13 Erdos23Certificate103R1H8Core.padding158 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host158 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags158_4, Erdos23Certificate103R1H8Core.tagsOK158_4, Erdos23Certificate103R1H8Core.tagLabelsOK158_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host158 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags158_5, Erdos23Certificate103R1H8Core.tagsOK158_5, Erdos23Certificate103R1H8Core.tagLabelsOK158_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host158 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags158_6, Erdos23Certificate103R1H8Core.tagsOK158_6, Erdos23Certificate103R1H8Core.tagLabelsOK158_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host158 = -1295598937075200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host158).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host158 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged158_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host158 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host158).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host158 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged158_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host158 = -390746642592000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host158).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host158 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged158_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host158 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host158).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host158 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged158_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host158 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host158).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host158 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged158_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host158 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host158).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host158 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged158_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host158 = -22404401929453847794675200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host158).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host158 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged158_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host158 = 3609210950173939909881600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host158).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host158 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged158_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host158 = 284906240056309521196800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host158).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host158 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged158_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host158 = -13799650164541765580476800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host158).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host158 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged158_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host158 = 2604199301567081523993600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host158).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host158 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged158_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host158 = 248509920216042615594240 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host158).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host158 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged158_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host158 = 52055245346391349084800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host158).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host158 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged158_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host158 = 15232943379595851346492800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host158).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host158 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged158_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host158 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host158).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host158 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged158_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host158 = 17271832133544339606940800 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host158).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host158 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged158_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host158 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host158).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host158 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged158_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host158 = -871242305813591341111680 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host158).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host158 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged158_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host158 = 265338200342203880781600 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host158).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host158 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged158_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host158 = -865581747440962855630080 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host158).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host158 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged158_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host158 = -58226356075207817927520 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host158).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked159 : score (matrix 8 0x31b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host159 = matrix 8 0x31b13 :=
    padded_eq 0x31b13 Erdos23Certificate103R1H8Core.padding159 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host159 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags159_4, Erdos23Certificate103R1H8Core.tagsOK159_4, Erdos23Certificate103R1H8Core.tagLabelsOK159_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host159 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags159_5, Erdos23Certificate103R1H8Core.tagsOK159_5, Erdos23Certificate103R1H8Core.tagLabelsOK159_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host159 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags159_6, Erdos23Certificate103R1H8Core.tagsOK159_6, Erdos23Certificate103R1H8Core.tagLabelsOK159_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host159 = 1450184173747200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host159).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host159 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged159_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host159 = -180419690496000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host159).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host159 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged159_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host159 = 160326765504000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host159).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host159 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged159_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host159 = 422348312182496660577120 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host159).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host159 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged159_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host159 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host159).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host159 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged159_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host159 = -396071993607476950771200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host159).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host159 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged159_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host159 = -4596416872850162895033600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host159).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host159 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged159_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host159 = -6572431258837177425523200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host159).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host159 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged159_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host159 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host159).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host159 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged159_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host159 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host159).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host159 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged159_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host159 = 14969791778687048914387200 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host159).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host159 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged159_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host159 = 6414944807850566436794880 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host159).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host159 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged159_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host159 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host159).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host159 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged159_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host159 = -7225811270560372156185600 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host159).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host159 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged159_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host159 = -5880606442522253076686400 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host159).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host159 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged159_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host159 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host159).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host159 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged159_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host159 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host159).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host159 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged159_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host159 = -476866095287408996792640 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host159).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host159 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged159_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host159 = 411906400856435183500800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host159).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host159 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged159_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host159 = 1440820619724941070547200 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host159).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host159 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged159_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host159 = -58300765608163235185440 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host159).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked160 : score (matrix 8 0x231b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host160 = matrix 8 0x231b13 :=
    padded_eq 0x231b13 Erdos23Certificate103R1H8Core.padding160 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host160 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags160_4, Erdos23Certificate103R1H8Core.tagsOK160_4, Erdos23Certificate103R1H8Core.tagLabelsOK160_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host160 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags160_5, Erdos23Certificate103R1H8Core.tagsOK160_5, Erdos23Certificate103R1H8Core.tagLabelsOK160_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host160 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags160_6, Erdos23Certificate103R1H8Core.tagsOK160_6, Erdos23Certificate103R1H8Core.tagLabelsOK160_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host160 = 4553032779648000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host160).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host160 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged160_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host160 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host160).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host160 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged160_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host160 = 337280925312000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host160).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host160 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged160_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host160 = 284401916954712888163680 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host160).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host160 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged160_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host160 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host160).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host160 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged160_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host160 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host160).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host160 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged160_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host160 = -16849414775364669364089600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host160).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host160 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged160_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host160 = 7455610205008854732633600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host160).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host160 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged160_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host160 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host160).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host160 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged160_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host160 = -14337280180032537736166400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host160).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host160 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged160_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host160 = 1872828191808000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host160).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host160 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged160_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host160 = -4353770128941484331339520 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host160).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host160 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged160_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host160 = 5264816325275251308844800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host160).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host160 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged160_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host160 = 8824789955910036345062400 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host160).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host160 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged160_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host160 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host160).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host160 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged160_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host160 = 8184989436867799431552000 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host160).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host160 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged160_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host160 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host160).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host160 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged160_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host160 = -1394203558375119732429120 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host160).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host160 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged160_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host160 = 286266236655131842739520 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host160).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host160 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged160_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host160 = -187694188082218758333120 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host160).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host160 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged160_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host160 = -58346857356243373361760 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host160).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked161 : score (matrix 8 0x431b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host161 = matrix 8 0x431b13 :=
    padded_eq 0x431b13 Erdos23Certificate103R1H8Core.padding161 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host161 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags161_4, Erdos23Certificate103R1H8Core.tagsOK161_4, Erdos23Certificate103R1H8Core.tagLabelsOK161_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host161 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags161_5, Erdos23Certificate103R1H8Core.tagsOK161_5, Erdos23Certificate103R1H8Core.tagLabelsOK161_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host161 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags161_6, Erdos23Certificate103R1H8Core.tagsOK161_6, Erdos23Certificate103R1H8Core.tagLabelsOK161_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host161 = 4004121330662400000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host161).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host161 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged161_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host161 = -268429295616000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host161).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host161 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged161_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host161 = -2398963454208000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host161).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host161 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged161_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host161 = 280721386033732767091200 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host161).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host161 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged161_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host161 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host161).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host161 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged161_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host161 = -30354580655416928505600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host161).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host161 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged161_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host161 = -14227645706603205810364800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host161).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host161 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged161_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host161 = 16195303606137847567200000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host161).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host161 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged161_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host161 = 1112829677224110169459200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host161).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host161 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged161_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host161 = 304080273919453369680000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host161).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host161 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged161_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host161 = 439485004224000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host161).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host161 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged161_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host161 = 2919192730264936240243200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host161).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host161 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged161_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host161 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host161).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host161 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged161_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host161 = -5221583628131631642134400 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host161).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host161 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged161_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host161 = -995585040204578914053600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host161).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host161 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged161_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host161 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host161).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host161 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged161_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host161 = -42879064780800000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host161).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host161 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged161_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host161 = -397739171454000163215360 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host161).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host161 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged161_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host161 = -244251112037713846895520 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host161).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host161 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged161_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host161 = -1486585967043079694707200 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host161).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host161 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged161_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host161 = -58283012267946886202880 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host161).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked162 : score (matrix 8 0xc31b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host162 = matrix 8 0xc31b13 :=
    padded_eq 0xc31b13 Erdos23Certificate103R1H8Core.padding162 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host162 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags162_4, Erdos23Certificate103R1H8Core.tagsOK162_4, Erdos23Certificate103R1H8Core.tagLabelsOK162_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host162 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags162_5, Erdos23Certificate103R1H8Core.tagsOK162_5, Erdos23Certificate103R1H8Core.tagLabelsOK162_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host162 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags162_6, Erdos23Certificate103R1H8Core.tagsOK162_6, Erdos23Certificate103R1H8Core.tagLabelsOK162_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host162 = 3527917864704000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host162).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host162 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged162_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host162 = -356438900736000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host162).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host162 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged162_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host162 = -5433295942080000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host162).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host162 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged162_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host162 = 574055706775732481243520 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host162).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host162 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged162_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host162 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host162).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host162 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged162_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host162 = -280943305450999844313600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host162).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host162 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged162_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host162 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host162).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host162 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged162_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host162 = -3214386616477827729024000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host162).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host162 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged162_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host162 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host162).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host162 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged162_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host162 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host162).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host162 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged162_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host162 = 8903623228416000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host162).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host162 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged162_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host162 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host162).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host162 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged162_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host162 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host162).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host162 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged162_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host162 = -13046646622309540795584000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host162).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host162 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged162_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host162 = -1517530438905026378803200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host162).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host162 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged162_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host162 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host162).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host162 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged162_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host162 = 3371686731417600000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host162).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host162 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged162_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host162 = 3338230349288648149351680 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host162).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host162 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged162_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host162 = 0 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host162).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host162 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged162_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host162 = 4075495125574758327920640 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host162).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host162 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged162_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host162 = -58232819782655789208960 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host162).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked163 : score (matrix 8 0x1031b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host163 = matrix 8 0x1031b13 :=
    padded_eq 0x1031b13 Erdos23Certificate103R1H8Core.padding163 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host163 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags163_4, Erdos23Certificate103R1H8Core.tagsOK163_4, Erdos23Certificate103R1H8Core.tagLabelsOK163_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host163 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags163_5, Erdos23Certificate103R1H8Core.tagsOK163_5, Erdos23Certificate103R1H8Core.tagLabelsOK163_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host163 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags163_6, Erdos23Certificate103R1H8Core.tagsOK163_6, Erdos23Certificate103R1H8Core.tagLabelsOK163_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host163 = 1162679924620800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host163).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host163 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged163_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host163 = -134214647808000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host163).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host163 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged163_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host163 = -511890814656000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host163).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host163 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged163_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host163 = -878243195977503339422880 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host163).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host163 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged163_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host163 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host163).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host163 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged163_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host163 = -715920797971856911017600 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host163).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host163 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged163_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host163 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host163).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host163 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged163_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host163 = 3226652604005179334745600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host163).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host163 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged163_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host163 = -10006808979416709912264000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host163).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host163 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged163_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host163 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host163).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host163 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged163_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host163 = 7316185590385793109273600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host163).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host163 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged163_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host163 = 7643355161178835768320000 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host163).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host163 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged163_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host163 = -1066162889914190713785600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host163).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host163 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged163_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host163 = -7196203914113154340800000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host163).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host163 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged163_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host163 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host163).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host163 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged163_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host163 = -685097960058898558531200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host163).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host163 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged163_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host163 = -594023489516719151251200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host163).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host163 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged163_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host163 = 2018268308164220548319040 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host163).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host163 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged163_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host163 = 36795712615172362134720 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host163).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host163 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged163_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host163 = 326384426804218413864000 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host163).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host163 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged163_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host163 = -58244961658813390415520 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host163).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked164 : score (matrix 8 0x1231b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host164 = matrix 8 0x1231b13 :=
    padded_eq 0x1231b13 Erdos23Certificate103R1H8Core.padding164 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host164 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags164_4, Erdos23Certificate103R1H8Core.tagsOK164_4, Erdos23Certificate103R1H8Core.tagLabelsOK164_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host164 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags164_5, Erdos23Certificate103R1H8Core.tagsOK164_5, Erdos23Certificate103R1H8Core.tagLabelsOK164_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host164 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags164_6, Erdos23Certificate103R1H8Core.tagsOK164_6, Erdos23Certificate103R1H8Core.tagLabelsOK164_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host164 = 2694262974451200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host164).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host164 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged164_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host164 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host164).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host164 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged164_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host164 = -630651381696000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host164).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host164 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged164_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host164 = -1016189591205287111836320 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host164).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host164 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged164_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host164 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host164).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host164 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged164_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host164 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host164).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host164 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged164_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host164 = 3256488294594331273430400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host164).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host164 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged164_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host164 = -2204288155493810216870400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host164).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host164 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged164_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host164 = -4449544219043262057153600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host164).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host164 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged164_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host164 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host164).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host164 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged164_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host164 = -815216103072000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host164).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host164 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged164_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host164 = -7240887628453077872544000 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host164).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host164 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged164_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host164 = 6832828500627295799136000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host164).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host164 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged164_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host164 = 4432146816831225755328000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host164).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host164 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged164_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host164 = 1189280728758347915616000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host164).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host164 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged164_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host164 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host164).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host164 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged164_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host164 = -825504062144447906496000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host164).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host164 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged164_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host164 = -888645857976666518721600 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host164).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host164 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged164_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host164 = -343350426463926690082560 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host164).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host164 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged164_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host164 = -48995181264338918182080 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host164).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host164 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged164_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host164 = -58265291550416548376160 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host164).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow150 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[150 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked150
  · exact checked151
  · exact checked152
  · exact checked153
  · exact checked154
  · exact checked155
  · exact checked156
  · exact checked157
  · exact checked158
  · exact checked159
  · exact checked160
  · exact checked161
  · exact checked162
  · exact checked163
  · exact checked164
end Erdos23Certificate103R1H8
