import Erdos23Certificate103R1H8TaggedBridge
import Erdos23Certificate103R1H8CoreTaggedHost165
import Erdos23Certificate103R1H8CoreTaggedHost166
import Erdos23Certificate103R1H8CoreTaggedHost167
import Erdos23Certificate103R1H8CoreTaggedHost168
import Erdos23Certificate103R1H8CoreTaggedHost169
import Erdos23Certificate103R1H8CoreTaggedHost170
import Erdos23Certificate103R1H8CoreTaggedHost171
import Erdos23Certificate103R1H8CoreTaggedHost172
import Erdos23Certificate103R1H8CoreTaggedHost173
import Erdos23Certificate103R1H8CoreTaggedHost174
import Erdos23Certificate103R1H8CoreTaggedHost175
import Erdos23Certificate103R1H8CoreTaggedHost176
import Erdos23Certificate103R1H8CoreTaggedHost177
import Erdos23Certificate103R1H8CoreTaggedHost178
import Erdos23Certificate103R1H8CoreTaggedHost179

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem checked165 : score (matrix 8 0x1831b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host165 = matrix 8 0x1831b13 :=
    padded_eq 0x1831b13 Erdos23Certificate103R1H8Core.padding165 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host165 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags165_4, Erdos23Certificate103R1H8Core.tagsOK165_4, Erdos23Certificate103R1H8Core.tagLabelsOK165_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host165 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags165_5, Erdos23Certificate103R1H8Core.tagsOK165_5, Erdos23Certificate103R1H8Core.tagLabelsOK165_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host165 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags165_6, Erdos23Certificate103R1H8Core.tagsOK165_6, Erdos23Certificate103R1H8Core.tagLabelsOK165_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host165 = 2484273523276800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host165).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host165 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged165_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host165 = -178219450368000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host165).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host165 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged165_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host165 = -3259977565248000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host165).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host165 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged165_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host165 = -1019870122126267232908800 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host165).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host165 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged165_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host165 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host165).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host165 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged165_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host165 = -3891376883786811671635200 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host165).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host165 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged165_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host165 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host165).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host165 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged165_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host165 = 7174889304941514432384000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host165).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host165 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged165_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host165 = -689680555293524237424000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host165).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host165 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged165_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host165 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host165).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host165 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged165_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host165 = -2072020483008000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host165).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host165 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged165_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host165 = 0 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host165).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host165 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged165_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host165 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host165).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host165 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged165_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host165 = -3971320467133748216371200 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host165).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host165 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged165_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host165 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host165).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host165 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged165_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host165 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host165).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host165 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged165_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host165 = 3372865271078400000000000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host165).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host165 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged165_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host165 = 2252089270789895503882560 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host165).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host165 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged165_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host165 = -1025100957898438872667200 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host165).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host165 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged165_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host165 = 765197810133809321400960 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host165).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host165 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged165_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host165 = -58251304642370973338880 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host165).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked166 : score (matrix 8 0x4231b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host166 = matrix 8 0x4231b13 :=
    padded_eq 0x4231b13 Erdos23Certificate103R1H8Core.padding166 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host166 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags166_4, Erdos23Certificate103R1H8Core.tagsOK166_4, Erdos23Certificate103R1H8Core.tagLabelsOK166_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host166 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags166_5, Erdos23Certificate103R1H8Core.tagsOK166_5, Erdos23Certificate103R1H8Core.tagLabelsOK166_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host166 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags166_6, Erdos23Certificate103R1H8Core.tagsOK166_6, Erdos23Certificate103R1H8Core.tagLabelsOK166_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host166 = 4329390042777600000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host166).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host166 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged166_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host166 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host166).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host166 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged166_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host166 = -76288530048000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host166).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host166 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged166_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host166 = 270374306109105170400480 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host166).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host166 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged166_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host166 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host166).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host166 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged166_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host166 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host166).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host166 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged166_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host166 = 3900360960764402851468800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host166).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host166 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged166_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host166 = -2947368337482779021203200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host166).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host166 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged166_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host166 = -1333240358042326740364800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host166).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host166 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged166_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host166 = -22715530224349453500556800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host166).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host166 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged166_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host166 = 1554541180416000000000000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host166).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host166 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged166_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host166 = 20240687620294975792465920 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host166).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host166 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged166_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host166 = 2284792285351802533228800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host166).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host166 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged166_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host166 = -8791290693095233588848000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host166).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host166 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged166_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host166 = 1089061170318519727104000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host166).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host166 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged166_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host166 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host166).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host166 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged166_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host166 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host166).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host166 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged166_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host166 = -237576328714734863790720 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host166).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host166 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged166_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host166 = -333983255138272102863360 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host166).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host166 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged166_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host166 = 2707798816343730191092800 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host166).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host166 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged166_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host166 = -58271344494663551866080 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host166).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked167 : score (matrix 8 0x41b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host167 = matrix 8 0x41b13 :=
    padded_eq 0x41b13 Erdos23Certificate103R1H8Core.padding167 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host167 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags167_4, Erdos23Certificate103R1H8Core.tagsOK167_4, Erdos23Certificate103R1H8Core.tagLabelsOK167_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host167 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags167_5, Erdos23Certificate103R1H8Core.tagsOK167_5, Erdos23Certificate103R1H8Core.tagLabelsOK167_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host167 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags167_6, Erdos23Certificate103R1H8Core.tagsOK167_6, Erdos23Certificate103R1H8Core.tagLabelsOK167_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host167 = -4881816026035200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host167).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host167 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged167_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host167 = -46205042688000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host167).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host167 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged167_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host167 = 305316518208000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host167).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host167 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged167_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host167 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host167).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host167 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged167_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host167 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host167).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host167 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged167_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host167 = 2451841087521256236000000 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host167).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host167 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged167_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host167 = -16423670303748056622729600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host167).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host167 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged167_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host167 = 12699815498848699414560000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host167).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host167 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged167_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host167 = -1033915577721956066174400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host167).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host167 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged167_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host167 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host167).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host167 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged167_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host167 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host167).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host167 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged167_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host167 = 3410298976023913259370240 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host167).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host167 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged167_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host167 = -2600454429477950151427200 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host167).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host167 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged167_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host167 = 1165593441398055668006400 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host167).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host167 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged167_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host167 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host167).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host167 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged167_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host167 = 2737616218480390745779200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host167).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host167 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged167_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host167 = -133438401666382183257600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host167).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host167 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged167_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host167 = 1288010512844535707698560 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host167).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host167 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged167_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host167 = 15614201178214401842880 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host167).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host167 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged167_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host167 = 987150399290640096109440 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host167).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host167 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged167_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host167 = -58242927543839494222080 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host167).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked168 : score (matrix 8 0x1041b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host168 = matrix 8 0x1041b13 :=
    padded_eq 0x1041b13 Erdos23Certificate103R1H8Core.padding168 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host168 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags168_4, Erdos23Certificate103R1H8Core.tagsOK168_4, Erdos23Certificate103R1H8Core.tagLabelsOK168_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host168 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags168_5, Erdos23Certificate103R1H8Core.tagsOK168_5, Erdos23Certificate103R1H8Core.tagLabelsOK168_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host168 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags168_6, Erdos23Certificate103R1H8Core.tagsOK168_6, Erdos23Certificate103R1H8Core.tagLabelsOK168_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host168 = -800523698803200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host168).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host168 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged168_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host168 = -90209845248000000000000 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host168).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host168 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged168_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host168 = 192609280032000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host168).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host168 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged168_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host168 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host168).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host168 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged168_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host168 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host168).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host168 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged168_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host168 = 2765436031707423188582400 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host168).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host168 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged168_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host168 = -10251710616318789875385600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host168).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host168 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged168_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host168 = 3747745712484185603788800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host168).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host168 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged168_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host168 = 904843478364155842608000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host168).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host168 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged168_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host168 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host168).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host168 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged168_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host168 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host168).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host168 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged168_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host168 = 3568572835302687352934400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host168).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host168 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged168_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host168 = -3192618853189905674745600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host168).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host168 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged168_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host168 = 1617213415982094701107200 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host168).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host168 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged168_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host168 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host168).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host168 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged168_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host168 = 534440756225198368051200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host168).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host168 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged168_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host168 = 1395585689442675298214400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host168).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host168 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged168_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host168 = 442761057134707958887680 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host168).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host168 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged168_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host168 = 1036234917282363217912320 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host168).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host168 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged168_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host168 = -1928562920318855341089600 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host168).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host168 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged168_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host168 = -58182759921259359134400 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host168).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked169 : score (matrix 8 0x2041b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host169 = matrix 8 0x2041b13 :=
    padded_eq 0x2041b13 Erdos23Certificate103R1H8Core.padding169 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host169 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags169_4, Erdos23Certificate103R1H8Core.tagsOK169_4, Erdos23Certificate103R1H8Core.tagLabelsOK169_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host169 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags169_5, Erdos23Certificate103R1H8Core.tagsOK169_5, Erdos23Certificate103R1H8Core.tagLabelsOK169_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host169 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags169_6, Erdos23Certificate103R1H8Core.tagsOK169_6, Erdos23Certificate103R1H8Core.tagLabelsOK169_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host169 = -1099331847936000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host169).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host169 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged169_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host169 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host169).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host169 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged169_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host169 = 53498328576000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host169).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host169 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged169_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host169 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host169).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host169 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged169_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host169 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host169).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host169 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged169_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host169 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host169).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host169 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged169_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host169 = 419230692814489570598400 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host169).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host169 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged169_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host169 = 2339673261034145015462400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host169).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host169 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged169_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host169 = 9215154185887262174860800 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host169).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host169 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged169_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host169 = -16269550643334802750502400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host169).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host169 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged169_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host169 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host169).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host169 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged169_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host169 = -1251288119354504080550400 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host169).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host169 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged169_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host169 = 972436089652099697145600 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host169).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host169 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged169_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host169 = 518920707031410210048000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host169).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host169 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged169_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host169 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host169).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host169 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged169_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host169 = 2143294361010571801651200 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host169).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host169 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged169_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host169 = -304948563684850290470400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host169).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host169 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged169_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host169 = 3462209164809361138479360 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host169).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host169 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged169_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host169 = 332535454414576326476160 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host169).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host169 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged169_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host169 = -590156699404471611859200 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host169).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host169 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged169_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host169 = -58323628484712798660480 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host169).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked170 : score (matrix 8 0x8041b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host170 = matrix 8 0x8041b13 :=
    padded_eq 0x8041b13 Erdos23Certificate103R1H8Core.padding170 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host170 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags170_4, Erdos23Certificate103R1H8Core.tagsOK170_4, Erdos23Certificate103R1H8Core.tagLabelsOK170_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host170 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags170_5, Erdos23Certificate103R1H8Core.tagsOK170_5, Erdos23Certificate103R1H8Core.tagLabelsOK170_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host170 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags170_6, Erdos23Certificate103R1H8Core.tagsOK170_6, Erdos23Certificate103R1H8Core.tagLabelsOK170_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host170 = -4973776928064000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host170).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host170 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged170_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host170 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host170).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host170 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged170_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host170 = -793975648608000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host170).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host170 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged170_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host170 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host170).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host170 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged170_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host170 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host170).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host170 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged170_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host170 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host170).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host170 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged170_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host170 = -18505054182127551445324800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host170).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host170 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged170_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host170 = 1463285335813296039216000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host170).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host170 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged170_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host170 = 1499809120749488701008000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host170).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host170 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged170_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host170 = 3994592869759081095129600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host170).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host170 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged170_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host170 = 419755226937501317472000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host170).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host170 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged170_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host170 = -2380095291287587422516480 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host170).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host170 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged170_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host170 = 5759601742680068596924800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host170).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host170 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged170_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host170 = 9207123890774055668006400 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host170).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host170 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged170_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host170 = 0 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host170).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host170 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged170_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host170 = 4952756727025076893017600 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host170).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host170 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged170_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host170 = -1257390184126304681337600 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host170).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host170 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged170_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host170 = 1411656099087592282862400 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host170).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host170 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged170_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host170 = -406479905918531672714400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host170).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host170 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged170_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host170 = -450013997857003855525440 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host170).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host170 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged170_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host170 = -58205125162818483781920 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host170).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked171 : score (matrix 8 0x49b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host171 = matrix 8 0x49b13 :=
    padded_eq 0x49b13 Erdos23Certificate103R1H8Core.padding171 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host171 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags171_4, Erdos23Certificate103R1H8Core.tagsOK171_4, Erdos23Certificate103R1H8Core.tagLabelsOK171_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host171 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags171_5, Erdos23Certificate103R1H8Core.tagsOK171_5, Erdos23Certificate103R1H8Core.tagLabelsOK171_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host171 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags171_6, Erdos23Certificate103R1H8Core.tagsOK171_6, Erdos23Certificate103R1H8Core.tagLabelsOK171_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host171 = 739845187660800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host171).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host171 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged171_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host171 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host171).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host171 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged171_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host171 = 5253814944000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host171).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host171 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged171_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host171 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host171).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host171 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged171_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host171 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host171).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host171 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged171_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host171 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host171).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host171 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged171_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host171 = 2007561944083338778579200 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host171).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host171 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged171_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host171 = 7547110185075534711187200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host171).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host171 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged171_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host171 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host171).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host171 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged171_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host171 = 0 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host171).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host171 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged171_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host171 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host171).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host171 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged171_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host171 = -2847786682231973579915520 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host171).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host171 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged171_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host171 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host171).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host171 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged171_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host171 = -4817543775494578248096000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host171).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host171 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged171_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host171 = -1823017860925899098976000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host171).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host171 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged171_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host171 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host171).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host171 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged171_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host171 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host171).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host171 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged171_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host171 = -531032210132177795940480 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host171).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host171 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged171_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host171 = -71312721497506822718880 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host171).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host171 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged171_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host171 = -267290005705449441021120 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host171).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host171 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged171_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host171 = -58212124223911496901600 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host171).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked172 : score (matrix 8 0x249b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host172 = matrix 8 0x249b13 :=
    padded_eq 0x249b13 Erdos23Certificate103R1H8Core.padding172 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host172 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags172_4, Erdos23Certificate103R1H8Core.tagsOK172_4, Erdos23Certificate103R1H8Core.tagLabelsOK172_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host172 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags172_5, Erdos23Certificate103R1H8Core.tagsOK172_5, Erdos23Certificate103R1H8Core.tagLabelsOK172_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host172 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags172_6, Erdos23Certificate103R1H8Core.tagsOK172_6, Erdos23Certificate103R1H8Core.tagLabelsOK172_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host172 = 1885664455372800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host172).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host172 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged172_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host172 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host172).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host172 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged172_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host172 = -66280119840000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host172).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host172 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged172_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host172 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host172).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host172 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged172_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host172 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host172).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host172 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged172_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host172 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host172).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host172 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged172_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host172 = -4020922497649161004473600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host172).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host172 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged172_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host172 = -1778064456324910820284800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host172).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host172 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged172_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host172 = -607577325297599889979200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host172).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host172 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged172_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host172 = 2433055766926943981923200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host172).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host172 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged172_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host172 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host172).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host172 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged172_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host172 = 6485737262875611675240960 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host172).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host172 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged172_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host172 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host172).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host172 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged172_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host172 = -399734200374972251184000 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host172).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host172 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged172_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host172 = -1515609421857729149731200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host172).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host172 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged172_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host172 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host172).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host172 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged172_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host172 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host172).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host172 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged172_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host172 = -1112977198899307404417600 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host172).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host172 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged172_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host172 = 24383801810778709406400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host172).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host172 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged172_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host172 = -1385873044006923186765120 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host172).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host172 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged172_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host172 = -58196977264469340264960 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host172).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked173 : score (matrix 8 0x849b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host173 = matrix 8 0x849b13 :=
    padded_eq 0x849b13 Erdos23Certificate103R1H8Core.padding173 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host173 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags173_4, Erdos23Certificate103R1H8Core.tagsOK173_4, Erdos23Certificate103R1H8Core.tagLabelsOK173_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host173 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags173_5, Erdos23Certificate103R1H8Core.tagsOK173_5, Erdos23Certificate103R1H8Core.tagLabelsOK173_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host173 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags173_6, Erdos23Certificate103R1H8Core.tagsOK173_6, Erdos23Certificate103R1H8Core.tagLabelsOK173_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host173 = 2020055613120000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host173).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host173 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged173_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host173 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host173).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host173 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged173_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host173 = -240326294688000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host173).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host173 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged173_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host173 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host173).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host173 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged173_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host173 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host173).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host173 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged173_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host173 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host173).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host173 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged173_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host173 = 5301678057900488210188800 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host173).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host173 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged173_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host173 = 5351543467036671081542400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host173).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host173 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged173_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host173 = -2869925781530100398616000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host173).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host173 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged173_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host173 = -331949921815845285033600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host173).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host173 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged173_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host173 = -954570862577661852528000 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host173).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host173 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged173_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host173 = 3494286706458571589952000 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host173).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host173 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged173_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host173 = -1900399729905643000406400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host173).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host173 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged173_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host173 = -5792469014178795851683200 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host173).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host173 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged173_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host173 = 854121830252358231676800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host173).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host173 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged173_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host173 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host173).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host173 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged173_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host173 = -818642604254282593488000 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host173).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host173 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged173_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host173 = -1344201239742015263836800 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host173).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host173 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged173_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host173 = -140104253390308390382400 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host173).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host173 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged173_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host173 = -2687274791276870676044160 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host173).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host173 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged173_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host173 = -58178818591434198658560 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host173).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked174 : score (matrix 8 0x1849b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host174 = matrix 8 0x1849b13 :=
    padded_eq 0x1849b13 Erdos23Certificate103R1H8Core.padding174 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host174 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags174_4, Erdos23Certificate103R1H8Core.tagsOK174_4, Erdos23Certificate103R1H8Core.tagLabelsOK174_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host174 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags174_5, Erdos23Certificate103R1H8Core.tagsOK174_5, Erdos23Certificate103R1H8Core.tagLabelsOK174_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host174 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags174_6, Erdos23Certificate103R1H8Core.tagsOK174_6, Erdos23Certificate103R1H8Core.tagLabelsOK174_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host174 = 1885255653196800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host174).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host174 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged174_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host174 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host174).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host174 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged174_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host174 = -1086659188416000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host174).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host174 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged174_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host174 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host174).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host174 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged174_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host174 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host174).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host174 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged174_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host174 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host174).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host174 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged174_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host174 = -9001911734721375787065600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host174).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host174 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged174_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host174 = -1351037322123674318496000 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host174).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host174 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged174_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host174 = 1244916266784534911174400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host174).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host174 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged174_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host174 = -1065929845924471523040000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host174).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host174 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged174_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host174 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host174).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host174 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged174_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host174 = 10930764450147728779929600 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host174).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host174 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged174_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host174 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host174).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host174 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged174_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host174 = -828109739116427204332800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host174).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host174 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged174_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host174 = 2126287656957980645049600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host174).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host174 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged174_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host174 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host174).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host174 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged174_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host174 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host174).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host174 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged174_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host174 = -2771189162122494451322880 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host174).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host174 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged174_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host174 = 1008419270182476243508800 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host174).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host174 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged174_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host174 = -1148984517782586718080000 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host174).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host174 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged174_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host174 = -58178212937509422674880 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host174).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked175 : score (matrix 8 0x2049b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host175 = matrix 8 0x2049b13 :=
    padded_eq 0x2049b13 Erdos23Certificate103R1H8Core.padding175 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host175 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags175_4, Erdos23Certificate103R1H8Core.tagsOK175_4, Erdos23Certificate103R1H8Core.tagLabelsOK175_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host175 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags175_5, Erdos23Certificate103R1H8Core.tagsOK175_5, Erdos23Certificate103R1H8Core.tagLabelsOK175_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host175 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags175_6, Erdos23Certificate103R1H8Core.tagsOK175_6, Erdos23Certificate103R1H8Core.tagLabelsOK175_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host175 = 256507188019200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host175).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host175 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged175_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host175 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host175).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host175 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged175_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host175 = 28311075552000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host175).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host175 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged175_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host175 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host175).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host175 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged175_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host175 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host175).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host175 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged175_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host175 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host175).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host175 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged175_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host175 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host175).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host175 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged175_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host175 = 8403667881253832846361600 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host175).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host175 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged175_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host175 = -3070953729912258188985600 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host175).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host175 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged175_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host175 = -1833554681246054966025600 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host175).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host175 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged175_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host175 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host175).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host175 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged175_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host175 = -5726294458761361834828800 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host175).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host175 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged175_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host175 = 1621477734012481316486400 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host175).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host175 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged175_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host175 = -3200164326225183624019200 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host175).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host175 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged175_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host175 = 1545302053954100901024000 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host175).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host175 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged175_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host175 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host175).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host175 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged175_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host175 = 146521530616871285107200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host175).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host175 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged175_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host175 = 2102872079338685696991360 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host175).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host175 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged175_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host175 = -824803479118386929682720 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host175).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host175 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged175_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host175 = 492886839400997199246720 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host175).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host175 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged175_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host175 = -58224293115076298324640 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host175).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked176 : score (matrix 8 0x2249b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host176 = matrix 8 0x2249b13 :=
    padded_eq 0x2249b13 Erdos23Certificate103R1H8Core.padding176 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host176 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags176_4, Erdos23Certificate103R1H8Core.tagsOK176_4, Erdos23Certificate103R1H8Core.tagLabelsOK176_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host176 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags176_5, Erdos23Certificate103R1H8Core.tagsOK176_5, Erdos23Certificate103R1H8Core.tagLabelsOK176_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host176 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags176_6, Erdos23Certificate103R1H8Core.tagsOK176_6, Erdos23Certificate103R1H8Core.tagLabelsOK176_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host176 = 1221200060083200000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host176).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host176 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged176_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host176 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host176).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host176 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged176_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host176 = 31954044960000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host176).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host176 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged176_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host176 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host176).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host176 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged176_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host176 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host176).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host176 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged176_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host176 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host176).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host176 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged176_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host176 = 0 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host176).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host176 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged176_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host176 = -1845188900693719015507200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host176).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host176 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged176_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host176 = -3280953142645068664152000 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host176).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host176 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged176_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host176 = -1065155411851852937760000 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host176).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host176 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged176_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host176 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host176).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host176 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged176_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host176 = -11521841857758451649986560 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host176).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host176 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged176_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host176 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host176).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host176 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged176_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host176 = 11493331571499441411340800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host176).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host176 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged176_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host176 = 3705420986044541700537600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host176).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host176 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged176_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host176 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host176).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host176 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged176_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host176 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host176).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host176 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged176_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host176 = -750728344061417640040320 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host176).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host176 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged176_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host176 = -229493724831797324132160 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host176).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host176 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged176_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host176 = 2183259329539635904191360 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host176).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host176 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged176_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host176 = -58195389715488215508480 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host176).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked177 : score (matrix 8 0x4049b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host177 = matrix 8 0x4049b13 :=
    padded_eq 0x4049b13 Erdos23Certificate103R1H8Core.padding177 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host177 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags177_4, Erdos23Certificate103R1H8Core.tagsOK177_4, Erdos23Certificate103R1H8Core.tagLabelsOK177_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host177 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags177_5, Erdos23Certificate103R1H8Core.tagsOK177_5, Erdos23Certificate103R1H8Core.tagLabelsOK177_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host177 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags177_6, Erdos23Certificate103R1H8Core.tagsOK177_6, Erdos23Certificate103R1H8Core.tagLabelsOK177_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host177 = -749371817088000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host177).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host177 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged177_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host177 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host177).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host177 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged177_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host177 = -411893907072000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host177).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host177 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged177_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host177 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host177).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host177 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged177_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host177 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host177).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host177 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged177_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host177 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host177).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host177 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged177_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host177 = 4333838095816806015360000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host177).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host177 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged177_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host177 = 2274948816699992306371200 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host177).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host177 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged177_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host177 = 0 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host177).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host177 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged177_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host177 = 3792650057739418745131200 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host177).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host177 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged177_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host177 = -3223458516736159170249600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host177).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host177 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged177_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host177 = -3168147130607539246936320 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host177).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host177 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged177_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host177 = -190159465720290603264000 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host177).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host177 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged177_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host177 = 1403261123620354617542400 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host177).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host177 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged177_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host177 = -3731575504597856641411200 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host177).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host177 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged177_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host177 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host177).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host177 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged177_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host177 = 671389754378184647107200 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host177).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host177 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged177_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host177 = -902194769912125223332800 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host177).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host177 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged177_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host177 = -162689699611504430398080 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host177).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host177 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged177_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host177 = 5259326563514269474560 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host177).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host177 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged177_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host177 = -58143636527204714605440 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host177).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked178 : score (matrix 8 0x4249b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host178 = matrix 8 0x4249b13 :=
    padded_eq 0x4249b13 Erdos23Certificate103R1H8Core.padding178 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host178 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags178_4, Erdos23Certificate103R1H8Core.tagsOK178_4, Erdos23Certificate103R1H8Core.tagLabelsOK178_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host178 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags178_5, Erdos23Certificate103R1H8Core.tagsOK178_5, Erdos23Certificate103R1H8Core.tagLabelsOK178_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host178 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags178_6, Erdos23Certificate103R1H8Core.tagsOK178_6, Erdos23Certificate103R1H8Core.tagLabelsOK178_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host178 = 621055509580800000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host178).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host178 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged178_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host178 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host178).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host178 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged178_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host178 = -184770993888000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host178).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host178 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged178_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host178 = -977274258796539980409120 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host178).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host178 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged178_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host178 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host178).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host178 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged178_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host178 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host178).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host178 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged178_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host178 = 795137260241353937961600 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host178).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host178 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged178_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host178 = 1547236114235262026438400 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host178).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host178 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged178_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host178 = 463245273636544235030400 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host178).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host178 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged178_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host178 = 350490475782810157910400 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host178).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host178 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged178_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host178 = -11854364192942864636649600 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host178).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host178 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged178_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host178 = -818657341188240537043200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host178).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host178 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged178_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host178 = 9191880578229112479772800 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host178).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host178 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged178_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host178 = 5869704398082162309676800 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host178).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host178 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged178_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host178 = -3858755124610153266537600 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host178).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host178 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged178_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host178 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host178).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host178 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged178_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host178 = -1051136950718058512054400 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host178).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host178 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged178_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host178 = 404718216227017992768000 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host178).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host178 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged178_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host178 = -739974233992128363255360 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host178).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host178 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged178_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host178 = 183288619300210402495680 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host178).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host178 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged178_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host178 = -58176650820711753895200 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host178).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checked179 : score (matrix 8 0x5049b13) < 0 := by
  have packed : Erdos23Certificate103R1H8Core.host179 = matrix 8 0x5049b13 :=
    padded_eq 0x5049b13 Erdos23Certificate103R1H8Core.padding179 (by decide +kernel)
  let tag4 : RootTagSource Erdos23Certificate103R1H8Core.host179 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate103R1H8Core.tags179_4, Erdos23Certificate103R1H8Core.tagsOK179_4, Erdos23Certificate103R1H8Core.tagLabelsOK179_4⟩
  let tag5 : RootTagSource Erdos23Certificate103R1H8Core.host179 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate103R1H8Core.tags179_5, Erdos23Certificate103R1H8Core.tagsOK179_5, Erdos23Certificate103R1H8Core.tagLabelsOK179_5⟩
  let tag6 : RootTagSource Erdos23Certificate103R1H8Core.host179 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate103R1H8Core.tags179_6, Erdos23Certificate103R1H8Core.tagsOK179_6, Erdos23Certificate103R1H8Core.tagLabelsOK179_6⟩
  have h0 : block0 Erdos23Certificate103R1H8Core.host179 = 1430192333376000000000000 :=
    (coreBlock0 Erdos23Certificate103R1H8Core.host179).trans ((taggedBlockEq0 Erdos23Certificate103R1H8Core.host179 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged179_0)
  have h1 : block1 Erdos23Certificate103R1H8Core.host179 = 0 :=
    (coreBlock1 Erdos23Certificate103R1H8Core.host179).trans ((taggedBlockEq1 Erdos23Certificate103R1H8Core.host179 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged179_1)
  have h2 : block2 Erdos23Certificate103R1H8Core.host179 = -508053979584000000000000 :=
    (coreBlock2 Erdos23Certificate103R1H8Core.host179).trans ((taggedBlockEq2 Erdos23Certificate103R1H8Core.host179 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged179_2)
  have h3 : block3 Erdos23Certificate103R1H8Core.host179 = 0 :=
    (coreBlock3 Erdos23Certificate103R1H8Core.host179).trans ((taggedBlockEq3 Erdos23Certificate103R1H8Core.host179 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged179_3)
  have h4 : block4 Erdos23Certificate103R1H8Core.host179 = 0 :=
    (coreBlock4 Erdos23Certificate103R1H8Core.host179).trans ((taggedBlockEq4 Erdos23Certificate103R1H8Core.host179 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged179_4)
  have h5 : block5 Erdos23Certificate103R1H8Core.host179 = 0 :=
    (coreBlock5 Erdos23Certificate103R1H8Core.host179).trans ((taggedBlockEq5 Erdos23Certificate103R1H8Core.host179 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged179_5)
  have h6 : block6 Erdos23Certificate103R1H8Core.host179 = -4929350434115462469792000 :=
    (coreBlock6 Erdos23Certificate103R1H8Core.host179).trans ((taggedBlockEq6 Erdos23Certificate103R1H8Core.host179 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged179_6)
  have h7 : block7 Erdos23Certificate103R1H8Core.host179 = -109841018892378942700800 :=
    (coreBlock7 Erdos23Certificate103R1H8Core.host179).trans ((taggedBlockEq7 Erdos23Certificate103R1H8Core.host179 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged179_7)
  have h8 : block8 Erdos23Certificate103R1H8Core.host179 = -1614107330102748818131200 :=
    (coreBlock8 Erdos23Certificate103R1H8Core.host179).trans ((taggedBlockEq8 Erdos23Certificate103R1H8Core.host179 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged179_8)
  have h9 : block9 Erdos23Certificate103R1H8Core.host179 = -796011674839740462556800 :=
    (coreBlock9 Erdos23Certificate103R1H8Core.host179).trans ((taggedBlockEq9 Erdos23Certificate103R1H8Core.host179 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged179_9)
  have h10 : block10 Erdos23Certificate103R1H8Core.host179 = 0 :=
    (coreBlock10 Erdos23Certificate103R1H8Core.host179).trans ((taggedBlockEq10 Erdos23Certificate103R1H8Core.host179 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged179_10)
  have h11 : block11 Erdos23Certificate103R1H8Core.host179 = 279087760612915016947200 :=
    (coreBlock11 Erdos23Certificate103R1H8Core.host179).trans ((taggedBlockEq11 Erdos23Certificate103R1H8Core.host179 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged179_11)
  have h12 : block12 Erdos23Certificate103R1H8Core.host179 = 0 :=
    (coreBlock12 Erdos23Certificate103R1H8Core.host179).trans ((taggedBlockEq12 Erdos23Certificate103R1H8Core.host179 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged179_12)
  have h13 : block13 Erdos23Certificate103R1H8Core.host179 = 8482872920941497119587200 :=
    (coreBlock13 Erdos23Certificate103R1H8Core.host179).trans ((taggedBlockEq13 Erdos23Certificate103R1H8Core.host179 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged179_13)
  have h14 : block14 Erdos23Certificate103R1H8Core.host179 = -2007003335205144627100800 :=
    (coreBlock14 Erdos23Certificate103R1H8Core.host179).trans ((taggedBlockEq14 Erdos23Certificate103R1H8Core.host179 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged179_14)
  have h15 : block15 Erdos23Certificate103R1H8Core.host179 = 0 :=
    (coreBlock15 Erdos23Certificate103R1H8Core.host179).trans ((taggedBlockEq15 Erdos23Certificate103R1H8Core.host179 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged179_15)
  have h16 : block16 Erdos23Certificate103R1H8Core.host179 = 0 :=
    (coreBlock16 Erdos23Certificate103R1H8Core.host179).trans ((taggedBlockEq16 Erdos23Certificate103R1H8Core.host179 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged179_16)
  have h17 : block17 Erdos23Certificate103R1H8Core.host179 = -1126759000154074553136000 :=
    (coreBlock17 Erdos23Certificate103R1H8Core.host179).trans ((taggedBlockEq17 Erdos23Certificate103R1H8Core.host179 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged179_17)
  have h18 : block18 Erdos23Certificate103R1H8Core.host179 = 9649893793629927562560 :=
    (coreBlock18 Erdos23Certificate103R1H8Core.host179).trans ((taggedBlockEq18 Erdos23Certificate103R1H8Core.host179 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged179_18)
  have h19 : block19 Erdos23Certificate103R1H8Core.host179 = 831166057562621713161600 :=
    (coreBlock19 Erdos23Certificate103R1H8Core.host179).trans ((taggedBlockEq19 Erdos23Certificate103R1H8Core.host179 tag4 tag5 tag6).symm.trans Erdos23Certificate103R1H8Core.valueTagged179_19)
  have combined := congrArg₂ Int.add h0 (congrArg₂ Int.add h1 (congrArg₂ Int.add h2 (congrArg₂ Int.add h3 (congrArg₂ Int.add h4 (congrArg₂ Int.add h5 (congrArg₂ Int.add h6 (congrArg₂ Int.add h7 (congrArg₂ Int.add h8 (congrArg₂ Int.add h9 (congrArg₂ Int.add h10 (congrArg₂ Int.add h11 (congrArg₂ Int.add h12 (congrArg₂ Int.add h13 (congrArg₂ Int.add h14 (congrArg₂ Int.add h15 (congrArg₂ Int.add h16 (congrArg₂ Int.add h17 (congrArg₂ Int.add h18 (h19)))))))))))))))))))
  have value : score Erdos23Certificate103R1H8Core.host179 = -58157806606886096159040 :=
    (score_eq_blocks Erdos23Certificate103R1H8Core.host179).trans (combined.trans (by decide +kernel))
  rw [← packed, value]
  decide +kernel

theorem checkedWindow165 (i : Fin 15) :
    score (matrix 8 (FlagHosts8.masks8[165 + i.val]?.getD 0)) < 0 := by
  fin_cases i
  · exact checked165
  · exact checked166
  · exact checked167
  · exact checked168
  · exact checked169
  · exact checked170
  · exact checked171
  · exact checked172
  · exact checked173
  · exact checked174
  · exact checked175
  · exact checked176
  · exact checked177
  · exact checked178
  · exact checked179
end Erdos23Certificate103R1H8
