import Erdos23Certificate85To86Optimized
import TwoOutsideReplay
open Erdos23Certificate85To86Optimized

namespace Erdos23Certificate85To86Counted
open Erdos23Enumeration

set_option maxRecDepth 12000

def group0 : EvaluatedRootGroup 25 7 85 86 := EvaluatedRootGroup.pairProfile (k := 5) 0x0 [
    (309176710261650000000000000, PairScoredRow.ofUpper 0x0),
    (6493702422905775000000000000, PairScoredRow.ofCut 0x0 0x0 0xfffffee8 0x0)
  ]

def group1 : EvaluatedRootGroup 25 7 85 86 := EvaluatedRootGroup.pairProfile (k := 5) 0xc [
    (1469075247659250000000000000, PairScoredRow.ofUpper 0xc),
    (18056376748958625000000000000, PairScoredRow.ofCut 0xc 0x1f 0x10015 0x0),
    (4593720877168500000000000000, PairScoredRow.ofCut 0xc 0x17 0x1011501 0x0),
    (4070935362792375000000000000, PairScoredRow.ofCut 0xc 0x1e 0x2002b 0x0)
  ]

def group2 : EvaluatedRootGroup 25 7 85 86 := EvaluatedRootGroup.pairProfile (k := 5) 0xb [
    (11770667881434000000000000000, PairScoredRow.ofUpper 0xb),
    (16520221261467000000000000000, PairScoredRow.ofCut 0xb 0x13 0x11105111 0x0),
    (17598572019220500000000000000, PairScoredRow.ofCut 0xb 0x11 0x40005555 0x0)
  ]

def group3 : EvaluatedRootGroup 25 7 85 86 := EvaluatedRootGroup.pairProfile (k := 5) 0xd [
    (49316774132241000000000000000, PairScoredRow.ofUpper 0xd),
    (141986331220387500000000000000, PairScoredRow.ofCut 0xd 0xa 0x11370032 0x0),
    (112199190352672500000000000000, PairScoredRow.ofCut 0xd 0x1e 0x30103 0x0),
    (22061004612570000000000000000, PairScoredRow.ofCut 0xd 0x1d 0x40415 0x0),
    (861192992236500000000000000, PairScoredRow.ofCut 0xd 0x13 0x11101111 0x0)
  ]

def group4 : EvaluatedRootGroup 25 7 85 86 := EvaluatedRootGroup.pairProfile (k := 5) 0x4b [
    (15027272209026000000000000000, PairScoredRow.ofUpper 0x4b),
    (508269281317875000000000000, PairScoredRow.ofCut 0x4b 0x11 0x40005555 0x0)
  ]

def group5 : EvaluatedRootGroup 25 7 85 86 := EvaluatedRootGroup.pairProfile (k := 5) 0x56 [
    (154734773606028000000000000000, PairScoredRow.ofUpper 0x56),
    (86042660287815000000000000000, PairScoredRow.ofCut 0x56 0x1b 0x1115 0x0),
    (10378266854571000000000000000, PairScoredRow.ofCut 0x56 0x9 0x1014101c 0x0)
  ]

def group6 : EvaluatedRootGroup 25 7 85 86 := EvaluatedRootGroup.pairProfile (k := 5) 0x5e [
    (260294872675761000000000000000, PairScoredRow.ofUpper 0x5e),
    (85855678221159000000000000000, PairScoredRow.ofCut 0x5e 0xd 0x1150005 0x0),
    (24166839327939000000000000000, PairScoredRow.ofCut 0x5e 0xc 0x1115000a 0x0)
  ]

def group7 : EvaluatedRootGroup 25 7 85 86 := EvaluatedRootGroup.pairProfile (k := 5) 0xde [
    (72405911945713500000000000000, PairScoredRow.ofUpper 0xde),
    (6018619353342750000000000000, PairScoredRow.ofCut 0xde 0x5 0x1101010c 0x0),
    (5394865922349750000000000000, PairScoredRow.ofCut 0xde 0x13 0x10001111 0x0)
  ]

def group8 := Erdos23Certificate85To86Optimized.group8

def group9 : EvaluatedRootGroup 25 7 85 86 :=
  EvaluatedRootGroup.compactTwo (k := 2) (d := 32) 0x1
    (by decide) smallFlagCode_two_lt tables9 table9 (by decide +kernel) (by decide +kernel)

def group10 : EvaluatedRootGroup 25 7 85 86 := EvaluatedRootGroup.pairProfile (k := 5) 0x1 [
    (6783985447816500000000000000, PairScoredRow.ofCut 0x1 0x1e 0x20227 0x0),
    (2038475724342750000000000000, PairScoredRow.ofCut 0x1 0x1f 0x10111 0x0),
    (1293800731146000000000000000, PairScoredRow.ofCut 0x1 0x0 0x76666666 0x0)
  ]

def group11 : EvaluatedRootGroup 25 7 85 86 := EvaluatedRootGroup.pairProfile (k := 5) 0x4d [
    (4882196606364000000000000000, PairScoredRow.ofCut 0x4d 0x1d 0x40415 0x0),
    (127252728686853000000000000000, PairScoredRow.ofCut 0x4d 0x5 0x15050504 0x0),
    (43618012952629500000000000000, PairScoredRow.ofCut 0x4d 0x1 0x15141434 0x0),
    (67289366740711500000000000000, PairScoredRow.ofCut 0x4d 0xd 0x4150005 0x0),
    (19070392436865000000000000000, PairScoredRow.ofCut 0x4d 0x1c 0x40407 0x0)
  ]

def group12 : EvaluatedRootGroup 25 7 85 86 := EvaluatedRootGroup.pairProfile (k := 5) 0xec [
    (24078031314668100000000000000, PairScoredRow.ofCut 0xec 0x1c 0x1000f 0x0)
  ]

def group13 : EvaluatedRootGroup 25 7 85 86 :=
  EvaluatedRootGroup.compactTwo (k := 2) (d := 32) 0x0
    (by decide) smallFlagCode_two_lt tables13 table13 (by decide +kernel) (by decide +kernel)

def group14 : EvaluatedRootGroup 25 7 85 86 :=
  EvaluatedRootGroup.compactTwo (k := 3) (d := 128) 0x1
    (by decide) codeBound_two_three tables14 table14 (by decide +kernel) (by decide +kernel)

def group15 : EvaluatedRootGroup 25 7 85 86 := EvaluatedRootGroup.pairProfile (k := 5) 0x3 [
    (4399583020371000000000000000, PairScoredRow.ofCut 0x3 0x9 0x54574054 0x0),
    (16364424043563750000000000000, PairScoredRow.ofCut 0x3 0x6 0x57070702 0x0),
    (21992939922318750000000000000, PairScoredRow.ofCut 0x3 0x1e 0x20213 0x0)
  ]

def group16 : EvaluatedRootGroup 25 7 85 86 := EvaluatedRootGroup.pairProfile (k := 5) 0x1e [
    (1617938970676875000000000000, PairScoredRow.ofCut 0x1e 0x3 0x11171110 0x0)
  ]

def group17 : EvaluatedRootGroup 25 7 85 86 :=
  EvaluatedRootGroup.compactTwo (k := 3) (d := 128) 0x3
    (by decide) codeBound_two_three tables17 table17 (by decide +kernel) (by decide +kernel)

def group18 : EvaluatedRootGroup 25 7 85 86 :=
  EvaluatedRootGroup.compactTwo (k := 3) (d := 128) 0x0
    (by decide) codeBound_two_three tables18 table18 (by decide +kernel) (by decide +kernel)

def group19 : EvaluatedRootGroup 25 7 85 86 :=
  EvaluatedRootGroup.profileOne (k := 5) 0xd
    (by decide) tables19 table19 (by decide +kernel) (by decide +kernel)

def group20 : EvaluatedRootGroup 25 7 85 86 :=
  EvaluatedRootGroup.profileOne (k := 5) 0x1e
    (by decide) tables20 table20 (by decide +kernel) (by decide +kernel)

def group21 : EvaluatedRootGroup 25 7 85 86 :=
  EvaluatedRootGroup.profileOne (k := 5) 0x5e
    (by decide) tables21 table21 (by decide +kernel) (by decide +kernel)

def group22 : EvaluatedRootGroup 25 7 85 86 :=
  EvaluatedRootGroup.profileOne (k := 5) 0xec
    (by decide) tables22 table22 (by decide +kernel) (by decide +kernel)

def group23 : EvaluatedRootGroup 25 7 85 86 :=
  EvaluatedRootGroup.profileOne (k := 5) 0xde
    (by decide) tables23 table23 (by decide +kernel) (by decide +kernel)

def group24 : EvaluatedRootGroup 25 7 85 86 := EvaluatedRootGroup.pairProfile (k := 5) 0x4c [
    (2272683183135750000000000000, PairScoredRow.ofCut 0x4c 0x1a 0x1010103a 0x0)
  ]

def group25 : EvaluatedRootGroup 25 7 85 86 :=
  EvaluatedRootGroup.profileOne (k := 5) 0x56
    (by decide) tables25 table25 (by decide +kernel) (by decide +kernel)

def group26 : EvaluatedRootGroup 25 7 85 86 :=
  EvaluatedRootGroup.profileOne (k := 5) 0x4c
    (by decide) tables26 table26 (by decide +kernel) (by decide +kernel)

def compactCache (B : AdjMatrix 7) : List (EvaluatedRootCache B 25 85 86) :=
  [⟨group0, compactRootSource B 5 0⟩, ⟨group1, compactRootSource B 5 12⟩, ⟨group2, compactRootSource B 5 11⟩, ⟨group3, compactRootSource B 5 13⟩, ⟨group4, compactRootSource B 5 75⟩, ⟨group5, compactRootSource B 5 86⟩, ⟨group6, compactRootSource B 5 94⟩, ⟨group7, compactRootSource B 5 222⟩, ⟨group8, compactRootSource B 0 0⟩, ⟨group9, compactRootSource B 2 1⟩, ⟨group10, compactRootSource B 5 1⟩, ⟨group11, compactRootSource B 5 77⟩, ⟨group12, compactRootSource B 5 236⟩, ⟨group13, compactRootSource B 2 0⟩, ⟨group14, compactRootSource B 3 1⟩, ⟨group15, compactRootSource B 5 3⟩, ⟨group16, compactRootSource B 5 30⟩, ⟨group17, compactRootSource B 3 3⟩, ⟨group18, compactRootSource B 3 0⟩, ⟨group19, compactRootSource B 5 13⟩, ⟨group20, compactRootSource B 5 30⟩, ⟨group21, compactRootSource B 5 94⟩, ⟨group22, compactRootSource B 5 236⟩, ⟨group23, compactRootSource B 5 222⟩, ⟨group24, compactRootSource B 5 76⟩, ⟨group25, compactRootSource B 5 86⟩, ⟨group26, compactRootSource B 5 76⟩]

def groups : List (RootedRowGroup 25 7 85 86) :=
  [group0.group, group1.group, group2.group, group3.group, group4.group, group5.group, group6.group, group7.group, group8.group, group9.group, group10.group, group11.group, group12.group, group13.group, group14.group, group15.group, group16.group, group17.group, group18.group, group19.group, group20.group, group21.group, group22.group, group23.group, group24.group, group25.group, group26.group]

def compactScore (word : ℕ) : ℤ :=
  let B := matrix 7 word
  evaluateWithCache B (compactCache B)

theorem compactScore_eq (word : ℕ) : compactScore word =
    certifiedScore ((groups.flatMap RootedRowGroup.plainRows).map fun (w, row) => (w, row.graphRow))
      (matrix 7 word) := by
  unfold compactScore
  rw [evaluateWithCache_eq, cachedGroupedScoreExec_eq, ← groupedScoreExec_eq]
  rfl

end Erdos23Certificate85To86Counted

