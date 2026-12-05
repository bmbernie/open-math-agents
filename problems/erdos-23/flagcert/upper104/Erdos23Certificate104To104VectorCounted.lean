import Erdos23Certificate104To104Vector
import TwoOutsideReplay
import Erdos23Certificate104To104AggregatedGroup16
import Erdos23Certificate104To104AggregatedGroup17
import Erdos23Certificate104To104AggregatedGroup18

namespace Erdos23Certificate104To104VectorCounted
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate104To104Vector
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def group0 : EvaluatedRootGroup 25 7 104 104 := EvaluatedRootGroup.plain ⟨4, 0x1, [
    (3016057208472000000000000, ⟨RootedGraphRow.ofLowerCompact (k := 4) (by decide) 0x1, by decide⟩)
  ]⟩

def group1 : EvaluatedRootGroup 25 7 104 104 := EvaluatedRootGroup.plain ⟨4, 0x3, [
    (18145706444712000000000000, ⟨RootedGraphRow.ofUpperCompact (k := 4) (by decide) 0x3, by decide⟩)
  ]⟩

def group2 : EvaluatedRootGroup 25 7 104 104 := EvaluatedRootGroup.plain ⟨4, 0xd, [
    (19859383433736000000000000, ⟨RootedGraphRow.ofLowerCompact (k := 4) (by decide) 0xd, by decide⟩)
  ]⟩

def group3 : EvaluatedRootGroup 25 7 104 104 := EvaluatedRootGroup.pairProfile (k := 5) 0x0 [
    (1479594768498000000000000, PairScoredRow.ofUpper 0x0),
    (4713628353588000000000000, PairScoredRow.ofCut 0x0 0x0 0xfffefee8 0x0),
    (5317891244278767, PairScoredRow.ofMoment 0x0 [(0x0, 1373), (0x1, -6264), (0x2, -6264), (0x3, 12109), (0x4, -6264), (0x5, 12109), (0x6, 12109), (0x7, -22521), (0x8, -6264), (0x9, 12109), (0xa, 12109), (0xb, -22521), (0xc, 12109), (0xd, -22521), (0xe, -22521), (0xf, 25137), (0x10, -6264), (0x11, 12109), (0x12, 12109), (0x13, -22521), (0x14, 12109), (0x15, -22521), (0x16, -22521), (0x17, 25137), (0x18, 12109), (0x19, -22521), (0x1a, -22521), (0x1b, 25137), (0x1c, -22521), (0x1d, 25137), (0x1e, 25137), (0x1f, -10198)])
  ]

def group4 : EvaluatedRootGroup 25 7 104 104 := EvaluatedRootGroup.pairProfile (k := 5) 0x1 [
    (39431575190700000000000000, PairScoredRow.ofLower 0x1),
    (12884344288200000000000000, PairScoredRow.ofDegreeGap 0x1 2 8),
    (15897178385550000000000000, PairScoredRow.ofCut 0x1 0x1f 0x10117 0x0),
    (927781528863420, PairScoredRow.ofMoment 0x1 [(0x0, -5074), (0x1, 493), (0x2, 493), (0x4, 9902), (0x5, 17107), (0x6, 17107), (0x8, 9902), (0x9, 17107), (0xa, 17107), (0xc, -29545), (0xd, -27547), (0xe, -27547), (0x10, 9902), (0x11, 17107), (0x12, 17107), (0x14, -29545), (0x15, -27547), (0x16, -27547), (0x18, -29545), (0x19, -27547), (0x1a, -27547), (0x1c, -2011), (0x1d, 19339), (0x1e, 19339)]),
    (29896938384979050, PairScoredRow.ofMoment 0x1 [(0x0, -383), (0x1, -4904), (0x2, -4904), (0x4, -10877), (0x5, -17428), (0x6, -17428), (0x8, -10877), (0x9, -17428), (0xa, -17428), (0xc, 27459), (0xd, 29538), (0xe, 29538), (0x10, -10877), (0x11, -17428), (0x12, -17428), (0x14, 27459), (0x15, 29538), (0x16, 29538), (0x18, 27459), (0x19, 29538), (0x1a, 29538), (0x1c, 6289), (0x1d, -10903), (0x1e, -10903)])
  ]

def group5 : EvaluatedRootGroup 25 7 104 104 := EvaluatedRootGroup.pairProfile (k := 5) 0x3 [
    (79753504279680000000000000, PairScoredRow.ofLower 0x3),
    (314424552768480000000000000, PairScoredRow.ofDegreeGap 0x3 2 8),
    (10781047603952010, PairScoredRow.ofMoment 0x3 [(0x8, 4787), (0x9, 6613), (0xa, 48156), (0xc, 48156), (0xe, -17187), (0x10, -4787), (0x11, -6613), (0x12, -48156), (0x14, -48156), (0x16, 17187)]),
    (8073510379641630, PairScoredRow.ofMoment 0x3 [(0x8, 3118), (0x9, 2636), (0xa, 47577), (0xc, 47577), (0xe, -21358), (0x10, -3118), (0x11, -2636), (0x12, -47577), (0x14, -47577), (0x16, 21358)])
  ]

def group6 : EvaluatedRootGroup 25 7 104 104 := EvaluatedRootGroup.pairProfile (k := 5) 0xb [
    (12930230479320000000000000, PairScoredRow.ofUpper 0xb),
    (2438458990214940, PairScoredRow.ofMoment 0xb [(0x0, -1776), (0x1, -10331), (0x2, 24193), (0x4, 24193), (0x6, -29435), (0x8, 24193), (0xa, -29435), (0xc, -29435), (0xe, 18269), (0x10, -2121), (0x11, -3832), (0x12, 18975), (0x14, 18975), (0x16, -31980), (0x18, 18975), (0x1a, -31980), (0x1c, -31980), (0x1e, 32153)])
  ]

def group7 : EvaluatedRootGroup 25 7 104 104 := EvaluatedRootGroup.pairProfile (k := 5) 0x4c [
    (135547802165160000000000000, PairScoredRow.ofLower 0x4c),
    (11878288880347890, PairScoredRow.ofMoment 0x4c [(0x0, -44731), (0x1, 8114), (0x2, 13405), (0x3, 18327), (0x4, 13405), (0x5, 18327), (0x8, 41270), (0xa, -25696), (0xc, -25696), (0x10, 41270), (0x12, -25696), (0x14, -25696), (0x18, 28217), (0x1a, -5405), (0x1c, -5405)]),
    (28954589608874160, PairScoredRow.ofMoment 0x4c [(0x2, -21486), (0x3, -21159), (0x4, 21486), (0x5, 21159), (0xa, 11394), (0xc, -11394), (0x12, 11394), (0x14, -11394), (0x1a, 61895), (0x1c, -61895)]),
    (27691103936311200, PairScoredRow.ofMoment 0x4c [(0x0, 33697), (0x1, -3513), (0x2, -23154), (0x3, -9751), (0x4, -23154), (0x5, -9751), (0x8, -44383), (0xa, 23523), (0xc, 23523), (0x10, -44383), (0x12, 23523), (0x14, 23523), (0x18, -35840), (0x1a, 8725), (0x1c, 8725)]),
    (874172842042500, PairScoredRow.ofMoment 0x4c [(0x0, 40685), (0x1, -7227), (0x2, -11999), (0x3, -14857), (0x4, -11999), (0x5, -14857), (0x8, -42081), (0xa, 24670), (0xc, 24670), (0x10, -42081), (0x12, 24670), (0x14, 24670), (0x18, -38879), (0x1a, 6140), (0x1c, 6140)]),
    (65698444785044610, PairScoredRow.ofMoment 0x4c [(0x2, 2273), (0x3, -625), (0x4, -2273), (0x5, 625), (0xa, 10017), (0xc, -10017), (0x12, 10017), (0x14, -10017), (0x1a, 69237), (0x1c, -69237)]),
    (15883120524015360, PairScoredRow.ofMoment 0x4c [(0x0, 45271), (0x1, -2488), (0x2, -19094), (0x3, -18972), (0x4, -19094), (0x5, -18972), (0x8, -34973), (0xa, 24609), (0xc, 24609), (0x10, -34973), (0x12, 24609), (0x14, 24609), (0x18, -38937), (0x1a, 7440), (0x1c, 7440)])
  ]

def group8 : EvaluatedRootGroup 25 7 104 104 := EvaluatedRootGroup.pairProfile (k := 5) 0x1e [
    (28830365597880000000000000, PairScoredRow.ofUpper 0x1e),
    (149466987798975000000000000, PairScoredRow.ofCut 0x1e 0x1c 0x8000f 0x0)
  ]

def group9 : EvaluatedRootGroup 25 7 104 104 := EvaluatedRootGroup.pairProfile (k := 5) 0x4b [
    (9814242632040000000000000, PairScoredRow.ofLower 0x4b)
  ]

def group10 : EvaluatedRootGroup 25 7 104 104 := EvaluatedRootGroup.pairProfile (k := 5) 0x4d [
    (31650150803040000000000000, PairScoredRow.ofLower 0x4d),
    (226038777620040000000000000, PairScoredRow.ofCut 0x4d 0x1a 0x101033 0x0)
  ]

def group11 : EvaluatedRootGroup 25 7 104 104 := EvaluatedRootGroup.pairProfile (k := 5) 0x56 [
    (33375807123120000000000000, PairScoredRow.ofUpper 0x56),
    (8428472758504260, PairScoredRow.ofMoment 0x56 [(0x0, 18643), (0x1, 34003), (0x2, 34003), (0x3, -14986), (0x4, 18920), (0x8, -41608), (0x9, -21953), (0xc, 29422), (0x10, -41608), (0x12, -21953), (0x14, 29422), (0x18, 3448), (0x1c, -24249)]),
    (110577466719720, PairScoredRow.ofMoment 0x56 [(0x0, -3580), (0x1, 33674), (0x2, 33674), (0x3, -36), (0x4, 18263), (0x8, -52332), (0x9, -12798), (0xc, 18724), (0x10, -52332), (0x12, -12798), (0x14, 18724), (0x18, -22947), (0x1c, -18795)])
  ]

def group12 : EvaluatedRootGroup 25 7 104 104 := EvaluatedRootGroup.pairProfile (k := 5) 0xec [
    (153527998155840000000000000, PairScoredRow.ofLower 0xec)
  ]

def group13 : EvaluatedRootGroup 25 7 104 104 := EvaluatedRootGroup.pairProfile (k := 5) 0xde [
    (126185342574060000000000000, PairScoredRow.ofUpper 0xde)
  ]

def group14 : EvaluatedRootGroup 25 7 104 104 := EvaluatedRootGroup.pairProfile (k := 5) 0xc [
    (16520572003320000000000000, PairScoredRow.ofDegreeGap 0xc 0 8),
    (4876387514460000000000000, PairScoredRow.ofDegreeGap 0xc 4 8),
    (37066453453260000000000000, PairScoredRow.ofCut 0xc 0x1f 0x10117 0x0),
    (3821971173180930, PairScoredRow.ofMoment 0xc [(0x3, -32756), (0x5, 32756), (0xa, 32756), (0xc, -32756), (0x13, 37777), (0x15, -37777), (0x1a, -37777), (0x1c, 37777)]),
    (29758803861114405, PairScoredRow.ofMoment 0xc [(0x1, 1485), (0x2, 5727), (0x3, -11855), (0x4, -5727), (0x5, 6972), (0x8, -1485), (0xa, -6972), (0xc, 11855), (0x11, -17265), (0x12, -66567), (0x13, 5882), (0x14, 66567), (0x15, -3459), (0x18, 17265), (0x1a, 3459), (0x1c, -5882)]),
    (1121050662711210, PairScoredRow.ofMoment 0xc [(0x0, -58350), (0x1, -13900), (0x2, -13900), (0x3, 12324), (0x4, -13900), (0x5, 12324), (0x8, -13900), (0xa, 12324), (0xc, 12324), (0x10, 53656), (0x11, -7383), (0x12, -7383), (0x13, 23011), (0x14, -7383), (0x15, 23011), (0x18, -7383), (0x1a, 23011), (0x1c, 23011)]),
    (46345698389806200, PairScoredRow.ofMoment 0xc [(0x1, 5281), (0x2, 16463), (0x3, 21592), (0x4, -16463), (0x5, -11103), (0x8, -5281), (0xa, 11103), (0xc, -21592), (0x11, 19344), (0x12, 60300), (0x13, 8948), (0x14, -60300), (0x15, -4601), (0x18, -19344), (0x1a, 4601), (0x1c, -8948)]),
    (3545856635428800, PairScoredRow.ofMoment 0xc [(0x0, -51867), (0x1, -9242), (0x2, -9242), (0x3, 6561), (0x4, -9242), (0x5, 6561), (0x8, -9242), (0xa, 6561), (0xc, 6561), (0x10, 71234), (0x11, -818), (0x12, -818), (0x13, 20730), (0x14, -818), (0x15, 20730), (0x18, -818), (0x1a, 20730), (0x1c, 20730)])
  ]

def group15 : EvaluatedRootGroup 25 7 104 104 := EvaluatedRootGroup.pairProfile (k := 5) 0xd [
    (907419087590400000000000000, PairScoredRow.ofDegreeGap 0xd 0 8),
    (74670574476960000000000000, PairScoredRow.ofDegreeGap 0xd 2 8),
    (177120121424400000000000000, PairScoredRow.ofCut 0xd 0xc 0x4270006 0x0),
    (272720133017640000000000000, PairScoredRow.ofCut 0xd 0x15 0x5001505 0x0),
    (25485422489105040, PairScoredRow.ofMoment 0xd [(0x1, -26715), (0x2, 26715), (0x4, -23194), (0x5, 19176), (0x8, 23194), (0xa, -19176), (0x11, 47099), (0x12, -47099), (0x14, 34021), (0x15, -2215), (0x18, -34021), (0x1a, 2215)]),
    (71765404201260, PairScoredRow.ofMoment 0xd [(0x0, 37132), (0x1, -9015), (0x2, -9015), (0x4, 7839), (0x5, 25810), (0x8, 7839), (0xa, 25810), (0xc, -2161), (0x10, -33126), (0x11, -675), (0x12, -675), (0x14, 8146), (0x15, -47287), (0x18, 8146), (0x1a, -47287), (0x1c, 35996)]),
    (9395966785811760, PairScoredRow.ofMoment 0xd [(0x1, -25671), (0x2, 25671), (0x4, -16712), (0x5, 24228), (0x8, 16712), (0xa, -24228), (0x11, 45318), (0x12, -45318), (0x14, 37659), (0x15, 1656), (0x18, -37659), (0x1a, -1656)]),
    (14023374693867000, PairScoredRow.ofMoment 0xd [(0x1, 22393), (0x2, -22393), (0x4, 21817), (0x5, -22424), (0x8, -21817), (0xa, 22424), (0x11, -47411), (0x12, 47411), (0x14, -35663), (0x15, -295), (0x18, 35663), (0x1a, 295)]),
    (27851246195836140, PairScoredRow.ofMoment 0xd [(0x1, 27483), (0x2, -27483), (0x4, 19621), (0x5, -19312), (0x8, -19621), (0xa, 19312), (0x11, -44582), (0x12, 44582), (0x14, -38668), (0x15, 1977), (0x18, 38668), (0x1a, -1977)]),
    (64393677092537100, PairScoredRow.ofMoment 0xd [(0x0, 42149), (0x1, -7430), (0x2, -7430), (0x4, 4492), (0x5, 22919), (0x8, 4492), (0xa, 22919), (0xc, -33), (0x10, -35712), (0x11, -687), (0x12, -687), (0x14, 10431), (0x15, -47319), (0x18, 10431), (0x1a, -47319), (0x1c, 32403)])
  ]

def group16 := Erdos23Certificate104To104AggregatedGroup16.group

def group17 := Erdos23Certificate104To104AggregatedGroup17.group

def group18 := Erdos23Certificate104To104AggregatedGroup18.group

def group19 : EvaluatedRootGroup 25 7 104 104 where
  group := Erdos23Certificate104To104Vector.group19.group
  evaluate B _ :=
    let rootsTable : CompactRootTable B 5 0x5e := ⟨compactRootLists B 5 (matrix 5 0x5e), rfl⟩
    profileMomentOneBlock 25 B rootsTable fun a b =>
      vectorIndexedCoefficient codes19 vectors19 ranks19 (Fin.ofNat 32 a) (Fin.ofNat 32 b)
  correct B roots := by
    let rootsTable : CompactRootTable B 5 0x5e := ⟨compactRootLists B 5 (matrix 5 0x5e), rfl⟩
    have identify (a : Fin 32) : Fin.ofNat 32 a.val = a :=
      Fin.ext (Nat.mod_eq_of_lt a.isLt)
    change profileMomentOneBlock 25 B rootsTable _ = _
    rw [profileMomentOneBlock_eq, compactMomentOneBlock_eq 25 B rootsTable roots]
    simp only [identify]
    exact Erdos23Certificate104To104Vector.group19.correct B roots

def cachedGroups (B : AdjMatrix 7) : List (EvaluatedRootCache B 25 104 104) :=
  [⟨group0, compactRootSource B 4 0x1⟩, ⟨group1, compactRootSource B 4 0x3⟩, ⟨group2, compactRootSource B 4 0xd⟩, ⟨group3, compactRootSource B 5 0x0⟩, ⟨group4, compactRootSource B 5 0x1⟩, ⟨group5, compactRootSource B 5 0x3⟩, ⟨group6, compactRootSource B 5 0xb⟩, ⟨group7, compactRootSource B 5 0x4c⟩, ⟨group8, compactRootSource B 5 0x1e⟩, ⟨group9, compactRootSource B 5 0x4b⟩, ⟨group10, compactRootSource B 5 0x4d⟩, ⟨group11, compactRootSource B 5 0x56⟩, ⟨group12, compactRootSource B 5 0xec⟩, ⟨group13, compactRootSource B 5 0xde⟩, ⟨group14, compactRootSource B 5 0xc⟩, ⟨group15, compactRootSource B 5 0xd⟩, ⟨group16, compactRootSource B 3 0x1⟩, ⟨group17, compactRootSource B 3 0x0⟩, ⟨group18, compactRootSource B 3 0x3⟩, ⟨group19, compactRootSource B 5 0x5e⟩]

def groups : List (RootedRowGroup 25 7 104 104) :=
  [group0.group, group1.group, group2.group, group3.group, group4.group, group5.group, group6.group, group7.group, group8.group, group9.group, group10.group, group11.group, group12.group, group13.group, group14.group, group15.group, group16.group, group17.group, group18.group, group19.group]

def computedScore (word : ℕ) : ℤ :=
  evaluateWithCache (matrix 7 word) (cachedGroups (matrix 7 word))

theorem computedScore_eq (word : ℕ) : computedScore word =
    certifiedScore ((groups.flatMap RootedRowGroup.plainRows).map fun (w, row) => (w, row.graphRow))
      (matrix 7 word) := by
  unfold computedScore
  rw [evaluateWithCache_eq, cachedGroupedScoreExec_eq, ← groupedScoreExec_eq]
  rfl

end Erdos23Certificate104To104VectorCounted
