import GramBlockReplay
import FlagHosts6

/-! Exact certificate for graphs of order 25 with 112 through 116 edges. -/

namespace Erdos23Certificate112To116
open Erdos23Enumeration

open FlagHosts6
set_option maxRecDepth 10000

def g0 : RootedRowGroup 25 6 112 116 := ⟨4, 0x1, [
    (1048699534556520000000000, ⟨RootedGraphRow.ofLower (k := 4) (by decide) 0x1, by decide⟩),
    (3122191772164080000000000, ⟨RootedGraphRow.ofCutCodes (k := 4) (by decide) 0x1 0x1 0x7554 0x0, by decide⟩),
    (45750444015584, ⟨RootedGraphRow.ofMomentCodes (k := 4) (r := 1) (by decide) 0x1 [(0x4, 55260), (0x5, 31196), (0x6, 31196), (0x8, -55260), (0x9, -31196), (0xa, -31196)], by decide⟩),
    (299475938794472, ⟨RootedGraphRow.ofMomentCodes (k := 4) (r := 1) (by decide) 0x1 [(0x1, 26929), (0x2, -26929), (0x5, -37780), (0x6, 37780), (0x9, -37780), (0xa, 37780), (0xd, 37686), (0xe, -37686)], by decide⟩),
    (318795725081416, ⟨RootedGraphRow.ofMomentCodes (k := 4) (r := 1) (by decide) 0x1 [(0x1, -4123), (0x2, 4123), (0x5, 48042), (0x6, -48042), (0x9, 48042), (0xa, -48042), (0xd, -19154), (0xe, 19154)], by decide⟩),
    (1072339985695528, ⟨RootedGraphRow.ofMomentCodes (k := 4) (r := 1) (by decide) 0x1 [(0x0, 7276), (0x1, 30803), (0x2, 30803), (0x4, 46700), (0x5, -19145), (0x6, -19145), (0x8, 46700), (0x9, -19145), (0xa, -19145), (0xc, -19931), (0xd, -30202), (0xe, -30202)], by decide⟩),
    (549766637919136, ⟨RootedGraphRow.ofMomentCodes (k := 4) (r := 1) (by decide) 0x1 [(0x0, -2773), (0x1, 31280), (0x2, 31280), (0x4, 49981), (0x5, -18294), (0x6, -18294), (0x8, 49981), (0x9, -18294), (0xa, -18294), (0xc, -20229), (0xd, -25410), (0xe, -25410)], by decide⟩),
    (275055621458200, ⟨RootedGraphRow.ofMomentCodes (k := 4) (r := 1) (by decide) 0x1 [(0x1, 19255), (0x2, -19255), (0x5, -43173), (0x6, 43173), (0x9, -43173), (0xa, 43173), (0xd, 30022), (0xe, -30022)], by decide⟩)
  ]⟩

def g1 : RootedRowGroup 25 6 112 116 := ⟨4, 0xc, [
    (8803600090112520000000000, ⟨RootedGraphRow.ofLower (k := 4) (by decide) 0xc, by decide⟩),
    (1027031745552120000000000, ⟨RootedGraphRow.ofCutCodes (k := 4) (by decide) 0xc 0xf 0x117 0x0, by decide⟩),
    (2701082763636180, ⟨RootedGraphRow.ofMomentCodes (k := 4) (r := 1) (by decide) 0xc [(0x1, -14424), (0x2, 46428), (0x3, 23900), (0x4, -46428), (0x5, -45444), (0x8, 14424), (0xa, 45444), (0xc, -23900)], by decide⟩),
    (82259805518660, ⟨RootedGraphRow.ofMomentCodes (k := 4) (r := 1) (by decide) 0xc [(0x1, 45269), (0x2, -8076), (0x3, 30723), (0x4, 8076), (0x5, 44064), (0x8, -45269), (0xa, -44064), (0xc, -30723)], by decide⟩)
  ]⟩

def g2 : RootedRowGroup 25 6 112 116 := ⟨4, 0x1e, [
    (576438556194270000000000, ⟨RootedGraphRow.ofCutCodes (k := 4) (by decide) 0x1e 0xc 0xe 0x1, by decide⟩)
  ]⟩

def g3 : RootedRowGroup 25 6 112 116 := ⟨4, 0xb, [
    (6702072586440000000000, ⟨RootedGraphRow.ofCutCodes (k := 4) (by decide) 0xb 0xe 0x7 0x0, by decide⟩)
  ]⟩

def g4 : RootedRowGroup 25 6 112 116 := ⟨4, 0xd, [
    (2248170297135840000000000, ⟨RootedGraphRow.ofCutCodes (k := 4) (by decide) 0xd 0xa 0x33 0x0, by decide⟩)
  ]⟩

def g5 : RootedRowGroup 25 6 112 116 := ⟨4, 0x0, [
    (372742897279830000000000, ⟨RootedGraphRow.ofCutCodes (k := 4) (by decide) 0x0 0xf 0x17 0x0, by decide⟩)
  ]⟩

def g6 : RootedRowGroup 25 6 112 116 := ⟨4, 0x3, [
    (117051225374160000000000, ⟨RootedGraphRow.ofCutCodes (k := 4) (by decide) 0x3 0xe 0x203 0x0, by decide⟩),
    (312560388712528, ⟨RootedGraphRow.ofMomentCodes (k := 4) (r := 1) (by decide) 0x3 [(0x0, -4191), (0x1, 15117), (0x2, 22222), (0x4, 22222), (0x6, -29220), (0x8, 15746), (0x9, 11978), (0xa, -61037), (0xc, -61037), (0xe, 8363)], by decide⟩),
    (319305724726032, ⟨RootedGraphRow.ofMomentCodes (k := 4) (r := 1) (by decide) 0x3 [(0x0, 3203), (0x1, -29865), (0x2, -10318), (0x4, -10318), (0x6, 37879), (0x8, -17738), (0x9, -28003), (0xa, 55843), (0xc, 55843), (0xe, 10697)], by decide⟩),
    (326771395494368, ⟨RootedGraphRow.ofMomentCodes (k := 4) (r := 1) (by decide) 0x3 [(0x0, -13959), (0x1, 23956), (0x2, 14912), (0x4, 14912), (0x6, -33393), (0x8, 18876), (0x9, 25655), (0xa, -57664), (0xc, -57664), (0xe, 2582)], by decide⟩),
    (260743798453072, ⟨RootedGraphRow.ofMomentCodes (k := 4) (r := 1) (by decide) 0x3 [(0x0, -11613), (0x1, 31989), (0x2, 10225), (0x4, 10225), (0x6, -36625), (0x8, 6119), (0x9, 27927), (0xa, -56863), (0xc, -56863), (0xe, -2666)], by decide⟩)
  ]⟩

def tables7 : GramRows := [
  (16671674250, [(0x2, 65442), (0x3, -10785), (0x4, -65442), (0x5, 10785), (0xa, -13993), (0xe, 20129), (0x14, 13993), (0x16, -20129)]),
  (57596118657, [(0x0, 4346), (0x1, -29093), (0x2, 15092), (0x3, 4896), (0x4, 15092), (0x5, 4896), (0x6, -10822), (0x7, 4174), (0xa, -45289), (0xc, 60412), (0xd, 1980), (0xe, -11652), (0x14, -45289), (0x16, -11652), (0x1e, 21667)]),
  (185664623109, [(0x2, -48068), (0x3, 28485), (0x4, 48068), (0x5, -28485), (0xa, -39389), (0xe, -18072), (0x14, 39389), (0x16, 18072)]),
  (44082579324, [(0x0, 5672), (0x1, -8415), (0x2, 10127), (0x3, 10485), (0x4, 10127), (0x5, 10485), (0x6, -11739), (0x7, -29735), (0xa, -41237), (0xc, 10791), (0xd, 22160), (0xe, -4531), (0x14, -41237), (0x16, -4531), (0x1e, 66336)]),
  (83316881382, [(0x0, 1401), (0x1, -53125), (0x2, 7232), (0x3, -2750), (0x4, 7232), (0x5, -2750), (0x6, 13077), (0x7, -4599), (0xa, -11359), (0xc, 71555), (0xd, -27690), (0xe, 10173), (0x14, -11359), (0x16, 10173), (0x1e, 22626)]),
  (338820838314, [(0x0, -11325), (0x1, 35504), (0x2, -13183), (0x3, 7005), (0x4, -13183), (0x5, 7005), (0x6, 5091), (0x7, 12941), (0xa, 31092), (0xc, -66633), (0xd, 12196), (0xe, -6373), (0x14, 31092), (0x16, -6373), (0x1e, -36998)]),
  (58928775822, [(0x2, 67116), (0x3, -14515), (0x4, -67116), (0x5, 14515), (0xa, 16636), (0xe, 2833), (0x14, -16636), (0x16, -2833)]),
  (296927796354, [(0x0, 12417), (0x1, -37144), (0x2, 1974), (0x3, -14933), (0x4, 1974), (0x5, -14933), (0x6, 2923), (0x7, -11827), (0xa, -9511), (0xc, 78946), (0xd, -17187), (0xe, 17522), (0x14, -9511), (0x16, 17522), (0x1e, 23262)]),
  (923205343326, [(0x0, 8027), (0x1, -40635), (0x2, 10413), (0x3, -12279), (0x4, 10413), (0x5, -12279), (0x6, -3005), (0x7, 3706), (0xa, -10965), (0xc, 79511), (0xd, -29862), (0xe, 6797), (0x14, -10965), (0x16, 6797), (0x1e, 14026)])
]

def g7 : RootedRowGroup 25 6 112 116 := ⟨2, 0, gramRows 0 tables7⟩

def tables8 : GramRows := [
  (96037216947, [(0x2, 63444), (0x3, 28813), (0x4, -63444), (0x5, -28813), (0xa, -12025), (0x14, 12025)]),
  (19191210150, [(0x2, 56714), (0x3, 35935), (0x4, -56714), (0x5, -35935), (0xa, -22186), (0x14, 22186)]),
  (71709209103, [(0x0, 39056), (0x1, -5181), (0x2, -22966), (0x3, -17385), (0x4, -22966), (0x5, -17385), (0xa, -23076), (0xc, 71596), (0xd, 24442), (0x14, -23076)]),
  (6920147157, [(0x0, -81607), (0x1, 33653), (0x2, 27518), (0x3, 7800), (0x4, 27518), (0x5, 7800), (0xa, -6290), (0xc, 14293), (0xd, -16974), (0x14, -6290)]),
  (114951342093, [(0x0, -17783), (0x1, 34281), (0x2, 4013), (0x3, -12007), (0x4, 4013), (0x5, -12007), (0xa, -40934), (0xc, 59798), (0xd, 35510), (0x14, -40934)]),
  (121565587248, [(0x0, -80657), (0x1, 34642), (0x2, 20774), (0x3, 9762), (0x4, 20774), (0x5, 9762), (0xa, 6204), (0xc, 15932), (0xd, -30162), (0x14, 6204)])
]

def g8 : RootedRowGroup 25 6 112 116 := ⟨2, 1, gramRows 1 tables8⟩

def groups : List (RootedRowGroup 25 6 112 116) := [g0, g1, g2, g3, g4, g5, g6, g7, g8]

def cachedGroups (B : AdjMatrix 6) : List (CachedRootGroup B 25 112 116) :=
  let roots_0_0 := RootSource.empty B 0
  let roots_1_0 := RootSource.extend (word := 0x0) roots_0_0 (by decide +kernel)
  let roots_2_0 := RootSource.extend (word := 0x0) roots_1_0 (by decide +kernel)
  let roots_2_1 := RootSource.extend (word := 0x1) roots_1_0 (by decide +kernel)
  let roots_3_0 := RootSource.extend (word := 0x0) roots_2_0 (by decide +kernel)
  let roots_3_1 := RootSource.extend (word := 0x1) roots_2_0 (by decide +kernel)
  let roots_3_3 := RootSource.extend (word := 0x3) roots_2_0 (by decide +kernel)
  let roots_4_0 := RootSource.extend (word := 0x0) roots_3_0 (by decide +kernel)
  let roots_4_1 := RootSource.extend (word := 0x1) roots_3_0 (by decide +kernel)
  let roots_4_3 := RootSource.extend (word := 0x3) roots_3_0 (by decide +kernel)
  let roots_4_11 := RootSource.extend (word := 0xb) roots_3_0 (by decide +kernel)
  let roots_4_12 := RootSource.extend (word := 0xc) roots_3_1 (by decide +kernel)
  let roots_4_13 := RootSource.extend (word := 0xd) roots_3_1 (by decide +kernel)
  let roots_4_30 := RootSource.extend (word := 0x1e) roots_3_3 (by decide +kernel)
  [⟨g0, roots_4_1⟩, ⟨g1, roots_4_12⟩, ⟨g2, roots_4_30⟩, ⟨g3, roots_4_11⟩, ⟨g4, roots_4_13⟩, ⟨g5, roots_4_0⟩, ⟨g6, roots_4_3⟩, ⟨g7, roots_2_0⟩, ⟨g8, roots_2_1⟩]

def computedScore (word : ℕ) : ℤ :=
  let B := matrix 6 word
  cachedGroupedScoreExec B (cachedGroups B)

theorem computedScore_eq (word : ℕ) : computedScore word =
    certifiedScore ((groups.flatMap RootedRowGroup.plainRows).map fun (w, row) => (w, row.graphRow))
      (matrix 6 word) := by
  unfold computedScore
  rw [cachedGroupedScoreExec_eq, ← groupedScoreExec_eq]
  rfl

def chunk (B : AdjMatrix 6) (i : ℕ) : List (CachedRootGroup B 25 112 116) :=
  ((cachedGroups B).drop (3*i)).take 3

def scoreChunk (word i : ℕ) : ℤ :=
  let B := matrix 6 word
  cachedGroupedScoreExec B (chunk B i)

theorem sumChunks (word : ℕ) :
    (scoreChunk word 0 + scoreChunk word 1) + scoreChunk word 2 = computedScore word := by
  let B := matrix 6 word
  have hs : (chunk B 0 ++ chunk B 1) ++ chunk B 2 = cachedGroups B := rfl
  change _ = cachedGroupedScoreExec B (cachedGroups B)
  rw [← hs]
  simp only [scoreChunk, cachedGroupedScoreExec, List.map_append, List.sum_append, B]

private def emptyPart (g : RootedRowGroup 25 6 112 116) : ℤ :=
  certifiedEmptyScore (g.plainRows.map fun (w, row) => (w, row.graphRow))

set_option maxHeartbeats 0 in
private theorem empty0 : emptyPart g0 = 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem empty1 : emptyPart g1 = 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem empty2 : emptyPart g2 = 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem empty3 : emptyPart g3 = 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem empty4 : emptyPart g4 = 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem empty5 : emptyPart g5 = -27910988148313670400000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem empty6 : emptyPart g6 = 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem empty7 : emptyPart g7 = 27908277524242652505107462400 := by
  simp only [emptyPart, g7, gramRows, tables7, RootedRowGroup.plainRows, certifiedEmptyScore, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, RootedGraphRow.graphRow, RootedGraphRow.ofMomentCodes_raw_zero]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem empty8 : emptyPart g8 = 0 := by
  decide +kernel

theorem negativeEmpty : computedScore 0 < 0 := by
  rw [computedScore_eq, ← certifiedEmptyScore_eq]
  have broken : certifiedEmptyScore ((groups.flatMap RootedRowGroup.plainRows).map
        fun (w, row) => (w, row.graphRow)) = (groups.map emptyPart).sum := by
    simp only [groups, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
      certifiedEmptyScore, emptyPart, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, mul_add, add_zero]
  rw [broken]
  simp only [groups, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, empty0, empty1, empty2, empty3, empty4, empty5, empty6, empty7, empty8]
  decide +kernel

end Erdos23Certificate112To116

