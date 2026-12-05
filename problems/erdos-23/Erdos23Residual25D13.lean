import ProfileCertificate

/-! Verified coverage by minimum-degree deletion and explicit relabeling witnesses. -/

namespace Erdos23Residual25D13
open Erdos23Enumeration Erdos23Profile

private def masks1 : Array ℕ := #[
  0x0
]
private theorem covered1 : Covers 1 0 masks1.toList := covers_one

private def masks2 : Array ℕ := #[
  0x1
]
private def bridge2 : Array (List Witness) := #[
  [(1, 0, 0x10)]
]

private theorem checked2_use {begin count : ℕ}
    (h : checksLayerWindow 1 1 masks1 masks2 bridge2 begin count = true)
    (i : Fin masks1.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 1 1 masks1[i.val] masks2 (bridge2[i.val]?.getD []) :=
  checked_layer_of_window h i hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked2_0 : checksLayerWindow 1 1 masks1 masks2 bridge2 0 1 = true := by
  decide +kernel
private theorem checked2 : checksLayer 1 1 masks1 masks2 bridge2 := by
  intro i
  have hi : i.val < 1 := i.isLt
  exact checked2_use checked2_0 i ⟨by omega, by omega⟩
private theorem covered2 : Covers 2 1 masks2.toList :=
  checked_layer_indexed (n := 1) (lower := 1) (by decide) covered1 checked2

private def masks3 : Array ℕ := #[
  0x3
]
private def bridge3 : Array (List Witness) := #[
  [(1, 0, 0x210), (2, 0, 0x201)]
]

private theorem checked3_use {begin count : ℕ}
    (h : checksLayerWindow 2 2 masks2 masks3 bridge3 begin count = true)
    (i : Fin masks2.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 2 2 masks2[i.val] masks3 (bridge3[i.val]?.getD []) :=
  checked_layer_of_window h i hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked3_0 : checksLayerWindow 2 2 masks2 masks3 bridge3 0 1 = true := by
  decide +kernel
private theorem checked3 : checksLayer 2 2 masks2 masks3 bridge3 := by
  intro i
  have hi : i.val < 1 := i.isLt
  exact checked3_use checked3_0 i ⟨by omega, by omega⟩
private theorem covered3 : Covers 3 2 masks3.toList :=
  checked_layer_indexed (n := 2) (lower := 2) (by decide) covered2 checked3

private def masks4 : Array ℕ := #[
  0x33
]
private def bridge4 : Array (List Witness) := #[
  [(6, 0, 0x3210)]
]

private theorem checked4_use {begin count : ℕ}
    (h : checksLayerWindow 3 4 masks3 masks4 bridge4 begin count = true)
    (i : Fin masks3.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 3 4 masks3[i.val] masks4 (bridge4[i.val]?.getD []) :=
  checked_layer_of_window h i hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked4_0 : checksLayerWindow 3 4 masks3 masks4 bridge4 0 1 = true := by
  decide +kernel
private theorem checked4 : checksLayer 3 4 masks3 masks4 bridge4 := by
  intro i
  have hi : i.val < 1 := i.isLt
  exact checked4_use checked4_0 i ⟨by omega, by omega⟩
private theorem covered4 : Covers 4 4 masks4.toList :=
  checked_layer_indexed (n := 3) (lower := 4) (by decide) covered3 checked4

private def masks5 : Array ℕ := #[
  0x1b3
]
private def bridge5 : Array (List Witness) := #[
  [(6, 0, 0x43210), (9, 0, 0x42301)]
]

private theorem checked5_use {begin count : ℕ}
    (h : checksLayerWindow 4 6 masks4 masks5 bridge5 begin count = true)
    (i : Fin masks4.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 4 6 masks4[i.val] masks5 (bridge5[i.val]?.getD []) :=
  checked_layer_of_window h i hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked5_0 : checksLayerWindow 4 6 masks4 masks5 bridge5 0 1 = true := by
  decide +kernel
private theorem checked5 : checksLayer 4 6 masks4 masks5 bridge5 := by
  intro i
  have hi : i.val < 1 := i.isLt
  exact checked5_use checked5_0 i ⟨by omega, by omega⟩
private theorem covered5 : Covers 5 6 masks5.toList :=
  checked_layer_indexed (n := 4) (lower := 6) (by decide) covered4 checked5

private def masks6 : Array ℕ := #[
  0x19b3, 0x25b3, 0x65b3
]
private def bridge6 : Array (List Witness) := #[
  [(6, 0, 0x543210), (9, 1, 0x543210), (17, 1, 0x534210), (24, 1, 0x504213), (25, 2, 0x543210)]
]

private theorem checked6_use {begin count : ℕ}
    (h : checksLayerWindow 5 8 masks5 masks6 bridge6 begin count = true)
    (i : Fin masks5.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 5 8 masks5[i.val] masks6 (bridge6[i.val]?.getD []) :=
  checked_layer_of_window h i hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked6_0 : checksLayerWindow 5 8 masks5 masks6 bridge6 0 1 = true := by
  decide +kernel
private theorem checked6 : checksLayer 5 8 masks5 masks6 bridge6 := by
  intro i
  have hi : i.val < 1 := i.isLt
  exact checked6_use checked6_0 i ⟨by omega, by omega⟩
private theorem covered6 : Covers 6 8 masks6.toList :=
  checked_layer_indexed (n := 5) (lower := 8) (by decide) covered5 checked6

private def masks7 : Array ℕ := #[
  0x365b3, 0xce5b3
]
private def bridge7 : Array (List Witness) := #[
  [],
  [],
  [(6, 0, 0x6543210), (9, 0, 0x6452301), (17, 0, 0x6352401), (24, 0, 0x6052431), (25, 1, 0x6543210), (34, 0, 0x6243510), (36, 0, 0x6143520), (38, 1, 0x6452301)]
]

private theorem checked7_use {begin count : ℕ}
    (h : checksLayerWindow 6 11 masks6 masks7 bridge7 begin count = true)
    (i : Fin masks6.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 6 11 masks6[i.val] masks7 (bridge7[i.val]?.getD []) :=
  checked_layer_of_window h i hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked7_0 : checksLayerWindow 6 11 masks6 masks7 bridge7 0 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked7_1 : checksLayerWindow 6 11 masks6 masks7 bridge7 2 1 = true := by
  decide +kernel
private theorem checked7 : checksLayer 6 11 masks6 masks7 bridge7 := by
  intro i
  have hi : i.val < 3 := i.isLt
  by_cases h0 : i.val < 2
  · exact checked7_use checked7_0 i ⟨by omega, h0⟩
  exact checked7_use checked7_1 i ⟨by omega, by omega⟩
private theorem covered7 : Covers 7 11 masks7.toList :=
  checked_layer_indexed (n := 6) (lower := 11) (by decide) covered6 checked7

private def masks8 : Array ℕ := #[
  0x92365b3, 0xcce5b3, 0x12ce5b3, 0x32ce5b3, 0x4cce5b3, 0xccce5b3
]
private def bridge8 : Array (List Witness) := #[
  [(73, 0, 0x76543210), (81, 0, 0x76534210), (88, 0, 0x76504213)],
  [(6, 1, 0x76543210), (9, 2, 0x76543210), (17, 2, 0x76534210), (24, 2, 0x76504213), (25, 3, 0x76543210), (34, 1, 0x76243510), (36, 1, 0x76143520), (38, 4, 0x76543210), (66, 1, 0x75243610), (68, 1, 0x75143620), (70, 4, 0x75643210), (96, 1, 0x72143650), (98, 4, 0x72643510), (100, 4, 0x71643520), (102, 5, 0x76543210)]
]

private theorem checked8_use {begin count : ℕ}
    (h : checksLayerWindow 7 14 masks7 masks8 bridge8 begin count = true)
    (i : Fin masks7.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 7 14 masks7[i.val] masks8 (bridge8[i.val]?.getD []) :=
  checked_layer_of_window h i hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked8_0 : checksLayerWindow 7 14 masks7 masks8 bridge8 0 2 = true := by
  decide +kernel
private theorem checked8 : checksLayer 7 14 masks7 masks8 bridge8 := by
  intro i
  have hi : i.val < 2 := i.isLt
  exact checked8_use checked8_0 i ⟨by omega, by omega⟩
private theorem covered8 : Covers 8 14 masks8.toList :=
  checked_layer_indexed (n := 7) (lower := 14) (by decide) covered7 checked8

private def masks9 : Array ℕ := #[
  0x1932ce5b3, 0x2632ce5b3, 0x464cce5b3, 0x6ccce5b3, 0x19ccce5b3, 0x66ccce5b3
]
private def bridge9 : Array (List Witness) := #[
  [],
  [],
  [],
  [(25, 0, 0x876543210), (38, 1, 0x876543210), (70, 1, 0x875643210), (98, 1, 0x872643510), (100, 1, 0x871643520), (134, 1, 0x865743210), (162, 1, 0x862743510), (164, 1, 0x861743520), (194, 1, 0x852743610), (196, 1, 0x851743620), (224, 1, 0x821743650)],
  [(25, 1, 0x786543210), (38, 1, 0x687452301), (70, 2, 0x876543210), (98, 2, 0x876243510), (100, 2, 0x876143520), (137, 2, 0x867452301), (145, 2, 0x867352401), (152, 2, 0x867052431)],
  [(6, 3, 0x876543210), (9, 3, 0x867452301), (17, 3, 0x867352401), (24, 3, 0x867052431), (25, 4, 0x876543210), (34, 3, 0x876243510), (36, 3, 0x876143520), (38, 4, 0x867452301), (66, 3, 0x875243610), (68, 3, 0x875143620), (70, 4, 0x857462301), (96, 3, 0x872143650), (98, 4, 0x827465301), (100, 4, 0x817465302), (102, 5, 0x876543210), (129, 3, 0x864352701), (136, 3, 0x864052731), (137, 4, 0x846573210), (144, 3, 0x863052741), (145, 4, 0x836574210), (152, 4, 0x806574213), (153, 5, 0x867452301)]
]

private theorem checked9_use {begin count : ℕ}
    (h : checksLayerWindow 8 18 masks8 masks9 bridge9 begin count = true)
    (i : Fin masks8.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 8 18 masks8[i.val] masks9 (bridge9[i.val]?.getD []) :=
  checked_layer_of_window h i hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked9_0 : checksLayerWindow 8 18 masks8 masks9 bridge9 0 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked9_1 : checksLayerWindow 8 18 masks8 masks9 bridge9 2 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked9_2 : checksLayerWindow 8 18 masks8 masks9 bridge9 4 2 = true := by
  decide +kernel
private theorem checked9 : checksLayer 8 18 masks8 masks9 bridge9 := by
  intro i
  have hi : i.val < 6 := i.isLt
  by_cases h0 : i.val < 2
  · exact checked9_use checked9_0 i ⟨by omega, h0⟩
  by_cases h1 : i.val < 4
  · exact checked9_use checked9_1 i ⟨by omega, h1⟩
  exact checked9_use checked9_2 i ⟨by omega, by omega⟩
private theorem covered9 : Covers 9 18 masks9.toList :=
  checked_layer_indexed (n := 8) (lower := 18) (by decide) covered8 checked9

private def masks10 : Array ℕ := #[
  0x189464cce5b3, 0x1919ccce5b3, 0x2619ccce5b3, 0x8919ccce5b3, 0x10619ccce5b3, 0x12619ccce5b3, 0x666ccce5b3, 0x966ccce5b3, 0x1966ccce5b3, 0x2666ccce5b3,
  0x6666ccce5b3, 0x9966ccce5b3, 0x19966ccce5b3
]
private def bridge10 : Array (List Witness) := #[
  [],
  [],
  [(393, 0, 0x9876543210), (401, 0, 0x9876534210), (408, 0, 0x9876504213)],
  [],
  [(25, 1, 0x9876543210), (38, 2, 0x9876543210), (70, 2, 0x9875643210), (98, 2, 0x9872643510), (100, 2, 0x9871643520), (137, 3, 0x9876543210), (145, 3, 0x9876534210), (152, 3, 0x9876504213), (262, 4, 0x9876543210), (290, 4, 0x9876243510), (292, 4, 0x9876143520), (294, 5, 0x9876543210), (322, 4, 0x9875243610), (324, 4, 0x9875143620), (326, 5, 0x9875643210), (352, 4, 0x9872143650), (354, 5, 0x9872643510), (356, 5, 0x9871643520)],
  [(6, 6, 0x9876543210), (9, 7, 0x9876543210), (17, 7, 0x9876534210), (24, 7, 0x9876504213), (25, 8, 0x9876543210), (34, 6, 0x9876243510), (36, 6, 0x9876143520), (38, 9, 0x9876543210), (66, 6, 0x9875243610), (68, 6, 0x9875143620), (70, 9, 0x9875643210), (96, 6, 0x9872143650), (98, 9, 0x9872643510), (100, 9, 0x9871643520), (102, 10, 0x9876543210), (129, 7, 0x9846537210), (136, 7, 0x9846507213), (137, 8, 0x9846573210), (144, 7, 0x9836507214), (145, 8, 0x9836574210), (152, 8, 0x9806574213), (153, 11, 0x9876543210), (257, 7, 0x9746538210), (264, 7, 0x9746508213), (265, 8, 0x9746583210), (272, 7, 0x9736508214), (273, 8, 0x9736584210), (280, 8, 0x9706584213), (281, 11, 0x9786543210), (384, 7, 0x9436508217), (385, 8, 0x9436587210), (392, 8, 0x9406587213), (393, 11, 0x9486573210), (400, 8, 0x9306587214), (401, 11, 0x9386574210), (408, 11, 0x9086574213), (409, 12, 0x9876543210)]
]

private theorem checked10_use {begin count : ℕ}
    (h : checksLayerWindow 9 22 masks9 masks10 bridge10 begin count = true)
    (i : Fin masks9.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 9 22 masks9[i.val] masks10 (bridge10[i.val]?.getD []) :=
  checked_layer_of_window h i hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked10_0 : checksLayerWindow 9 22 masks9 masks10 bridge10 0 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked10_1 : checksLayerWindow 9 22 masks9 masks10 bridge10 2 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked10_2 : checksLayerWindow 9 22 masks9 masks10 bridge10 4 2 = true := by
  decide +kernel
private theorem checked10 : checksLayer 9 22 masks9 masks10 bridge10 := by
  intro i
  have hi : i.val < 6 := i.isLt
  by_cases h0 : i.val < 2
  · exact checked10_use checked10_0 i ⟨by omega, h0⟩
  by_cases h1 : i.val < 4
  · exact checked10_use checked10_1 i ⟨by omega, h1⟩
  exact checked10_use checked10_2 i ⟨by omega, by omega⟩
private theorem covered10 : Covers 10 22 masks10.toList :=
  checked_layer_indexed (n := 9) (lower := 22) (by decide) covered9 checked10

def masks11 : Array ℕ := #[
  0xcd89464cce5b3, 0x32389464cce5b3, 0x60c1919ccce5b3, 0x332619ccce5b3, 0x8d2619ccce5b3, 0xcd2619ccce5b3, 0x2852619ccce5b3, 0x28d2619ccce5b3, 0x321966ccce5b3, 0x4c1966ccce5b3,
  0x1121966ccce5b3, 0x3021966ccce5b3, 0x40c1966ccce5b3, 0x7001966ccce5b3, 0x4c2666ccce5b3, 0x8c2666ccce5b3, 0x4122666ccce5b3, 0xc6666ccce5b3, 0x126666ccce5b3, 0x326666ccce5b3,
  0x4c6666ccce5b3, 0xcc6666ccce5b3, 0x1326666ccce5b3, 0xc9966ccce5b3, 0x329966ccce5b3, 0x2029966ccce5b3, 0x2129966ccce5b3, 0x2329966ccce5b3, 0x6009966ccce5b3, 0x39966ccce5b3,
  0xd9966ccce5b3, 0x339966ccce5b3, 0xcd9966ccce5b3, 0x3339966ccce5b3
]
private def bridge11 : Array (List Witness) := #[
  [(102, 0, 0xa9876543210), (153, 0, 0xa8967452301), (281, 0, 0xa7958462301), (393, 0, 0xa4658792301), (401, 1, 0xa9876543210), (408, 1, 0xa9876540213), (550, 0, 0xa6849573210), (582, 0, 0xa5749683210), (610, 1, 0xa8967452301), (612, 1, 0xa8967451302)],
  [(774, 2, 0xa9876543210), (802, 2, 0xa9876243510), (804, 2, 0xa9876143520), (834, 2, 0xa9875243610), (836, 2, 0xa9875143620), (864, 2, 0xa9872143650)],
  [],
  [(774, 0, 0x6a987452301), (802, 0, 0x6a987425301), (804, 0, 0x6a987415302), (834, 0, 0x5a987426301), (836, 0, 0x5a987416302), (864, 0, 0x2a987416305)],
  [(537, 2, 0x9a876543210), (649, 0, 0x69a87452301), (657, 0, 0x69a87352401), (664, 0, 0x69a87052431)],
  [(25, 3, 0xa9876543210), (38, 3, 0xa8967452301), (70, 4, 0xa9876543210), (98, 4, 0xa9876243510), (100, 4, 0xa9876143520), (102, 5, 0xa9876543210), (137, 4, 0xa8967452301), (145, 4, 0xa8967352401), (152, 4, 0xa8967052431), (153, 5, 0xa8967452301), (262, 4, 0xa7698543210), (290, 4, 0xa7698243510), (292, 4, 0xa7698143520), (294, 5, 0xa7698543210), (322, 6, 0xa9876543210), (324, 6, 0xa9876543120), (326, 7, 0xa9876543210), (352, 6, 0xa9876243150), (354, 7, 0xa9876243510), (356, 7, 0xa9876143520), (521, 4, 0xa6789452301), (529, 4, 0xa6789352401), (536, 4, 0xa6789052431), (537, 5, 0xa6789452301), (641, 6, 0xa8967452301), (648, 6, 0xa8967452031), (649, 7, 0xa8967452301), (656, 6, 0xa8967352041), (657, 7, 0xa8967352401), (664, 7, 0xa8967052431)],
  [],
  [],
  [(25, 8, 0xa9876543210), (38, 9, 0xa9876543210), (70, 9, 0xa9875643210), (98, 9, 0xa9872643510), (100, 9, 0xa9871643520), (137, 10, 0xa9876543210), (145, 10, 0xa9876534210), (152, 10, 0xa9876504213), (265, 10, 0xa9786543210), (273, 10, 0xa9786534210), (280, 10, 0xa9786504213), (385, 11, 0xa9876543210), (392, 11, 0xa9876540213), (400, 11, 0xa9876530214), (518, 12, 0xa9876543210), (546, 12, 0xa9876243510), (548, 12, 0xa9876143520), (550, 5, 0x8a976543210), (578, 12, 0xa9875243610), (580, 12, 0xa9875143620), (582, 5, 0x8a975643210), (608, 12, 0xa9872143650), (610, 5, 0x8a972643510), (612, 5, 0x8a971643520), (896, 13, 0xa9876543210)],
  [(25, 9, 0x9a876543210), (38, 14, 0xa9876543210), (70, 15, 0xa9876543210), (98, 15, 0xa9876243510), (100, 15, 0xa9876143520), (137, 9, 0x9a846573210), (145, 9, 0x9a836574210), (152, 9, 0x9a806574213), (265, 9, 0x9a746583210), (273, 9, 0x9a736584210), (280, 9, 0x9a706584213), (385, 9, 0x9a436587210), (392, 9, 0x9a406587213), (400, 9, 0x9a306587214), (521, 16, 0xa9876543210), (529, 16, 0xa9876534210), (536, 16, 0xa9876504213), (537, 5, 0x89a76543210), (641, 16, 0xa9846537210), (648, 16, 0xa9846507213), (649, 5, 0x89a46573210), (656, 16, 0xa9836507214), (657, 5, 0x89a36574210), (664, 5, 0x89a06574213), (769, 16, 0xa9746538210), (776, 16, 0xa9746508213), (777, 5, 0x79a46583210), (784, 16, 0xa9736508214), (785, 5, 0x79a36584210), (792, 5, 0x79a06584213), (896, 16, 0xa9436508217), (897, 5, 0x49a36587210), (904, 5, 0x49a06587213), (912, 5, 0x39a06587214)],
  [(6, 17, 0xa9876543210), (9, 18, 0xa9876543210), (17, 18, 0xa9876534210), (24, 18, 0xa9876504213), (25, 19, 0xa9876543210), (34, 17, 0xa9876243510), (36, 17, 0xa9876143520), (38, 20, 0xa9876543210), (66, 17, 0xa9875243610), (68, 17, 0xa9875143620), (70, 20, 0xa9875643210), (96, 17, 0xa9872143650), (98, 20, 0xa9872643510), (100, 20, 0xa9871643520), (102, 21, 0xa9876543210), (129, 18, 0xa9846537210), (136, 18, 0xa9846507213), (137, 19, 0xa9846573210), (144, 18, 0xa9836507214), (145, 19, 0xa9836574210), (152, 19, 0xa9806574213), (153, 22, 0xa9876543210), (257, 18, 0xa9746538210), (264, 18, 0xa9746508213), (265, 19, 0xa9746583210), (272, 18, 0xa9736508214), (273, 19, 0xa9736584210), (280, 19, 0xa9706584213), (281, 22, 0xa9786543210), (384, 18, 0xa9436508217), (385, 19, 0xa9436587210), (392, 19, 0xa9406587213), (393, 22, 0xa9486573210), (400, 19, 0xa9306587214), (401, 22, 0xa9386574210), (408, 22, 0xa9086574213), (513, 18, 0xa8746539210), (520, 18, 0xa8746509213), (521, 19, 0xa8746593210), (528, 18, 0xa8736509214), (529, 19, 0xa8736594210), (536, 19, 0xa8706594213), (537, 22, 0xa8796543210), (640, 18, 0xa8436509217), (641, 19, 0xa8436597210), (648, 19, 0xa8406597213), (649, 22, 0xa8496573210), (656, 19, 0xa8306597214), (657, 22, 0xa8396574210), (664, 22, 0xa8096574213), (768, 18, 0xa7436509218), (769, 19, 0xa7436598210), (776, 19, 0xa7406598213), (777, 22, 0xa7496583210), (784, 19, 0xa7306598214), (785, 22, 0xa7396584210), (792, 22, 0xa7096584213), (896, 19, 0xa4306598217), (897, 22, 0xa4396587210), (904, 22, 0xa4096587213), (912, 22, 0xa3096587214)],
  [(6, 23, 0xa9876543210), (9, 23, 0xa8967452301), (17, 23, 0xa8967352401), (24, 23, 0xa8967052431), (25, 24, 0xa9876543210), (34, 23, 0xa9876243510), (36, 23, 0xa9876143520), (38, 24, 0xa8967452301), (66, 23, 0xa9875243610), (68, 23, 0xa9875143620), (70, 24, 0xa8957462301), (96, 23, 0xa9872143650), (98, 24, 0xa8927465301), (100, 24, 0xa8917465302), (102, 22, 0x9a876543210), (129, 23, 0xa8964352701), (136, 23, 0xa8964052731), (137, 24, 0xa9846573210), (144, 23, 0xa8963052741), (145, 24, 0xa9836574210), (152, 24, 0xa9806574213), (153, 22, 0x8a967452301), (257, 25, 0xa9876543210), (264, 25, 0xa9876540213), (265, 26, 0xa9876543210), (272, 25, 0xa9876530214), (273, 26, 0xa9876534210), (280, 26, 0xa9876504213), (281, 27, 0xa9876543210), (384, 25, 0xa9846530217), (385, 26, 0xa9846537210), (392, 26, 0xa9846507213), (393, 27, 0xa9846573210), (400, 26, 0xa9836507214), (401, 27, 0xa9836574210), (408, 27, 0xa9806574213), (514, 25, 0xa8967452301), (516, 25, 0xa8967451302), (518, 26, 0xa8967452301), (544, 25, 0xa8967421305), (546, 26, 0xa8967425301), (548, 26, 0xa8967415302), (550, 27, 0xa8967452301), (576, 25, 0xa8957421306), (578, 26, 0xa8957426301), (580, 26, 0xa8957416302), (582, 27, 0xa8957462301), (608, 26, 0xa8927416305), (610, 27, 0xa8927465301), (612, 27, 0xa8917465302), (768, 28, 0xa9876543210)],
  [(1, 29, 0xa9876543210), (2, 29, 0xa8967452301), (4, 29, 0xa8967451302), (6, 30, 0xa9876543210), (8, 29, 0xa9876540213), (9, 30, 0xa8967452301), (16, 29, 0xa9876530214), (17, 30, 0xa8967352401), (24, 30, 0xa8967052431), (25, 31, 0xa9876543210), (32, 29, 0xa8967421305), (34, 30, 0xa9876243510), (36, 30, 0xa9876143520), (38, 31, 0xa8967452301), (64, 29, 0xa8957421306), (66, 30, 0xa9875243610), (68, 30, 0xa9875143620), (70, 31, 0xa8957462301), (96, 30, 0xa9872143650), (98, 31, 0xa8927465301), (100, 31, 0xa8917465302), (102, 32, 0xa9876543210), (128, 29, 0xa9846530217), (129, 30, 0xa8964352701), (136, 30, 0xa8964052731), (137, 31, 0xa9846573210), (144, 30, 0xa8963052741), (145, 31, 0xa9836574210), (152, 31, 0xa9806574213), (153, 32, 0xa8967452301), (256, 29, 0xa9746530218), (257, 30, 0xa7964352801), (264, 30, 0xa7964052831), (265, 31, 0xa9746583210), (272, 30, 0xa7963052841), (273, 31, 0xa9736584210), (280, 31, 0xa9706584213), (281, 32, 0xa7968452301), (384, 30, 0xa4963052871), (385, 31, 0xa9436587210), (392, 31, 0xa9406587213), (393, 32, 0xa4968752301), (400, 31, 0xa9306587214), (401, 32, 0xa3968752401), (408, 32, 0xa0968752431), (409, 33, 0xa9876543210), (512, 29, 0xa8657421309), (514, 30, 0xa6875243910), (516, 30, 0xa6875143920), (518, 31, 0xa8657492301), (544, 30, 0xa6872143950), (546, 31, 0xa8627495301), (548, 31, 0xa8617495302), (550, 32, 0xa6879543210), (576, 30, 0xa5872143960), (578, 31, 0xa8527496301), (580, 31, 0xa8517496302), (582, 32, 0xa5879643210), (608, 31, 0xa8217496305), (610, 32, 0xa2879643510), (612, 32, 0xa1879643520), (614, 33, 0xa8967452301)]
]

private theorem checked11_use {begin count : ℕ}
    (h : checksLayerWindow 10 26 masks10 masks11 bridge11 begin count = true)
    (i : Fin masks10.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 10 26 masks10[i.val] masks11 (bridge11[i.val]?.getD []) :=
  checked_layer_of_window h i hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked11_0 : checksLayerWindow 10 26 masks10 masks11 bridge11 0 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked11_1 : checksLayerWindow 10 26 masks10 masks11 bridge11 2 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked11_2 : checksLayerWindow 10 26 masks10 masks11 bridge11 4 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked11_3 : checksLayerWindow 10 26 masks10 masks11 bridge11 6 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked11_4 : checksLayerWindow 10 26 masks10 masks11 bridge11 8 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked11_5 : checksLayerWindow 10 26 masks10 masks11 bridge11 10 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked11_6 : checksLayerWindow 10 26 masks10 masks11 bridge11 12 1 = true := by
  decide +kernel
private theorem checked11 : checksLayer 10 26 masks10 masks11 bridge11 := by
  intro i
  have hi : i.val < 13 := i.isLt
  by_cases h0 : i.val < 2
  · exact checked11_use checked11_0 i ⟨by omega, h0⟩
  by_cases h1 : i.val < 4
  · exact checked11_use checked11_1 i ⟨by omega, h1⟩
  by_cases h2 : i.val < 6
  · exact checked11_use checked11_2 i ⟨by omega, h2⟩
  by_cases h3 : i.val < 8
  · exact checked11_use checked11_3 i ⟨by omega, h3⟩
  by_cases h4 : i.val < 10
  · exact checked11_use checked11_4 i ⟨by omega, h4⟩
  by_cases h5 : i.val < 12
  · exact checked11_use checked11_5 i ⟨by omega, h5⟩
  exact checked11_use checked11_6 i ⟨by omega, by omega⟩
theorem covered11 : Covers 11 26 masks11.toList :=
  checked_layer_indexed (n := 10) (lower := 26) (by decide) covered10 checked11

private def certs : Array (ℤ × List (Row 11 × ℕ)) := #[
  (-1, [(.cut 0x266, 1)]),
  (-1, [(.cut 0x199, 1)]),
  (-6, [(.cut 0x366, 3), (.cut 0x19, 2)]),
  (-1, [(.degree 7, 1), (.cut 0x299, 1)]),
  (-1, [(.degree 5, 1), (.cut 0x166, 1)]),
  (-1, [(.cut 0x166, 1)]),
  (-1, [(.degree 2, 1), (.cut 0x166, 1)]),
  (-1, [(.cut 0x166, 1)]),
  (-1, [(.degree 7, 1), (.cut 0x199, 1)]),
  (-1, [(.degree 6, 1), (.cut 0x266, 1)]),
  (-1, [(.degree 8, 1), (.cut 0x199, 1)]),
  (-6, [(.cut 0x199, 3), (.cut 0x66, 2)]),
  (-1, [(.degree 6, 1), (.cut 0x266, 1)]),
  (-2, [(.cut 0x199, 1), (.cut 0x66, 1)]),
  (-1, [(.cut 0x66, 1)]),
  (-1, [(.cut 0x66, 1)]),
  (-1, [(.degree 10, 1), (.cut 0x399, 1)]),
  (-1, [(.degree 6, 1), (.cut 0x66, 1)]),
  (-1, [(.degree 10, 1), (.cut 0x399, 1)]),
  (-1, [(.degree 10, 1), (.cut 0x399, 1)]),
  (-1, [(.cut 0x66, 1)]),
  (-1, [(.cut 0x66, 1)]),
  (-1, [(.degree 10, 1), (.cut 0x399, 1)]),
  (-1, [(.degree 10, 1), (.cut 0x266, 1)]),
  (-1, [(.degree 7, 1), (.cut 0x199, 1)]),
  (-1, [(.degree 10, 1), (.cut 0x199, 1)]),
  (-1, [(.degree 7, 1), (.cut 0x199, 1)]),
  (-1, [(.cut 0x199, 1)]),
  (-1, [(.degree 10, 1), (.cut 0x199, 1)]),
  (-1, [(.degree 10, 1), (.cut 0x199, 1)]),
  (-1, [(.degree 10, 1), (.cut 0x266, 1)]),
  (-1, [(.degree 7, 1), (.cut 0x199, 1)]),
  (-1, [(.cut 0x266, 1)]),
  (-1, [(.cut 0x199, 1)])
]
private def cutArgs (i : ℕ) : ℤ × List (Row 11 × ℕ) := certs[i]?.getD (0, [])
private def checkCutWindow (begin count : ℕ) : Bool :=
  (List.range' begin count).all fun i => verifiesBool 0 117 13 26
    (masks11[i]?.getD 0) (cutArgs i).2 (cutArgs i).1
private theorem checkedCuts_use {begin count : ℕ} (h : checkCutWindow begin count = true)
    (i : Fin masks11.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    verifies 0 117 13 26 masks11[i.val] (cutArgs i.val).2 (cutArgs i.val).1 := by
  have h' := List.all_eq_true.1 h i.val (List.mem_range'_1.2 hi)
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at h'
  exact verifies_of_bool h'
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_0 : checkCutWindow 0 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_1 : checkCutWindow 2 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_2 : checkCutWindow 4 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_3 : checkCutWindow 6 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_4 : checkCutWindow 8 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_5 : checkCutWindow 10 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_6 : checkCutWindow 12 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_7 : checkCutWindow 14 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_8 : checkCutWindow 16 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_9 : checkCutWindow 18 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_10 : checkCutWindow 20 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_11 : checkCutWindow 22 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_12 : checkCutWindow 24 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_13 : checkCutWindow 26 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_14 : checkCutWindow 28 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_15 : checkCutWindow 30 2 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_16 : checkCutWindow 32 2 = true := by
  decide +kernel
private theorem checkedCuts : ∀ i : Fin masks11.size, verifies 0 117 13 26 masks11[i.val] (cutArgs i.val).2 (cutArgs i.val).1 := by
  intro i
  have hi : i.val < 34 := i.isLt
  by_cases h0 : i.val < 2
  · exact checkedCuts_use checkedCuts_0 i ⟨by omega, h0⟩
  by_cases h1 : i.val < 4
  · exact checkedCuts_use checkedCuts_1 i ⟨by omega, h1⟩
  by_cases h2 : i.val < 6
  · exact checkedCuts_use checkedCuts_2 i ⟨by omega, h2⟩
  by_cases h3 : i.val < 8
  · exact checkedCuts_use checkedCuts_3 i ⟨by omega, h3⟩
  by_cases h4 : i.val < 10
  · exact checkedCuts_use checkedCuts_4 i ⟨by omega, h4⟩
  by_cases h5 : i.val < 12
  · exact checkedCuts_use checkedCuts_5 i ⟨by omega, h5⟩
  by_cases h6 : i.val < 14
  · exact checkedCuts_use checkedCuts_6 i ⟨by omega, h6⟩
  by_cases h7 : i.val < 16
  · exact checkedCuts_use checkedCuts_7 i ⟨by omega, h7⟩
  by_cases h8 : i.val < 18
  · exact checkedCuts_use checkedCuts_8 i ⟨by omega, h8⟩
  by_cases h9 : i.val < 20
  · exact checkedCuts_use checkedCuts_9 i ⟨by omega, h9⟩
  by_cases h10 : i.val < 22
  · exact checkedCuts_use checkedCuts_10 i ⟨by omega, h10⟩
  by_cases h11 : i.val < 24
  · exact checkedCuts_use checkedCuts_11 i ⟨by omega, h11⟩
  by_cases h12 : i.val < 26
  · exact checkedCuts_use checkedCuts_12 i ⟨by omega, h12⟩
  by_cases h13 : i.val < 28
  · exact checkedCuts_use checkedCuts_13 i ⟨by omega, h13⟩
  by_cases h14 : i.val < 30
  · exact checkedCuts_use checkedCuts_14 i ⟨by omega, h14⟩
  by_cases h15 : i.val < 32
  · exact checkedCuts_use checkedCuts_15 i ⟨by omega, h15⟩
  exact checkedCuts_use checkedCuts_16 i ⟨by omega, by omega⟩
theorem verified (word : ℕ) (h : word ∈ masks11.toList) :
    ∃ rows : List (Row 11 × ℕ), ∃ lower, verifies 0 117 13 26 word rows lower := by
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 h)
  exact ⟨_, _, checkedCuts ⟨i, hi⟩⟩

end Erdos23Residual25D13
