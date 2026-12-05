import SparseRootedProfileCut
import HighMinimumDegreeCuts
import SparseDegreeCap

/-! Verified coverage by minimum-degree deletion and explicit relabeling witnesses. -/

namespace Erdos23Residual23D12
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
  0x319b3, 0x499b3, 0x8a5b3, 0x1825b3, 0xe5b3, 0x365b3, 0xce5b3
]
private def bridge7 : Array (List Witness) := #[
  [(6, 0, 0x6543210), (9, 1, 0x6543210), (17, 1, 0x6534210), (24, 1, 0x6504213), (33, 1, 0x6435210), (40, 1, 0x6405213), (48, 1, 0x6305214)],
  [(6, 1, 0x5643210), (9, 1, 0x4652301), (17, 2, 0x6543210), (24, 2, 0x6540213), (34, 2, 0x6452301), (36, 2, 0x6451302), (48, 3, 0x6543210)],
  [(1, 4, 0x6543210), (2, 4, 0x6452301), (4, 4, 0x6451302), (6, 5, 0x6543210), (8, 4, 0x6540213), (9, 5, 0x6452301), (16, 4, 0x6530214), (17, 5, 0x6352401), (24, 5, 0x6052431), (25, 6, 0x6543210), (32, 4, 0x6421305), (34, 5, 0x6243510), (36, 5, 0x6143520), (38, 6, 0x6452301)]
]

private theorem checked7_use {begin count : ℕ}
    (h : checksLayerWindow 6 10 masks6 masks7 bridge7 begin count = true)
    (i : Fin masks6.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 6 10 masks6[i.val] masks7 (bridge7[i.val]?.getD []) :=
  checked_layer_of_window h i hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked7_0 : checksLayerWindow 6 10 masks6 masks7 bridge7 0 3 = true := by
  decide +kernel
private theorem checked7 : checksLayer 6 10 masks6 masks7 bridge7 := by
  intro i
  have hi : i.val < 3 := i.isLt
  exact checked7_use checked7_0 i ⟨by omega, by omega⟩
private theorem covered7 : Covers 7 10 masks7.toList :=
  checked_layer_indexed (n := 6) (lower := 10) (by decide) covered6 checked7

private def masks8 : Array ℕ := #[
  0xe0499b3, 0xc48a5b3, 0xc365b3, 0x12365b3, 0x44365b3, 0x82365b3, 0x92365b3, 0xc0365b3, 0x2ce5b3, 0x4ce5b3,
  0xcce5b3, 0x12ce5b3, 0x32ce5b3, 0x4cce5b3, 0xccce5b3
]
private def bridge8 : Array (List Witness) := #[
  [],
  [(112, 0, 0x76543210)],
  [(98, 1, 0x76543210), (100, 1, 0x76543120)],
  [(70, 0, 0x65743210), (73, 0, 0x64752301)],
  [],
  [(6, 2, 0x76543210), (9, 3, 0x76543210), (17, 3, 0x76534210), (24, 3, 0x76504213), (34, 4, 0x76543210), (36, 4, 0x76543120), (65, 5, 0x76543210), (72, 5, 0x76540213), (73, 6, 0x76543210), (80, 5, 0x76530214), (81, 6, 0x76534210), (88, 6, 0x76504213), (96, 7, 0x76543210)],
  [(1, 8, 0x76543210), (2, 9, 0x76543210), (4, 9, 0x76543120), (6, 10, 0x76543210), (8, 8, 0x76540213), (9, 11, 0x76543210), (16, 8, 0x76530214), (17, 11, 0x76534210), (24, 11, 0x76504213), (25, 12, 0x76543210), (32, 9, 0x76243150), (34, 10, 0x76243510), (36, 10, 0x76143520), (38, 13, 0x76543210), (64, 9, 0x75243160), (66, 10, 0x75243610), (68, 10, 0x75143620), (70, 13, 0x75643210), (96, 10, 0x72143650), (98, 13, 0x72643510), (100, 13, 0x71643520), (102, 14, 0x76543210)]
]

private theorem checked8_use {begin count : ℕ}
    (h : checksLayerWindow 7 13 masks7 masks8 bridge8 begin count = true)
    (i : Fin masks7.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 7 13 masks7[i.val] masks8 (bridge8[i.val]?.getD []) :=
  checked_layer_of_window h i hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked8_0 : checksLayerWindow 7 13 masks7 masks8 bridge8 0 7 = true := by
  decide +kernel
private theorem checked8 : checksLayer 7 13 masks7 masks8 bridge8 := by
  intro i
  have hi : i.val < 7 := i.isLt
  exact checked8_use checked8_0 i ⟨by omega, by omega⟩
private theorem covered8 : Covers 8 13 masks8.toList :=
  checked_layer_indexed (n := 7) (lower := 13) (by decide) covered7 checked8

private def masks9 : Array ℕ := #[
  0x19e0499b3, 0x46e0499b3, 0x70e0499b3, 0x19c48a5b3, 0x64c48a5b3, 0xc10c365b3, 0x692365b3, 0x1192365b3, 0x1992365b3, 0x5092365b3,
  0x5192365b3, 0x6092365b3, 0x60cce5b3, 0x90cce5b3, 0x220cce5b3, 0x600cce5b3, 0x810cce5b3, 0xa00cce5b3, 0xe00cce5b3, 0x912ce5b3,
  0x1112ce5b3, 0x8212ce5b3, 0x9012ce5b3, 0x132ce5b3, 0x232ce5b3, 0x632ce5b3, 0x932ce5b3, 0x1932ce5b3, 0x2632ce5b3, 0x14cce5b3,
  0x64cce5b3, 0x404cce5b3, 0x424cce5b3, 0x464cce5b3, 0xc04cce5b3, 0xccce5b3, 0x1ccce5b3, 0x6ccce5b3, 0x19ccce5b3, 0x66ccce5b3
]
private def bridge9 : Array (List Witness) := #[
  [(25, 0, 0x876543210), (41, 0, 0x876453210), (49, 0, 0x867305214), (56, 0, 0x867035214), (70, 1, 0x876543210), (112, 2, 0x876543210), (134, 1, 0x867305214), (137, 2, 0x547218306)],
  [(25, 3, 0x876543210), (38, 3, 0x867452301), (70, 3, 0x857362401), (98, 3, 0x824365701), (100, 4, 0x876543210), (137, 3, 0x846273510), (145, 3, 0x835274610), (152, 4, 0x867452301)],
  [(193, 5, 0x876543210), (200, 5, 0x876540213), (208, 5, 0x876530214), (224, 1, 0x485763210)],
  [(208, 0, 0x587643210), (224, 0, 0x486752301)],
  [(193, 3, 0x487652301), (200, 3, 0x487652031), (208, 3, 0x387652041)],
  [(134, 5, 0x786543210), (152, 0, 0x578604213), (162, 3, 0x478652301), (164, 3, 0x478651302)],
  [(6, 6, 0x876543210), (9, 6, 0x867452301), (17, 7, 0x876543210), (24, 7, 0x876540213), (25, 8, 0x876543210), (34, 7, 0x867452301), (36, 7, 0x867451302), (38, 8, 0x867452301), (65, 7, 0x854763210), (72, 7, 0x854760213), (73, 8, 0x854763210), (80, 9, 0x876543210), (81, 10, 0x876543210), (88, 10, 0x876540213), (96, 11, 0x876543210), (130, 7, 0x845672301), (132, 7, 0x845671302), (134, 8, 0x845672301), (144, 11, 0x854763210), (160, 9, 0x867452301), (162, 10, 0x867452301), (164, 10, 0x867451302)],
  [(134, 1, 0x475863210), (137, 0, 0x476852301), (145, 0, 0x376852401), (152, 0, 0x76852431)],
  [],
  [],
  [(6, 12, 0x876543210), (9, 13, 0x876543210), (17, 13, 0x876534210), (24, 13, 0x876504213), (34, 14, 0x876543210), (36, 14, 0x876543120), (66, 14, 0x875643210), (68, 14, 0x875643120), (96, 15, 0x876543210), (129, 16, 0x876543210), (136, 16, 0x876540213), (137, 8, 0x687543210), (144, 16, 0x876530214), (145, 8, 0x687534210), (152, 8, 0x687504213), (160, 17, 0x876543210), (192, 17, 0x875643210), (224, 18, 0x876543210)],
  [(6, 13, 0x786543210), (9, 19, 0x876543210), (17, 20, 0x876543210), (24, 20, 0x876540213), (34, 13, 0x786243510), (36, 13, 0x786143520), (66, 13, 0x785243610), (68, 13, 0x785143620), (96, 13, 0x782143650), (130, 21, 0x876543210), (132, 21, 0x876543120), (134, 8, 0x678543210), (144, 22, 0x876543210), (160, 21, 0x876243150), (162, 8, 0x678243510), (164, 8, 0x678143520), (192, 21, 0x875243160), (194, 8, 0x578243610), (196, 8, 0x578143620), (224, 8, 0x278143650)],
  [(1, 23, 0x876543210), (2, 24, 0x876543210), (4, 24, 0x876543120), (6, 25, 0x876543210), (8, 23, 0x876540213), (9, 26, 0x876543210), (16, 23, 0x876530214), (17, 26, 0x876534210), (24, 26, 0x876504213), (25, 27, 0x876543210), (32, 24, 0x876243150), (34, 25, 0x876243510), (36, 25, 0x876143520), (38, 28, 0x876543210), (64, 24, 0x875243160), (66, 25, 0x875243610), (68, 25, 0x875143620), (70, 28, 0x875643210), (96, 25, 0x872143650), (98, 28, 0x872643510), (100, 28, 0x871643520), (128, 24, 0x865243170), (130, 25, 0x865243710), (132, 25, 0x865143720), (134, 28, 0x865743210), (160, 25, 0x862143750), (162, 28, 0x862743510), (164, 28, 0x861743520), (192, 25, 0x852143760), (194, 28, 0x852743610), (196, 28, 0x851743620), (224, 28, 0x821743650)],
  [(1, 29, 0x876543210), (2, 29, 0x867452301), (4, 29, 0x867451302), (6, 30, 0x876543210), (8, 29, 0x876540213), (9, 30, 0x867452301), (16, 29, 0x876530214), (17, 30, 0x867352401), (24, 30, 0x867052431), (25, 28, 0x786543210), (32, 29, 0x867421305), (34, 30, 0x876243510), (36, 30, 0x876143520), (38, 28, 0x687452301), (64, 31, 0x876543210), (66, 32, 0x876543210), (68, 32, 0x876543120), (70, 33, 0x876543210), (96, 32, 0x876243150), (98, 33, 0x876243510), (100, 33, 0x876143520), (128, 31, 0x867452301), (129, 32, 0x867452301), (136, 32, 0x867452031), (137, 33, 0x867452301), (144, 32, 0x867352041), (145, 33, 0x867352401), (152, 33, 0x867052431), (192, 34, 0x876543210)],
  [(0, 35, 0x876543210), (1, 36, 0x876543210), (2, 36, 0x867452301), (4, 36, 0x867451302), (6, 37, 0x876543210), (8, 36, 0x876540213), (9, 37, 0x867452301), (16, 36, 0x876530214), (17, 37, 0x867352401), (24, 37, 0x867052431), (25, 38, 0x876543210), (32, 36, 0x867421305), (34, 37, 0x876243510), (36, 37, 0x876143520), (38, 38, 0x867452301), (64, 36, 0x857421306), (66, 37, 0x875243610), (68, 37, 0x875143620), (70, 38, 0x857462301), (96, 37, 0x872143650), (98, 38, 0x827465301), (100, 38, 0x817465302), (102, 39, 0x876543210), (128, 36, 0x846530217), (129, 37, 0x864352701), (136, 37, 0x864052731), (137, 38, 0x846573210), (144, 37, 0x863052741), (145, 38, 0x836574210), (152, 38, 0x806574213), (153, 39, 0x867452301)]
]

private theorem checked9_use {begin count : ℕ}
    (h : checksLayerWindow 8 16 masks8 masks9 bridge9 begin count = true)
    (i : Fin masks8.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 8 16 masks8[i.val] masks9 (bridge9[i.val]?.getD []) :=
  checked_layer_of_window h i hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked9_0 : checksLayerWindow 8 16 masks8 masks9 bridge9 0 8 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked9_1 : checksLayerWindow 8 16 masks8 masks9 bridge9 8 7 = true := by
  decide +kernel
private theorem checked9 : checksLayer 8 16 masks8 masks9 bridge9 := by
  intro i
  have hi : i.val < 15 := i.isLt
  by_cases h0 : i.val < 8
  · exact checked9_use checked9_0 i ⟨by omega, h0⟩
  exact checked9_use checked9_1 i ⟨by omega, by omega⟩
private theorem covered9 : Covers 9 16 masks9.toList :=
  checked_layer_indexed (n := 8) (lower := 16) (by decide) covered8 checked9

def masks10 : Array ℕ := #[
  0x18970e0499b3, 0x19864c48a5b3, 0x191992365b3, 0x261992365b3, 0x491992365b3, 0x511992365b3, 0x861992365b3, 0xa21992365b3, 0x1221992365b3, 0x1601992365b3,
  0x1a01992365b3, 0x585192365b3, 0xa25192365b3, 0x1a05192365b3, 0x1a25192365b3, 0x19e00cce5b3, 0x26e00cce5b3, 0xe0e00cce5b3, 0x61932ce5b3, 0x91932ce5b3,
  0x191932ce5b3, 0x261932ce5b3, 0x62632ce5b3, 0x92632ce5b3, 0x262632ce5b3, 0x422632ce5b3, 0x462632ce5b3, 0xc02632ce5b3, 0xc22632ce5b3, 0x1012632ce5b3,
  0x1092632ce5b3, 0x1402632ce5b3, 0x1c02632ce5b3, 0x1c0064cce5b3, 0x181424cce5b3, 0x6464cce5b3, 0x9464cce5b3, 0x22464cce5b3, 0x60464cce5b3, 0x62464cce5b3,
  0x81464cce5b3, 0x89464cce5b3, 0xc0464cce5b3, 0x180464cce5b3, 0x181464cce5b3, 0x189464cce5b3, 0x606ccce5b3, 0x906ccce5b3, 0x2206ccce5b3, 0x6006ccce5b3,
  0x10106ccce5b3, 0x10906ccce5b3, 0x12006ccce5b3, 0x16006ccce5b3, 0x119ccce5b3, 0x219ccce5b3, 0x619ccce5b3, 0x919ccce5b3, 0x1919ccce5b3, 0x2619ccce5b3,
  0x8019ccce5b3, 0x8119ccce5b3, 0x8919ccce5b3, 0x10019ccce5b3, 0x10219ccce5b3, 0x10619ccce5b3, 0x12619ccce5b3, 0x18019ccce5b3, 0x66ccce5b3, 0x166ccce5b3,
  0x266ccce5b3, 0x666ccce5b3, 0x966ccce5b3, 0x1966ccce5b3, 0x2666ccce5b3, 0x6666ccce5b3, 0x9966ccce5b3, 0x19966ccce5b3
]
private def bridge10 : Array (List Witness) := #[
  [],
  [],
  [(393, 0, 0x9876543210)],
  [],
  [(408, 1, 0x9876543210)],
  [],
  [],
  [],
  [(25, 2, 0x9876543210), (38, 3, 0x9876543210), (73, 4, 0x9876543210), (81, 5, 0x9876543210), (88, 5, 0x9876540213), (134, 6, 0x9876543210), (162, 7, 0x9876543210), (164, 7, 0x9876543120), (262, 3, 0x9576843210), (290, 8, 0x9876543210), (292, 8, 0x9876543120), (352, 9, 0x9876543210), (386, 7, 0x9576843210), (388, 7, 0x9576843120), (416, 10, 0x9876543210)],
  [],
  [(25, 5, 0x8976543210), (38, 7, 0x8967452301), (73, 5, 0x8954763210), (81, 5, 0x7953864210), (88, 11, 0x9876543210), (134, 7, 0x8945672301), (162, 12, 0x9876543210), (164, 12, 0x9876543120), (262, 7, 0x7935682401), (290, 12, 0x9786534210), (292, 12, 0x9786534120), (386, 12, 0x9584736210), (388, 12, 0x9584736120), (416, 13, 0x9876543210), (418, 14, 0x9876543210), (420, 14, 0x9876543120)],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(25, 15, 0x9876543210), (38, 16, 0x9876543210), (70, 16, 0x9875643210), (98, 16, 0x9782143650), (100, 16, 0x9781243650), (137, 9, 0x8697543210), (145, 9, 0x8697534210), (152, 9, 0x8697504213), (224, 17, 0x9876543210), (262, 17, 0x9782143650), (265, 9, 0x7298143650), (273, 9, 0x7298134650), (280, 9, 0x7298104653)],
  [],
  [],
  [],
  [],
  [],
  [],
  [(265, 2, 0x7698543210), (273, 2, 0x7698534210), (280, 2, 0x7698504213), (352, 15, 0x7986543210), (416, 15, 0x6987543210), (448, 15, 0x5987643210)],
  [(262, 2, 0x7689543210), (290, 2, 0x7689243510), (292, 2, 0x7689143520), (322, 2, 0x7589243610), (324, 2, 0x7589143620), (352, 2, 0x7289143650), (386, 2, 0x6589243710), (388, 2, 0x6589143720), (416, 2, 0x6289143750), (448, 2, 0x5289143760)],
  [(6, 18, 0x9876543210), (9, 19, 0x9876543210), (17, 19, 0x9876534210), (24, 19, 0x9876504213), (25, 20, 0x9876543210), (34, 18, 0x9876243510), (36, 18, 0x9876143520), (38, 21, 0x9876543210), (66, 18, 0x9875243610), (68, 18, 0x9875143620), (70, 21, 0x9875643210), (96, 18, 0x9872143650), (98, 21, 0x9872643510), (100, 21, 0x9871643520), (130, 18, 0x9865243710), (132, 18, 0x9865143720), (134, 21, 0x9865743210), (160, 18, 0x9862143750), (162, 21, 0x9862743510), (164, 21, 0x9861743520), (192, 18, 0x9852143760), (194, 21, 0x9852743610), (196, 21, 0x9851743620), (224, 21, 0x9821743650), (258, 18, 0x9765243810), (260, 18, 0x9765143820), (262, 21, 0x9765843210), (288, 18, 0x9762143850), (290, 21, 0x9762843510), (292, 21, 0x9761843520), (320, 18, 0x9752143860), (322, 21, 0x9752843610), (324, 21, 0x9751843620), (352, 21, 0x9721843650), (384, 18, 0x9652143870), (386, 21, 0x9652843710), (388, 21, 0x9651843720), (416, 21, 0x9621843750), (448, 21, 0x9521843760)],
  [(6, 22, 0x9876543210), (9, 23, 0x9876543210), (17, 23, 0x9876534210), (24, 23, 0x9876504213), (25, 21, 0x8976543210), (34, 22, 0x9876243510), (36, 22, 0x9876143520), (38, 24, 0x9876543210), (66, 25, 0x9876543210), (68, 25, 0x9876543120), (70, 26, 0x9876543210), (96, 25, 0x9876243150), (98, 26, 0x9876243510), (100, 26, 0x9876143520), (130, 25, 0x9867543210), (132, 25, 0x9867543120), (134, 26, 0x9867543210), (160, 25, 0x9867243150), (162, 26, 0x9867243510), (164, 26, 0x9867143520), (192, 27, 0x9876543210), (194, 28, 0x9876543210), (196, 28, 0x9876543120), (224, 28, 0x9876243150), (257, 29, 0x9876543210), (264, 29, 0x9876540213), (265, 30, 0x9876543210), (272, 29, 0x9876530214), (273, 30, 0x9876534210), (280, 30, 0x9876504213), (320, 31, 0x9876543210), (384, 31, 0x9867543210), (448, 32, 0x9876543210)],
  [],
  [(265, 3, 0x7698543210), (273, 3, 0x7698534210), (280, 3, 0x7698504213), (352, 16, 0x7986543210), (385, 8, 0x6489352701), (392, 8, 0x6489052731), (400, 8, 0x6389052741), (448, 33, 0x9876543210)],
  [],
  [(265, 8, 0x7598243610), (273, 8, 0x7598234610), (280, 8, 0x7598204613), (292, 16, 0x7896143520), (385, 34, 0x9876543210), (392, 34, 0x8967452031), (400, 34, 0x8967352041)],
  [(6, 35, 0x9876543210), (9, 36, 0x9876543210), (17, 36, 0x9876534210), (24, 36, 0x9876504213), (25, 26, 0x8796543210), (34, 37, 0x9876543210), (36, 37, 0x9876543120), (38, 30, 0x8697452301), (66, 37, 0x9785643210), (68, 37, 0x9785643120), (70, 30, 0x7598462301), (96, 38, 0x9876543210), (98, 39, 0x9876543210), (100, 39, 0x9876543120), (129, 40, 0x9876543210), (136, 40, 0x9876540213), (137, 41, 0x9876543210), (144, 40, 0x9876530214), (145, 41, 0x9876534210), (152, 41, 0x9876504213), (192, 42, 0x9876543210), (257, 40, 0x9785643210), (264, 40, 0x9785640213), (265, 41, 0x9785643210), (272, 40, 0x9785630214), (273, 41, 0x9785634210), (280, 41, 0x9785604213), (288, 42, 0x9785643210), (384, 43, 0x9876543210), (385, 44, 0x9876543210), (392, 44, 0x9876540213), (393, 45, 0x9876543210), (400, 44, 0x9876530214), (401, 45, 0x9876534210), (408, 45, 0x9876504213)],
  [(262, 33, 0x8976543210), (265, 33, 0x8967452301), (273, 33, 0x8967352401), (280, 33, 0x8967052431), (290, 33, 0x8976243510), (292, 33, 0x8976143520)],
  [],
  [],
  [(6, 46, 0x9876543210), (9, 47, 0x9876543210), (17, 47, 0x9876534210), (24, 47, 0x9876504213), (34, 48, 0x9876543210), (36, 48, 0x9876543120), (66, 48, 0x9875643210), (68, 48, 0x9875643120), (96, 49, 0x9876543210), (129, 47, 0x9846537210), (136, 47, 0x9846507213), (144, 47, 0x9836507214), (257, 50, 0x9876543210), (264, 50, 0x9876540213), (265, 51, 0x9876543210), (272, 50, 0x9876530214), (273, 51, 0x9876534210), (280, 51, 0x9876504213), (288, 52, 0x9876543210), (320, 52, 0x9875643210), (352, 53, 0x9876543210), (384, 50, 0x9846530217), (385, 51, 0x9846537210), (392, 51, 0x9846507213), (400, 51, 0x9836507214)],
  [(1, 54, 0x9876543210), (2, 55, 0x9876543210), (4, 55, 0x9876543120), (6, 56, 0x9876543210), (8, 54, 0x9876540213), (9, 57, 0x9876543210), (16, 54, 0x9876530214), (17, 57, 0x9876534210), (24, 57, 0x9876504213), (25, 58, 0x9876543210), (32, 55, 0x9876243150), (34, 56, 0x9876243510), (36, 56, 0x9876143520), (38, 59, 0x9876543210), (64, 55, 0x9875243160), (66, 56, 0x9875243610), (68, 56, 0x9875143620), (70, 59, 0x9875643210), (96, 56, 0x9872143650), (98, 59, 0x9872643510), (100, 59, 0x9871643520), (128, 60, 0x9876543210), (129, 61, 0x9876543210), (136, 61, 0x9876540213), (137, 62, 0x9876543210), (144, 61, 0x9876530214), (145, 62, 0x9876534210), (152, 62, 0x9876504213), (256, 63, 0x9876543210), (258, 64, 0x9876543210), (260, 64, 0x9876543120), (262, 65, 0x9876543210), (288, 64, 0x9876243150), (290, 65, 0x9876243510), (292, 65, 0x9876143520), (294, 66, 0x9876543210), (320, 64, 0x9875243160), (322, 65, 0x9875243610), (324, 65, 0x9875143620), (326, 66, 0x9875643210), (352, 65, 0x9872143650), (354, 66, 0x9872643510), (356, 66, 0x9871643520), (384, 67, 0x9876543210)],
  [(0, 68, 0x9876543210), (1, 69, 0x9876543210), (2, 70, 0x9876543210), (4, 70, 0x9876543120), (6, 71, 0x9876543210), (8, 69, 0x9876540213), (9, 72, 0x9876543210), (16, 69, 0x9876530214), (17, 72, 0x9876534210), (24, 72, 0x9876504213), (25, 73, 0x9876543210), (32, 70, 0x9876243150), (34, 71, 0x9876243510), (36, 71, 0x9876143520), (38, 74, 0x9876543210), (64, 70, 0x9875243160), (66, 71, 0x9875243610), (68, 71, 0x9875143620), (70, 74, 0x9875643210), (96, 71, 0x9872143650), (98, 74, 0x9872643510), (100, 74, 0x9871643520), (102, 75, 0x9876543210), (128, 69, 0x9846530217), (129, 72, 0x9846537210), (136, 72, 0x9846507213), (137, 73, 0x9846573210), (144, 72, 0x9836507214), (145, 73, 0x9836574210), (152, 73, 0x9806574213), (153, 76, 0x9876543210), (256, 69, 0x9746530218), (257, 72, 0x9746538210), (264, 72, 0x9746508213), (265, 73, 0x9746583210), (272, 72, 0x9736508214), (273, 73, 0x9736584210), (280, 73, 0x9706584213), (281, 76, 0x9786543210), (384, 72, 0x9436508217), (385, 73, 0x9436587210), (392, 73, 0x9406587213), (393, 76, 0x9486573210), (400, 73, 0x9306587214), (401, 76, 0x9386574210), (408, 76, 0x9086574213), (409, 77, 0x9876543210)]
]

private theorem checked10_use {begin count : ℕ}
    (h : checksLayerWindow 9 20 masks9 masks10 bridge10 begin count = true)
    (i : Fin masks9.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 9 20 masks9[i.val] masks10 (bridge10[i.val]?.getD []) :=
  checked_layer_of_window h i hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked10_0 : checksLayerWindow 9 20 masks9 masks10 bridge10 0 8 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked10_1 : checksLayerWindow 9 20 masks9 masks10 bridge10 8 8 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked10_2 : checksLayerWindow 9 20 masks9 masks10 bridge10 16 8 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked10_3 : checksLayerWindow 9 20 masks9 masks10 bridge10 24 8 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked10_4 : checksLayerWindow 9 20 masks9 masks10 bridge10 32 8 = true := by
  decide +kernel
private theorem checked10 : checksLayer 9 20 masks9 masks10 bridge10 := by
  intro i
  have hi : i.val < 40 := i.isLt
  by_cases h0 : i.val < 8
  · exact checked10_use checked10_0 i ⟨by omega, h0⟩
  by_cases h1 : i.val < 16
  · exact checked10_use checked10_1 i ⟨by omega, h1⟩
  by_cases h2 : i.val < 24
  · exact checked10_use checked10_2 i ⟨by omega, h2⟩
  by_cases h3 : i.val < 32
  · exact checked10_use checked10_3 i ⟨by omega, h3⟩
  exact checked10_use checked10_4 i ⟨by omega, by omega⟩
theorem covered10 : Covers 10 20 masks10.toList :=
  checked_layer_indexed (n := 9) (lower := 20) (by decide) covered9 checked10

private def certs : Array (ℤ × List (Row 10 × ℕ)) := #[
  (-6, [(.cut 0x39, 1), (.cut 0x246, 2), (.cut 0x186, 2)]),
  (-1, [(.cut 0x199, 1)]),
  (-1, [(.cut 0x59, 1)]),
  (-4, [(.cut 0x1a6, 1), (.cut 0x59, 2)]),
  (-1, [(.cut 0x59, 1)]),
  (-1, [(.cut 0x59, 1)]),
  (-4, [(.cut 0x1a6, 1), (.cut 0x219, 2)]),
  (-4, [(.cut 0x1a6, 1), (.cut 0x59, 2)]),
  (-2, [(.degree 7, 1), (.cut 0x1a6, 1), (.cut 0x219, 1)]),
  (-4, [(.cut 0x1a6, 1), (.cut 0x59, 2)]),
  (-4, [(.cut 0x1a6, 1), (.cut 0x219, 2)]),
  (-1, [(.cut 0x59, 1)]),
  (-5, [(.degree 9, 1), (.cut 0x1a6, 3), (.cut 0x49, 2)]),
  (-2, [(.cut 0x1a6, 1), (.cut 0x59, 1)]),
  (-1, [(.cut 0x1a6, 1)]),
  (-1, [(.cut 0x199, 1)]),
  (-2, [(.degree 6, 1), (.cut 0x66, 1), (.cut 0x299, 1)]),
  (-14, [(.cut 0x66, 5), (.cut 0x99, 4), (.cut 0x319, 2)]),
  (-2, [(.cut 0x1e6, 1), (.cut 0x19, 1)]),
  (-1, [(.cut 0x19, 1)]),
  (-1, [(.cut 0x19, 1)]),
  (-2, [(.cut 0x1e6, 1), (.cut 0x19, 1)]),
  (-4, [(.cut 0xe6, 1), (.cut 0x119, 2)]),
  (-1, [(.degree 4, 1), (.cut 0x119, 1)]),
  (-4, [(.cut 0xe6, 1), (.cut 0x219, 2)]),
  (-4, [(.cut 0xe6, 1), (.cut 0x119, 2)]),
  (-6, [(.cut 0xe6, 3), (.cut 0x19, 2)]),
  (-4, [(.cut 0xe6, 1), (.cut 0x119, 2)]),
  (-4, [(.cut 0xe6, 1), (.cut 0x119, 2)]),
  (-1, [(.degree 3, 1), (.cut 0x119, 1)]),
  (-1, [(.cut 0x119, 1)]),
  (-4, [(.cut 0xe6, 1), (.cut 0x119, 2)]),
  (-4, [(.cut 0xe6, 1), (.cut 0x119, 2)]),
  (-4, [(.cut 0x199, 1), (.cut 0x226, 2)]),
  (-5, [(.degree 9, 1), (.cut 0x199, 3), (.cut 0x46, 2)]),
  (-2, [(.cut 0x66, 1), (.cut 0x199, 1)]),
  (-2, [(.cut 0x199, 1), (.cut 0x66, 1)]),
  (-1, [(.degree 2, 1), (.cut 0x66, 1)]),
  (-1, [(.degree 1, 1), (.cut 0x66, 1)]),
  (-1, [(.cut 0x66, 1)]),
  (-2, [(.cut 0x199, 1), (.cut 0x66, 1)]),
  (-2, [(.cut 0x199, 1), (.cut 0x66, 1)]),
  (-2, [(.cut 0x66, 1), (.cut 0x199, 1)]),
  (-2, [(.cut 0x199, 1), (.cut 0x66, 1)]),
  (-2, [(.cut 0x199, 1), (.cut 0x66, 1)]),
  (-1, [(.cut 0x199, 1)]),
  (-4, [(.cut 0x66, 1), (.cut 0x199, 2)]),
  (-4, [(.cut 0x199, 2), (.cut 0x66, 1)]),
  (-6, [(.cut 0x66, 3), (.cut 0x99, 2)]),
  (-6, [(.cut 0x66, 3), (.cut 0x99, 2)]),
  (-4, [(.cut 0x199, 2), (.cut 0x66, 1)]),
  (-5, [(.degree 9, 1), (.cut 0x199, 3), (.cut 0x26, 2)]),
  (-2, [(.cut 0x66, 1), (.cut 0x99, 1)]),
  (-4, [(.cut 0x66, 1), (.cut 0x299, 2)]),
  (-2, [(.cut 0x99, 1), (.cut 0x166, 1)]),
  (-2, [(.cut 0x166, 1), (.cut 0x99, 1)]),
  (-2, [(.cut 0x166, 1), (.cut 0x99, 1)]),
  (-1, [(.degree 4, 1), (.cut 0x99, 1)]),
  (-1, [(.cut 0x99, 1)]),
  (-2, [(.cut 0x166, 1), (.cut 0x99, 1)]),
  (-2, [(.cut 0x99, 1), (.cut 0x166, 1)]),
  (-1, [(.degree 3, 1), (.cut 0x99, 1)]),
  (-1, [(.cut 0x99, 1)]),
  (-2, [(.cut 0x166, 1), (.cut 0x99, 1)]),
  (-2, [(.cut 0x166, 1), (.cut 0x99, 1)]),
  (-2, [(.cut 0x166, 1), (.cut 0x99, 1)]),
  (-1, [(.cut 0x166, 1)]),
  (-2, [(.cut 0x99, 1), (.cut 0x166, 1)]),
  (-2, [(.cut 0x66, 1), (.cut 0x199, 1)]),
  (-2, [(.cut 0x199, 1), (.cut 0x66, 1)]),
  (-2, [(.cut 0x66, 1), (.cut 0x199, 1)]),
  (-1, [(.degree 6, 1), (.cut 0x66, 1)]),
  (-2, [(.cut 0x199, 1), (.cut 0x66, 1)]),
  (-2, [(.cut 0x199, 1), (.cut 0x66, 1)]),
  (-1, [(.cut 0x66, 1)]),
  (-1, [(.cut 0x66, 1)]),
  (-1, [(.cut 0x199, 1)]),
  (-1, [(.cut 0x199, 1)])
]
private def cutArgs (i : ℕ) : ℤ × List (Row 10 × ℕ) := certs[i]?.getD (0, [])
private def checkCutWindow (begin count : ℕ) : Bool :=
  (List.range' begin count).all fun i => verifiesBool 0 106 12 20
    (masks10[i]?.getD 0) (cutArgs i).2 (cutArgs i).1
private theorem checkedCuts_use {begin count : ℕ} (h : checkCutWindow begin count = true)
    (i : Fin masks10.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    verifies 0 106 12 20 masks10[i.val] (cutArgs i.val).2 (cutArgs i.val).1 := by
  have h' := List.all_eq_true.1 h i.val (List.mem_range'_1.2 hi)
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at h'
  exact verifies_of_bool h'
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_0 : checkCutWindow 0 8 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_1 : checkCutWindow 8 8 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_2 : checkCutWindow 16 8 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_3 : checkCutWindow 24 8 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_4 : checkCutWindow 32 8 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_5 : checkCutWindow 40 8 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_6 : checkCutWindow 48 8 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_7 : checkCutWindow 56 8 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_8 : checkCutWindow 64 8 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checkedCuts_9 : checkCutWindow 72 6 = true := by
  decide +kernel
private theorem checkedCuts : ∀ i : Fin masks10.size, verifies 0 106 12 20 masks10[i.val] (cutArgs i.val).2 (cutArgs i.val).1 := by
  intro i
  have hi : i.val < 78 := i.isLt
  by_cases h0 : i.val < 8
  · exact checkedCuts_use checkedCuts_0 i ⟨by omega, h0⟩
  by_cases h1 : i.val < 16
  · exact checkedCuts_use checkedCuts_1 i ⟨by omega, h1⟩
  by_cases h2 : i.val < 24
  · exact checkedCuts_use checkedCuts_2 i ⟨by omega, h2⟩
  by_cases h3 : i.val < 32
  · exact checkedCuts_use checkedCuts_3 i ⟨by omega, h3⟩
  by_cases h4 : i.val < 40
  · exact checkedCuts_use checkedCuts_4 i ⟨by omega, h4⟩
  by_cases h5 : i.val < 48
  · exact checkedCuts_use checkedCuts_5 i ⟨by omega, h5⟩
  by_cases h6 : i.val < 56
  · exact checkedCuts_use checkedCuts_6 i ⟨by omega, h6⟩
  by_cases h7 : i.val < 64
  · exact checkedCuts_use checkedCuts_7 i ⟨by omega, h7⟩
  by_cases h8 : i.val < 72
  · exact checkedCuts_use checkedCuts_8 i ⟨by omega, h8⟩
  exact checkedCuts_use checkedCuts_9 i ⟨by omega, by omega⟩
theorem verified (word : ℕ) (h : word ∈ masks10.toList) :
    ∃ rows : List (Row 10 × ℕ), ∃ lower, verifies 0 106 12 20 word rows lower := by
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 h)
  exact ⟨_, _, checkedCuts ⟨i, hi⟩⟩

end Erdos23Residual23D12

open Finset SimpleGraph
open scoped BigOperators Classical

namespace Erdos23Catalogue

/-- The 78 checked residual types rule out a low-degree obstruction whose
maximum degree is twelve. -/
theorem cut23_of_maximum_degree_twelve (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (hE : G.edgeFinset.card ≤ 106) (v : Fin 23) (hv : G.degree v = 12)
    (hmax : ∀ x, G.degree x ≤ 12) :
    ∃ c : Fin 23 → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 38 :=
  RootedProfile.bool_cut_of_verified_residual (budget := 19) G ht v (by decide) hv hmax
    (Nat.zero_le _) hE Erdos23Residual23D12.masks10.toList
    Erdos23Residual23D12.covered10 Erdos23Residual23D12.verified

/-- The sparse 23-vertex case reduces to maximal graphs with an induced hexagon,
minimum degree between three and seven, maximum degree between six and eleven,
and between 48 and 106 edges. At maximum degree six, the minimum degree is at least five. -/
theorem sparse23_of_remaining_profiles
    (hprofile : ∀ H : SimpleGraph (Fin 23),
      Maximal (fun K : SimpleGraph (Fin 23) => K.CliqueFree 3) H →
      (∃ v, H.degree v ≤ 7) → ¬AndrasfaiStructure.NoHexagon H →
      (∀ v, 3 ≤ H.degree v) → (∃ v, 6 ≤ H.degree v) →
      ((∃ v, 7 ≤ H.degree v) ∨ ∀ v, 5 ≤ H.degree v) →
      (∀ v, H.degree v ≤ 11) → 48 ≤ H.edgeFinset.card → H.edgeFinset.card ≤ 106 →
      ∃ c : Fin 23 → Bool,
        (∑ x, ∑ y, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 38)
    (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3) (hE : G.edgeFinset.card ≤ 99) :
    ∃ c : Fin 23 → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 38 := by
  apply sparse23_of_maximal_with_hexagon _ G ht hE
  intro H hmax hlow hhex
  by_contra! hbad
  obtain ⟨v, hv⟩ := hlow
  have hcap := edges_le_106_of_sparse23_low_obstruction H hmax.1 v hv hbad
  have hbase := edges_ge_48_of_sparse23_obstruction H hmax.1 hbad
  have hD (u) := degree_le_12_of_sparse23_obstruction H hmax.1 hbad u
  have hcommon (x y) (hne : x ≠ y) (hnot : ¬H.Adj x y) :=
    exists_common_neighbor_of_maximal hmax hne hnot
  have hlowD (u) := degree_ge_three_of_sparse23_saturated_obstruction H hmax.1
    hcommon hbad u
  by_cases h12 : ∃ u, H.degree u = 12
  · obtain ⟨u, hu⟩ := h12
    obtain ⟨c, hc⟩ := cut23_of_maximum_degree_twelve H hmax.1 hcap u hu hD
    exact (not_le_of_gt (hbad c)) hc
  have h11 (u) : H.degree u ≤ 11 := by
    have hu := hD u
    have hne : H.degree u ≠ 12 := fun h => h12 ⟨u, h⟩
    omega
  have h6 := exists_degree_ge_six_of_large_odd_maximal H hmax (by decide) (by decide)
  have h7or5 : (∃ v, 7 ≤ H.degree v) ∨ ∀ v, 5 ≤ H.degree v := by
    by_cases h7 : ∃ v, 7 ≤ H.degree v
    · exact Or.inl h7
    · refine Or.inr fun u => ?_
      by_contra! hu
      have hd6 (x) : H.degree x ≤ 6 := by
        have hn : ¬7 ≤ H.degree x := fun h => h7 ⟨x, h⟩
        omega
      have hnear := card_le_one_add_degree_mul_of_maximal H hmax 6 hd6 u
      simp only [Fintype.card_fin] at hnear
      have h4 : H.degree u = 4 := by omega
      obtain ⟨c, hc⟩ := RootedProfile.cut23_of_degree_four_max_six H hmax.1 hcommon u h4 hd6
      exact (not_le_of_gt (hbad c)) hc
  obtain ⟨c, hc⟩ := hprofile H hmax ⟨v, hv⟩ hhex hlowD h6 h7or5 h11 hbase hcap
  exact (not_le_of_gt (hbad c)) hc

end Erdos23Catalogue
