import DenseEnumeration

/-! Verified coverage by minimum-degree deletion and explicit relabeling witnesses. -/

namespace FlagHosts7
open Erdos23Enumeration

private def masks1 : Array ℕ := #[
  0x0
]
private theorem covered1 : Covers 1 0 masks1.toList := covers_one

private def masks2 : Array ℕ := #[
  0x0, 0x1
]
private def bridge2 : Array (List Witness) := #[
  [(0, 0, 0x10), (1, 1, 0x10)]
]

private theorem checked2_use {begin count : ℕ}
    (h : checksLayerWindow 1 0 masks1 masks2 bridge2 begin count = true)
    (i : Fin masks1.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 1 0 masks1[i.val] masks2 (bridge2[i.val]?.getD []) :=
  checked_layer_of_window h i hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked2_0 : checksLayerWindow 1 0 masks1 masks2 bridge2 0 1 = true := by
  decide +kernel
private theorem checked2 : checksLayer 1 0 masks1 masks2 bridge2 := by
  intro i
  have hi : i.val < 1 := i.isLt
  exact checked2_use checked2_0 i ⟨by omega, by omega⟩
private theorem covered2 : Covers 2 0 masks2.toList :=
  checked_layer_indexed (n := 1) (lower := 0) (by decide) covered1 checked2

private def masks3 : Array ℕ := #[
  0x0, 0x1, 0x3
]
private def bridge3 : Array (List Witness) := #[
  [(0, 0, 0x210)],
  [(0, 1, 0x210), (1, 2, 0x210), (2, 2, 0x201)]
]

private theorem checked3_use {begin count : ℕ}
    (h : checksLayerWindow 2 0 masks2 masks3 bridge3 begin count = true)
    (i : Fin masks2.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 2 0 masks2[i.val] masks3 (bridge3[i.val]?.getD []) :=
  checked_layer_of_window h i hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked3_0 : checksLayerWindow 2 0 masks2 masks3 bridge3 0 2 = true := by
  decide +kernel
private theorem checked3 : checksLayer 2 0 masks2 masks3 bridge3 := by
  intro i
  have hi : i.val < 2 := i.isLt
  exact checked3_use checked3_0 i ⟨by omega, by omega⟩
private theorem covered3 : Covers 3 0 masks3.toList :=
  checked_layer_indexed (n := 2) (lower := 0) (by decide) covered2 checked3

private def masks4 : Array ℕ := #[
  0x0, 0x1, 0x21, 0x3, 0xb, 0x13, 0x33
]
private def bridge4 : Array (List Witness) := #[
  [(0, 0, 0x3210)],
  [(0, 1, 0x3210), (4, 2, 0x3210)],
  [(0, 3, 0x3210), (1, 4, 0x3210), (2, 5, 0x3210), (4, 5, 0x3120), (6, 6, 0x3210)]
]

private theorem checked4_use {begin count : ℕ}
    (h : checksLayerWindow 3 0 masks3 masks4 bridge4 begin count = true)
    (i : Fin masks3.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 3 0 masks3[i.val] masks4 (bridge4[i.val]?.getD []) :=
  checked_layer_of_window h i hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked4_0 : checksLayerWindow 3 0 masks3 masks4 bridge4 0 3 = true := by
  decide +kernel
private theorem checked4 : checksLayer 3 0 masks3 masks4 bridge4 := by
  intro i
  have hi : i.val < 3 := i.isLt
  exact checked4_use checked4_0 i ⟨by omega, by omega⟩
private theorem covered4 : Covers 4 0 masks4.toList :=
  checked_layer_indexed (n := 3) (lower := 0) (by decide) covered3 checked4

private def masks5 : Array ℕ := #[
  0x0, 0x1, 0x21, 0x61, 0x3, 0xb, 0x4b, 0x8b, 0x13, 0x113,
  0x313, 0x33, 0x73, 0x1b3
]
private def bridge5 : Array (List Witness) := #[
  [(0, 0, 0x43210)],
  [(0, 1, 0x43210)],
  [(0, 2, 0x43210), (1, 3, 0x43210), (2, 3, 0x43201), (4, 3, 0x41032), (8, 3, 0x41023)],
  [(0, 4, 0x43210), (8, 3, 0x24310)],
  [(0, 5, 0x43210), (1, 6, 0x43210), (2, 7, 0x43210), (4, 7, 0x43120), (8, 7, 0x42130)],
  [(0, 8, 0x43210), (1, 7, 0x34210), (2, 7, 0x24301), (4, 9, 0x43210), (8, 9, 0x42301), (12, 10, 0x43210)],
  [(0, 11, 0x43210), (1, 12, 0x43210), (2, 12, 0x42301), (4, 12, 0x41302), (6, 13, 0x43210), (8, 12, 0x40213), (9, 13, 0x42301)]
]

private theorem checked5_use {begin count : ℕ}
    (h : checksLayerWindow 4 0 masks4 masks5 bridge5 begin count = true)
    (i : Fin masks4.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 4 0 masks4[i.val] masks5 (bridge5[i.val]?.getD []) :=
  checked_layer_of_window h i hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked5_0 : checksLayerWindow 4 0 masks4 masks5 bridge5 0 4 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked5_1 : checksLayerWindow 4 0 masks4 masks5 bridge5 4 3 = true := by
  decide +kernel
private theorem checked5 : checksLayer 4 0 masks4 masks5 bridge5 := by
  intro i
  have hi : i.val < 7 := i.isLt
  by_cases h0 : i.val < 4
  · exact checked5_use checked5_0 i ⟨by omega, h0⟩
  exact checked5_use checked5_1 i ⟨by omega, by omega⟩
private theorem covered5 : Covers 5 0 masks5.toList :=
  checked_layer_indexed (n := 4) (lower := 0) (by decide) covered4 checked5

private def masks6 : Array ℕ := #[
  0x0, 0x1, 0x21, 0x4021, 0x61, 0x461, 0x861, 0x1061, 0x3, 0xb,
  0x4b, 0x44b, 0x84b, 0x8b, 0x88b, 0x108b, 0x408b, 0x13, 0x113, 0x2113,
  0x6113, 0x313, 0x713, 0x1b13, 0x33, 0x4033, 0x73, 0x473, 0x873, 0x2073,
  0x4073, 0x4873, 0x1b3, 0x5b3, 0x9b3, 0x19b3, 0x25b3, 0x65b3
]
private def bridge6 : Array (List Witness) := #[
  [(0, 0, 0x543210)],
  [(0, 1, 0x543210)],
  [(0, 2, 0x543210), (16, 3, 0x543210)],
  [(0, 4, 0x543210), (1, 5, 0x543210), (2, 6, 0x543210), (4, 7, 0x543210), (8, 7, 0x542310), (16, 6, 0x513240)],
  [(0, 8, 0x543210)],
  [(0, 9, 0x543210), (16, 5, 0x325410)],
  [(0, 10, 0x543210), (1, 11, 0x543210), (2, 12, 0x543210), (4, 12, 0x543120), (8, 12, 0x542130), (16, 12, 0x532140)],
  [(0, 13, 0x543210), (1, 12, 0x453210), (2, 14, 0x543210), (4, 15, 0x543210), (8, 15, 0x542310), (16, 16, 0x543210)],
  [(0, 17, 0x543210), (16, 6, 0x325410)],
  [(0, 18, 0x543210), (1, 15, 0x435210), (2, 16, 0x425301), (4, 16, 0x315402), (8, 19, 0x543210), (16, 19, 0x534120), (24, 20, 0x543210)],
  [(0, 21, 0x543210), (1, 22, 0x543210), (2, 22, 0x542301), (4, 22, 0x531402), (6, 23, 0x543210), (8, 22, 0x520413), (9, 23, 0x542301), (12, 23, 0x510324), (16, 22, 0x510324), (17, 23, 0x531402), (18, 23, 0x520413)],
  [(0, 24, 0x543210), (16, 25, 0x543210)],
  [(0, 26, 0x543210), (1, 27, 0x543210), (2, 28, 0x543210), (4, 28, 0x543120), (8, 29, 0x543210), (16, 30, 0x543210), (18, 31, 0x543210), (20, 31, 0x543120), (24, 23, 0x254301)],
  [(0, 32, 0x543210), (1, 33, 0x543210), (2, 34, 0x543210), (4, 34, 0x543120), (6, 35, 0x543210), (8, 33, 0x540213), (9, 36, 0x543210), (16, 33, 0x530214), (17, 36, 0x534210), (24, 36, 0x504213), (25, 37, 0x543210)]
]

private theorem checked6_use {begin count : ℕ}
    (h : checksLayerWindow 5 0 masks5 masks6 bridge6 begin count = true)
    (i : Fin masks5.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 5 0 masks5[i.val] masks6 (bridge6[i.val]?.getD []) :=
  checked_layer_of_window h i hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked6_0 : checksLayerWindow 5 0 masks5 masks6 bridge6 0 4 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked6_1 : checksLayerWindow 5 0 masks5 masks6 bridge6 4 4 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked6_2 : checksLayerWindow 5 0 masks5 masks6 bridge6 8 4 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked6_3 : checksLayerWindow 5 0 masks5 masks6 bridge6 12 2 = true := by
  decide +kernel
private theorem checked6 : checksLayer 5 0 masks5 masks6 bridge6 := by
  intro i
  have hi : i.val < 14 := i.isLt
  by_cases h0 : i.val < 4
  · exact checked6_use checked6_0 i ⟨by omega, h0⟩
  by_cases h1 : i.val < 8
  · exact checked6_use checked6_1 i ⟨by omega, h1⟩
  by_cases h2 : i.val < 12
  · exact checked6_use checked6_2 i ⟨by omega, h2⟩
  exact checked6_use checked6_3 i ⟨by omega, by omega⟩
private theorem covered6 : Covers 6 0 masks6.toList :=
  checked_layer_indexed (n := 5) (lower := 0) (by decide) covered5 checked6

def masks7 : Array ℕ := #[
  0x0, 0x1, 0x21, 0x4021, 0xc021, 0x61, 0x461, 0x8461, 0x10461, 0x20461,
  0x861, 0x20861, 0x80861, 0x1061, 0x3, 0xb, 0x4b, 0x44b, 0x844b, 0x1044b,
  0x84b, 0x1084b, 0x2084b, 0x10084b, 0x8b, 0x88b, 0x2088b, 0x108b, 0x4108b, 0x8108b,
  0x408b, 0x8408b, 0x10408b, 0x13, 0x113, 0x2113, 0x82113, 0x182113, 0x6113, 0xe113,
  0x36113, 0x66113, 0x313, 0x100313, 0x713, 0x8713, 0x10713, 0x40713, 0x100713, 0x110713,
  0x1b13, 0x9b13, 0x11b13, 0x31b13, 0x41b13, 0x49b13, 0x61b13, 0x109b13, 0x33, 0x4033,
  0xc033, 0x84033, 0x73, 0x473, 0x8473, 0x10473, 0x40473, 0x80473, 0x180473, 0x873,
  0x20873, 0x80873, 0x2073, 0x82073, 0x4073, 0x84073, 0x104073, 0x4873, 0xc873, 0x24873,
  0x34873, 0xa4873, 0x1b3, 0x1001b3, 0x5b3, 0x85b3, 0x105b3, 0x405b3, 0x1005b3, 0x9b3,
  0x109b3, 0x209b3, 0x1009b3, 0x19b3, 0x99b3, 0x119b3, 0x319b3, 0x499b3, 0x25b3, 0xa5b3,
  0x825b3, 0x8a5b3, 0x1825b3, 0x65b3, 0xe5b3, 0x365b3, 0xce5b3
]
private def bridge7 : Array (List Witness) := #[
  [(0, 0, 0x6543210)],
  [(0, 1, 0x6543210)],
  [(0, 2, 0x6543210)],
  [(0, 3, 0x6543210), (1, 4, 0x6543210), (2, 4, 0x6543201), (4, 4, 0x6541032), (8, 4, 0x6541023), (16, 4, 0x6321054), (32, 4, 0x6321045)],
  [(0, 5, 0x6543210), (32, 4, 0x4653210)],
  [(0, 6, 0x6543210), (1, 7, 0x6543210), (2, 8, 0x6543210), (4, 9, 0x6543210), (8, 9, 0x6542310), (16, 8, 0x6513240), (32, 8, 0x6413250)],
  [(0, 10, 0x6543210), (1, 8, 0x5643210), (2, 8, 0x4653201), (4, 11, 0x6543210), (8, 11, 0x6542310), (16, 12, 0x6543210), (32, 12, 0x6453201)],
  [(0, 13, 0x6543210), (1, 9, 0x5643210), (2, 11, 0x5643210), (4, 9, 0x4651032), (8, 11, 0x4651032), (16, 11, 0x5613240), (32, 11, 0x4631052)],
  [(0, 14, 0x6543210)],
  [(0, 15, 0x6543210)],
  [(0, 16, 0x6543210), (32, 7, 0x4326510)],
  [(0, 17, 0x6543210), (1, 18, 0x6543210), (2, 19, 0x6543210), (4, 19, 0x6543120), (8, 19, 0x6542130), (16, 19, 0x6532140), (32, 19, 0x6432150)],
  [(0, 20, 0x6543210), (1, 19, 0x5643210), (2, 21, 0x6543210), (4, 22, 0x6543210), (8, 22, 0x6542310), (16, 22, 0x6532410), (32, 23, 0x6543210)],
  [(0, 24, 0x6543210), (32, 8, 0x4326510)],
  [(0, 25, 0x6543210), (1, 21, 0x5463210), (2, 21, 0x3265401), (4, 26, 0x6543210), (8, 26, 0x6542310), (16, 26, 0x6325401), (32, 26, 0x6324501)],
  [(0, 27, 0x6543210), (1, 22, 0x5463210), (2, 26, 0x5643210), (4, 26, 0x4653120), (8, 28, 0x6543210), (16, 29, 0x6543210), (32, 29, 0x6453120)],
  [(0, 30, 0x6543210), (1, 23, 0x5463210), (2, 26, 0x5326401), (4, 29, 0x5643210), (8, 29, 0x5642310), (16, 31, 0x6543210), (32, 32, 0x6543210)],
  [(0, 33, 0x6543210)],
  [(0, 34, 0x6543210), (32, 12, 0x4326510)],
  [(0, 35, 0x6543210), (1, 29, 0x5436210), (2, 29, 0x4526301), (4, 32, 0x5316402), (8, 32, 0x4206513), (16, 36, 0x6543210), (32, 36, 0x6452301), (48, 37, 0x6543210)],
  [(0, 38, 0x6543210), (1, 39, 0x6543210), (2, 39, 0x6452301), (4, 39, 0x6351402), (6, 40, 0x6543210), (8, 39, 0x6240513), (9, 40, 0x6452301), (12, 41, 0x6543210), (16, 39, 0x6130524), (17, 40, 0x6351402), (18, 41, 0x6534120), (24, 40, 0x6021435), (32, 39, 0x6021435), (33, 41, 0x6425031), (34, 40, 0x6240513), (36, 40, 0x6130524)],
  [(0, 42, 0x6543210), (32, 43, 0x6543210)],
  [(0, 44, 0x6543210), (1, 45, 0x6543210), (2, 46, 0x6543210), (4, 46, 0x6534120), (8, 47, 0x6543210), (16, 47, 0x6534120), (32, 48, 0x6543210), (34, 49, 0x6543210), (36, 49, 0x6534120), (40, 41, 0x1653042), (48, 41, 0x2654031)],
  [(0, 50, 0x6543210), (1, 51, 0x6543210), (2, 52, 0x6543210), (4, 52, 0x6534120), (6, 53, 0x6543210), (8, 54, 0x6543210), (9, 55, 0x6543210), (12, 56, 0x6543210), (16, 54, 0x6534120), (17, 55, 0x6534120), (18, 56, 0x6534120), (32, 51, 0x6043215), (33, 57, 0x6543210), (40, 55, 0x6043215), (48, 55, 0x6034125)],
  [(0, 58, 0x6543210)],
  [(0, 59, 0x6543210), (1, 60, 0x6543210), (2, 60, 0x6542301), (4, 60, 0x6541302), (8, 60, 0x6540213), (16, 61, 0x6543210), (32, 61, 0x6453210)],
  [(0, 62, 0x6543210), (32, 60, 0x4653210)],
  [(0, 63, 0x6543210), (1, 64, 0x6543210), (2, 65, 0x6543210), (4, 65, 0x6543120), (8, 66, 0x6543210), (16, 67, 0x6543210), (32, 67, 0x6453210), (48, 68, 0x6543210)],
  [(0, 69, 0x6543210), (1, 65, 0x5643210), (2, 65, 0x4652301), (4, 70, 0x6543210), (8, 70, 0x6452301), (16, 71, 0x6543210), (32, 71, 0x6452301), (48, 49, 0x3265410)],
  [(0, 72, 0x6543210), (1, 66, 0x5643210), (2, 70, 0x5462301), (4, 70, 0x5461302), (8, 66, 0x4650213), (16, 73, 0x6543210), (32, 73, 0x6450213), (48, 40, 0x2654301)],
  [(0, 74, 0x6543210), (1, 67, 0x5643210), (2, 71, 0x5643210), (4, 71, 0x5643120), (8, 73, 0x5643210), (16, 75, 0x6543210), (32, 76, 0x6543210), (33, 68, 0x5643210), (34, 49, 0x3256410), (36, 49, 0x3156420), (40, 40, 0x2564301)],
  [(0, 77, 0x6543210), (1, 78, 0x6543210), (2, 78, 0x6452301), (4, 79, 0x6543210), (6, 80, 0x6543210), (8, 79, 0x6452301), (9, 80, 0x6452301), (16, 79, 0x6325410), (18, 80, 0x6325410), (20, 81, 0x6543210), (24, 55, 0x2563410), (32, 79, 0x6234501), (33, 80, 0x6234501), (36, 55, 0x4365210), (40, 81, 0x6452301)],
  [(0, 82, 0x6543210), (32, 83, 0x6543210)],
  [(0, 84, 0x6543210), (1, 85, 0x6543210), (2, 86, 0x6543210), (4, 86, 0x6543120), (8, 87, 0x6543210), (16, 87, 0x6534210), (32, 88, 0x6543210), (34, 80, 0x4653210), (36, 80, 0x4653120), (40, 57, 0x4265301), (48, 57, 0x3265401)],
  [(0, 89, 0x6543210), (1, 86, 0x5643210), (2, 90, 0x6543210), (4, 91, 0x6543210), (8, 86, 0x5640213), (16, 86, 0x5630214), (32, 92, 0x6543210), (33, 80, 0x4563210), (36, 53, 0x4365210), (40, 80, 0x4560213), (48, 80, 0x3560214)],
  [(0, 93, 0x6543210), (1, 94, 0x6543210), (2, 95, 0x6543210), (4, 95, 0x6543120), (6, 96, 0x6543210), (8, 94, 0x6540213), (9, 97, 0x6543210), (16, 94, 0x6530214), (17, 97, 0x6534210), (24, 97, 0x6504213), (32, 94, 0x6430215), (33, 97, 0x6435210), (40, 97, 0x6405213), (48, 97, 0x6305214)],
  [(0, 98, 0x6543210), (1, 99, 0x6543210), (2, 99, 0x6452301), (4, 99, 0x6451302), (6, 97, 0x5643210), (8, 99, 0x6540213), (9, 97, 0x4652301), (16, 100, 0x6543210), (17, 101, 0x6543210), (24, 101, 0x6540213), (32, 100, 0x6452301), (34, 101, 0x6452301), (36, 101, 0x6451302), (48, 102, 0x6543210)],
  [(0, 103, 0x6543210), (1, 104, 0x6543210), (2, 104, 0x6452301), (4, 104, 0x6451302), (6, 105, 0x6543210), (8, 104, 0x6540213), (9, 105, 0x6452301), (16, 104, 0x6530214), (17, 105, 0x6352401), (24, 105, 0x6052431), (25, 106, 0x6543210), (32, 104, 0x6421305), (34, 105, 0x6243510), (36, 105, 0x6143520), (38, 106, 0x6452301)]
]

private theorem checked7_use {begin count : ℕ}
    (h : checksLayerWindow 6 0 masks6 masks7 bridge7 begin count = true)
    (i : Fin masks6.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 6 0 masks6[i.val] masks7 (bridge7[i.val]?.getD []) :=
  checked_layer_of_window h i hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked7_0 : checksLayerWindow 6 0 masks6 masks7 bridge7 0 4 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked7_1 : checksLayerWindow 6 0 masks6 masks7 bridge7 4 4 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked7_2 : checksLayerWindow 6 0 masks6 masks7 bridge7 8 4 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked7_3 : checksLayerWindow 6 0 masks6 masks7 bridge7 12 4 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked7_4 : checksLayerWindow 6 0 masks6 masks7 bridge7 16 4 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked7_5 : checksLayerWindow 6 0 masks6 masks7 bridge7 20 4 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked7_6 : checksLayerWindow 6 0 masks6 masks7 bridge7 24 4 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked7_7 : checksLayerWindow 6 0 masks6 masks7 bridge7 28 4 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked7_8 : checksLayerWindow 6 0 masks6 masks7 bridge7 32 4 = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked7_9 : checksLayerWindow 6 0 masks6 masks7 bridge7 36 2 = true := by
  decide +kernel
private theorem checked7 : checksLayer 6 0 masks6 masks7 bridge7 := by
  intro i
  have hi : i.val < 38 := i.isLt
  by_cases h0 : i.val < 4
  · exact checked7_use checked7_0 i ⟨by omega, h0⟩
  by_cases h1 : i.val < 8
  · exact checked7_use checked7_1 i ⟨by omega, h1⟩
  by_cases h2 : i.val < 12
  · exact checked7_use checked7_2 i ⟨by omega, h2⟩
  by_cases h3 : i.val < 16
  · exact checked7_use checked7_3 i ⟨by omega, h3⟩
  by_cases h4 : i.val < 20
  · exact checked7_use checked7_4 i ⟨by omega, h4⟩
  by_cases h5 : i.val < 24
  · exact checked7_use checked7_5 i ⟨by omega, h5⟩
  by_cases h6 : i.val < 28
  · exact checked7_use checked7_6 i ⟨by omega, h6⟩
  by_cases h7 : i.val < 32
  · exact checked7_use checked7_7 i ⟨by omega, h7⟩
  by_cases h8 : i.val < 36
  · exact checked7_use checked7_8 i ⟨by omega, h8⟩
  exact checked7_use checked7_9 i ⟨by omega, by omega⟩
theorem covered7 : Covers 7 0 masks7.toList :=
  checked_layer_indexed (n := 6) (lower := 0) (by decide) covered6 checked7


end FlagHosts7
