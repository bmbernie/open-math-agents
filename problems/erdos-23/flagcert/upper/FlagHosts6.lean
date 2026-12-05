import DenseEnumeration

/-! Verified coverage by minimum-degree deletion and explicit relabeling witnesses. -/

namespace FlagHosts6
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

def masks6 : Array ℕ := #[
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
theorem covered6 : Covers 6 0 masks6.toList :=
  checked_layer_indexed (n := 5) (lower := 0) (by decide) covered5 checked6


end FlagHosts6
