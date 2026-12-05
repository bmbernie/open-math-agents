import DenseEnumeration

/-! Verified coverage by minimum-degree deletion and explicit relabeling witnesses. -/

namespace Erdos23FlagHosts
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

def masks5 : Array ℕ := #[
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
theorem covered5 : Covers 5 0 masks5.toList :=
  checked_layer_indexed (n := 4) (lower := 0) (by decide) covered4 checked5

end Erdos23FlagHosts
