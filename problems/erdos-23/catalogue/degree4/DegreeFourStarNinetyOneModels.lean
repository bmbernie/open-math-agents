import DegreeFourStarTaggedScore

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

def models : ℕ → List ℕ
  | 4 => [75]
  | 5 => [1246, 3294, 1101, 1118]
  | 6 => [101752, 105976, 101606, 101740, 101880, 33877, 33955, 33965, 34028, 34227, 36066, 36070, 36076, 36216, 36344, 101612, 473163, 481355, 1013835]
  | _ => []

private theorem checked5 : checkPinnedModelSeparation 4 (models 4) = true := by decide +kernel
private theorem checked6 : checkPinnedModelSeparation 5 (models 5) = true := by decide +kernel
private theorem checked7 : checkPinnedModelSeparation 6 (models 6) = true := by decide +kernel
theorem modelsChecked : checkModels 8 models = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have bound : i < 9 := List.mem_range.mp hi
  interval_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · exact checked5
  · exact checked6
  · exact checked7
  · rfl
  · rfl
def auto0 : List (List (Fin 6)) := [[0, 1, 4, 3, 2, 5], [0, 1, 3, 4, 2, 5], [0, 1, 4, 2, 3, 5], [0, 1, 2, 4, 3, 5], [0, 1, 3, 2, 4, 5], [0, 1, 2, 3, 4, 5]]
theorem auto0_checked : auto0 = pinnedCompactRootLists (matrix 6 1246) (matrix 6 1246) 0 := by decide +kernel
def auto1 : List (List (Fin 6)) := [[0, 1, 5, 4, 3, 2], [0, 1, 4, 5, 3, 2], [0, 1, 5, 3, 4, 2], [0, 1, 3, 5, 4, 2], [0, 1, 4, 3, 5, 2], [0, 1, 3, 4, 5, 2], [0, 1, 5, 4, 2, 3], [0, 1, 4, 5, 2, 3], [0, 1, 5, 2, 4, 3], [0, 1, 2, 5, 4, 3], [0, 1, 4, 2, 5, 3], [0, 1, 2, 4, 5, 3], [0, 1, 5, 3, 2, 4], [0, 1, 3, 5, 2, 4], [0, 1, 5, 2, 3, 4], [0, 1, 2, 5, 3, 4], [0, 1, 3, 2, 5, 4], [0, 1, 2, 3, 5, 4], [0, 1, 4, 3, 2, 5], [0, 1, 3, 4, 2, 5], [0, 1, 4, 2, 3, 5], [0, 1, 2, 4, 3, 5], [0, 1, 3, 2, 4, 5], [0, 1, 2, 3, 4, 5]]
theorem auto1_checked : auto1 = pinnedCompactRootLists (matrix 6 3294) (matrix 6 3294) 0 := by decide +kernel
def auto2 : List (List (Fin 7)) := [[0, 1, 2, 3, 4, 6, 5], [0, 1, 2, 3, 4, 5, 6]]
theorem auto2_checked : auto2 = pinnedCompactRootLists (matrix 7 101752) (matrix 7 101752) 0 := by decide +kernel
def auto3 : List (List (Fin 7)) := [[0, 1, 2, 5, 4, 3, 6], [0, 1, 2, 4, 5, 3, 6], [0, 1, 2, 5, 3, 4, 6], [0, 1, 2, 3, 5, 4, 6], [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 3, 4, 5, 6]]
theorem auto3_checked : auto3 = pinnedCompactRootLists (matrix 7 105976) (matrix 7 105976) 0 := by decide +kernel
def auto4 : List (List (Fin 5)) := [[0, 4, 3, 2, 1], [0, 3, 4, 2, 1], [0, 4, 2, 3, 1], [0, 2, 4, 3, 1], [0, 3, 2, 4, 1], [0, 2, 3, 4, 1], [0, 4, 3, 1, 2], [0, 3, 4, 1, 2], [0, 4, 1, 3, 2], [0, 1, 4, 3, 2], [0, 3, 1, 4, 2], [0, 1, 3, 4, 2], [0, 4, 2, 1, 3], [0, 2, 4, 1, 3], [0, 4, 1, 2, 3], [0, 1, 4, 2, 3], [0, 2, 1, 4, 3], [0, 1, 2, 4, 3], [0, 3, 2, 1, 4], [0, 2, 3, 1, 4], [0, 3, 1, 2, 4], [0, 1, 3, 2, 4], [0, 2, 1, 3, 4], [0, 1, 2, 3, 4]]
theorem auto4_checked : auto4 = pinnedCompactRootLists (matrix 5 75) (matrix 5 75) 0 := by decide +kernel
def auto5 : List (List (Fin 6)) := [[0, 1, 2, 5, 4, 3], [0, 1, 2, 4, 5, 3], [0, 1, 2, 5, 3, 4], [0, 1, 2, 3, 5, 4], [0, 1, 2, 4, 3, 5], [0, 1, 2, 3, 4, 5]]
theorem auto5_checked : auto5 = pinnedCompactRootLists (matrix 6 1101) (matrix 6 1101) 0 := by decide +kernel
def auto6 : List (List (Fin 6)) := [[0, 1, 3, 2, 5, 4], [0, 1, 2, 3, 5, 4], [0, 1, 3, 2, 4, 5], [0, 1, 2, 3, 4, 5]]
theorem auto6_checked : auto6 = pinnedCompactRootLists (matrix 6 1118) (matrix 6 1118) 0 := by decide +kernel
def auto7 : List (List (Fin 7)) := [[0, 1, 2, 3, 6, 5, 4], [0, 1, 2, 3, 5, 6, 4], [0, 1, 2, 3, 6, 4, 5], [0, 1, 2, 3, 4, 6, 5], [0, 1, 2, 3, 5, 4, 6], [0, 1, 2, 3, 4, 5, 6]]
theorem auto7_checked : auto7 = pinnedCompactRootLists (matrix 7 101606) (matrix 7 101606) 0 := by decide +kernel
def auto8 : List (List (Fin 7)) := [[0, 2, 1, 6, 5, 4, 3], [0, 2, 1, 5, 6, 4, 3], [0, 2, 1, 6, 5, 3, 4], [0, 2, 1, 5, 6, 3, 4], [0, 1, 2, 4, 3, 6, 5], [0, 1, 2, 3, 4, 6, 5], [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 3, 4, 5, 6]]
theorem auto8_checked : auto8 = pinnedCompactRootLists (matrix 7 101740) (matrix 7 101740) 0 := by decide +kernel
def auto9 : List (List (Fin 7)) := [[0, 1, 2, 4, 3, 6, 5], [0, 1, 2, 3, 4, 6, 5], [0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 3, 4, 5, 6]]
theorem auto9_checked : auto9 = pinnedCompactRootLists (matrix 7 101880) (matrix 7 101880) 0 := by decide +kernel
def auto10 : List (List (Fin 7)) := [[0, 1, 3, 2, 6, 5, 4], [0, 1, 2, 3, 6, 5, 4], [0, 1, 3, 2, 5, 6, 4], [0, 1, 2, 3, 5, 6, 4], [0, 1, 3, 2, 6, 4, 5], [0, 1, 2, 3, 6, 4, 5], [0, 1, 3, 2, 4, 6, 5], [0, 1, 2, 3, 4, 6, 5], [0, 1, 3, 2, 5, 4, 6], [0, 1, 2, 3, 5, 4, 6], [0, 1, 3, 2, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6]]
theorem auto10_checked : auto10 = pinnedCompactRootLists (matrix 7 33877) (matrix 7 33877) 0 := by decide +kernel
def auto11 : List (List (Fin 7)) := [[0, 2, 1, 4, 3, 6, 5], [0, 1, 2, 3, 4, 6, 5], [0, 2, 1, 4, 3, 5, 6], [0, 1, 2, 3, 4, 5, 6]]
theorem auto11_checked : auto11 = pinnedCompactRootLists (matrix 7 33955) (matrix 7 33955) 0 := by decide +kernel
def auto12 : List (List (Fin 7)) := [[0, 1, 2, 3, 4, 6, 5], [0, 1, 2, 3, 4, 5, 6]]
theorem auto12_checked : auto12 = pinnedCompactRootLists (matrix 7 33965) (matrix 7 33965) 0 := by decide +kernel
def auto13 : List (List (Fin 7)) := [[0, 2, 1, 4, 3, 6, 5], [0, 1, 2, 3, 4, 6, 5], [0, 2, 1, 4, 3, 5, 6], [0, 1, 2, 3, 4, 5, 6]]
theorem auto13_checked : auto13 = pinnedCompactRootLists (matrix 7 34028) (matrix 7 34028) 0 := by decide +kernel
def auto14 : List (List (Fin 7)) := [[0, 2, 1, 4, 3, 6, 5], [0, 1, 2, 4, 3, 6, 5], [0, 2, 1, 3, 4, 6, 5], [0, 1, 2, 3, 4, 6, 5], [0, 2, 1, 4, 3, 5, 6], [0, 1, 2, 4, 3, 5, 6], [0, 2, 1, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6]]
theorem auto14_checked : auto14 = pinnedCompactRootLists (matrix 7 34227) (matrix 7 34227) 0 := by decide +kernel
def auto15 : List (List (Fin 7)) := [[0, 1, 2, 3, 5, 4, 6], [0, 1, 2, 3, 4, 5, 6]]
theorem auto15_checked : auto15 = pinnedCompactRootLists (matrix 7 36066) (matrix 7 36066) 0 := by decide +kernel
def auto16 : List (List (Fin 7)) := [[0, 1, 2, 3, 5, 4, 6], [0, 1, 2, 3, 4, 5, 6]]
theorem auto16_checked : auto16 = pinnedCompactRootLists (matrix 7 36070) (matrix 7 36070) 0 := by decide +kernel
def auto17 : List (List (Fin 7)) := [[0, 1, 2, 3, 5, 4, 6], [0, 1, 2, 3, 4, 5, 6]]
theorem auto17_checked : auto17 = pinnedCompactRootLists (matrix 7 36076) (matrix 7 36076) 0 := by decide +kernel
def auto18 : List (List (Fin 7)) := [[0, 2, 1, 3, 5, 4, 6], [0, 1, 2, 3, 4, 5, 6]]
theorem auto18_checked : auto18 = pinnedCompactRootLists (matrix 7 36216) (matrix 7 36216) 0 := by decide +kernel
def auto19 : List (List (Fin 7)) := [[0, 1, 2, 4, 3, 5, 6], [0, 1, 2, 3, 4, 5, 6]]
theorem auto19_checked : auto19 = pinnedCompactRootLists (matrix 7 36344) (matrix 7 36344) 0 := by decide +kernel
def auto20 : List (List (Fin 7)) := [[0, 1, 2, 3, 6, 5, 4], [0, 1, 2, 3, 5, 6, 4], [0, 1, 2, 3, 6, 4, 5], [0, 1, 2, 3, 4, 6, 5], [0, 1, 2, 3, 5, 4, 6], [0, 1, 2, 3, 4, 5, 6]]
theorem auto20_checked : auto20 = pinnedCompactRootLists (matrix 7 101612) (matrix 7 101612) 0 := by decide +kernel
end DegreeFourStarNinetyOne
