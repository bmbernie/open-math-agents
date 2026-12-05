import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags171_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (30, [0, 3, 1, 6]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (1, [0, 1, 4, 7]),
  (13, [0, 1, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (13, [0, 6, 3, 2]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 2, 5, 6]),
  (3, [2, 0, 5, 7]),
  (3, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (13, [3, 6, 0, 4]),
  (1, [3, 4, 0, 7]),
  (3, [6, 0, 3, 5]),
  (0, [0, 3, 5, 7]),
  (3, [6, 0, 3, 7]),
  (1, [0, 6, 4, 5]),
  (0, [0, 4, 5, 7]),
  (1, [0, 6, 4, 7]),
  (1, [0, 6, 5, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (3, [3, 1, 6, 2]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (13, [1, 3, 4, 5]),
  (11, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (13, [1, 3, 6, 5]),
  (3, [1, 3, 5, 7]),
  (3, [3, 1, 6, 7]),
  (1, [1, 5, 4, 6]),
  (1, [1, 5, 4, 7]),
  (0, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (13, [3, 4, 2, 6]),
  (3, [4, 2, 3, 7]),
  (12, [2, 3, 6, 5]),
  (1, [2, 5, 3, 7]),
  (1, [3, 6, 2, 7]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [2, 5, 6, 7]),
  (3, [3, 4, 6, 5]),
  (1, [3, 4, 5, 7]),
  (3, [3, 4, 6, 7]),
  (1, [3, 6, 5, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK171_4 : checkFootprintTags host171 4 tags171_4 = true := by decide +kernel
theorem tagLabelsOK171_4 : checkTagLabels models4 tags171_4 = true := by decide +kernel

def tags171_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (94, [0, 3, 1, 6, 2]),
  (13, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (94, [0, 5, 1, 2, 6]),
  (30, [0, 5, 1, 2, 7]),
  (11, [0, 1, 2, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (94, [3, 0, 1, 6, 4]),
  (13, [1, 3, 4, 0, 7]),
  (94, [1, 6, 0, 3, 5]),
  (11, [1, 0, 3, 5, 7]),
  (30, [0, 3, 1, 6, 7]),
  (13, [0, 1, 5, 6, 4]),
  (3, [1, 0, 5, 4, 7]),
  (3, [0, 1, 6, 4, 7]),
  (13, [0, 1, 5, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (236, [0, 3, 4, 2, 6]),
  (13, [2, 4, 3, 0, 7]),
  (86, [2, 6, 0, 3, 5]),
  (3, [2, 0, 5, 3, 7]),
  (13, [0, 6, 3, 2, 7]),
  (77, [2, 0, 6, 4, 5]),
  (11, [2, 0, 4, 5, 7]),
  (13, [0, 2, 4, 6, 7]),
  (13, [0, 2, 5, 6, 7]),
  (13, [3, 6, 0, 4, 5]),
  (1, [3, 4, 0, 5, 7]),
  (13, [3, 6, 0, 4, 7]),
  (3, [6, 0, 3, 5, 7]),
  (1, [0, 6, 4, 5, 7]),
  (236, [1, 2, 4, 3, 5]),
  (77, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (86, [3, 5, 1, 2, 6]),
  (13, [1, 5, 2, 3, 7]),
  (3, [3, 1, 6, 2, 7]),
  (13, [2, 5, 1, 4, 6]),
  (13, [2, 5, 1, 4, 7]),
  (1, [2, 4, 1, 6, 7]),
  (3, [5, 1, 2, 6, 7]),
  (77, [3, 1, 5, 4, 6]),
  (13, [1, 3, 4, 5, 7]),
  (11, [3, 1, 4, 6, 7]),
  (13, [1, 3, 6, 5, 7]),
  (1, [1, 5, 4, 6, 7]),
  (86, [2, 3, 4, 6, 5]),
  (13, [2, 4, 3, 5, 7]),
  (13, [3, 4, 2, 6, 7]),
  (12, [2, 3, 6, 5, 7]),
  (3, [2, 4, 5, 6, 7]),
  (3, [3, 4, 6, 5, 7])
]
theorem tagsOK171_5 : checkFootprintTags host171 5 tags171_5 = true := by decide +kernel
theorem tagLabelsOK171_5 : checkTagLabels models5 tags171_5 = true := by decide +kernel

def tags171_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [0, 3, 4, 2, 1, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (3448, [0, 3, 5, 1, 2, 6]),
  (94, [1, 2, 0, 5, 3, 7]),
  (94, [0, 3, 1, 6, 2, 7]),
  (1197, [0, 2, 5, 1, 4, 6]),
  (94, [2, 1, 0, 5, 4, 7]),
  (77, [0, 2, 4, 1, 6, 7]),
  (94, [0, 5, 1, 2, 6, 7]),
  (1197, [1, 3, 6, 0, 4, 5]),
  (77, [1, 3, 4, 0, 5, 7]),
  (94, [3, 0, 1, 6, 4, 7]),
  (94, [1, 6, 0, 3, 5, 7]),
  (13, [0, 1, 5, 6, 4, 7]),
  (1260, [2, 3, 6, 0, 4, 5]),
  (77, [2, 4, 3, 0, 5, 7]),
  (236, [0, 3, 4, 2, 6, 7]),
  (86, [2, 6, 0, 3, 5, 7]),
  (77, [2, 0, 6, 4, 5, 7]),
  (13, [3, 6, 0, 4, 5, 7]),
  (1260, [3, 2, 5, 1, 4, 6]),
  (236, [1, 2, 4, 3, 5, 7]),
  (77, [3, 4, 2, 1, 6, 7]),
  (86, [3, 5, 1, 2, 6, 7]),
  (13, [2, 5, 1, 4, 6, 7]),
  (77, [3, 1, 5, 4, 6, 7]),
  (86, [2, 3, 4, 6, 5, 7])
]
theorem tagsOK171_6 : checkFootprintTags host171 6 tags171_6 = true := by decide +kernel
theorem tagLabelsOK171_6 : checkTagLabels models6 tags171_6 = true := by decide +kernel

theorem valueTagged171_0 : bTagged0 host171 tags171_4 tags171_5 tags171_6 = 739845187660800000000000 := by decide +kernel
theorem valueTagged171_1 : bTagged1 host171 tags171_4 tags171_5 tags171_6 = 0 := by decide +kernel
theorem valueTagged171_2 : bTagged2 host171 tags171_4 tags171_5 tags171_6 = 5253814944000000000000 := by decide +kernel
theorem valueTagged171_3 : bTagged3 host171 tags171_4 tags171_5 tags171_6 = 0 := by decide +kernel
theorem valueTagged171_4 : bTagged4 host171 tags171_4 tags171_5 tags171_6 = 0 := by decide +kernel
theorem valueTagged171_5 : bTagged5 host171 tags171_4 tags171_5 tags171_6 = 0 := by decide +kernel
theorem valueTagged171_6 : bTagged6 host171 tags171_4 tags171_5 tags171_6 = 2007561944083338778579200 := by decide +kernel
theorem valueTagged171_7 : bTagged7 host171 tags171_4 tags171_5 tags171_6 = 7547110185075534711187200 := by decide +kernel
theorem valueTagged171_8 : bTagged8 host171 tags171_4 tags171_5 tags171_6 = 0 := by decide +kernel
theorem valueTagged171_9 : bTagged9 host171 tags171_4 tags171_5 tags171_6 = 0 := by decide +kernel
theorem valueTagged171_10 : bTagged10 host171 tags171_4 tags171_5 tags171_6 = 0 := by decide +kernel
theorem valueTagged171_11 : bTagged11 host171 tags171_4 tags171_5 tags171_6 = -2847786682231973579915520 := by decide +kernel
theorem valueTagged171_12 : bTagged12 host171 tags171_4 tags171_5 tags171_6 = 0 := by decide +kernel
theorem valueTagged171_13 : bTagged13 host171 tags171_4 tags171_5 tags171_6 = -4817543775494578248096000 := by decide +kernel
theorem valueTagged171_14 : bTagged14 host171 tags171_4 tags171_5 tags171_6 = -1823017860925899098976000 := by decide +kernel
theorem valueTagged171_15 : bTagged15 host171 tags171_4 tags171_5 tags171_6 = 0 := by decide +kernel
theorem valueTagged171_16 : bTagged16 host171 tags171_4 tags171_5 tags171_6 = 0 := by decide +kernel
theorem valueTagged171_17 : bTagged17 host171 tags171_4 tags171_5 tags171_6 = -531032210132177795940480 := by decide +kernel
theorem valueTagged171_18 : bTagged18 host171 tags171_4 tags171_5 tags171_6 = -71312721497506822718880 := by decide +kernel
theorem valueTagged171_19 : bTagged19 host171 tags171_4 tags171_5 tags171_6 = -267290005705449441021120 := by decide +kernel
end Erdos23Certificate103R1H8Core
