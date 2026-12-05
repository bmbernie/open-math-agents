import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags182_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (13, [0, 2, 6, 1]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (13, [1, 3, 7, 0]),
  (30, [0, 5, 1, 4]),
  (13, [0, 4, 6, 1]),
  (3, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (13, [1, 5, 7, 0]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (13, [2, 3, 7, 0]),
  (13, [0, 4, 5, 2]),
  (30, [0, 6, 2, 4]),
  (3, [0, 2, 4, 7]),
  (3, [2, 0, 6, 5]),
  (12, [0, 5, 7, 2]),
  (3, [2, 0, 6, 7]),
  (3, [4, 0, 5, 3]),
  (3, [4, 0, 6, 3]),
  (12, [0, 3, 7, 4]),
  (0, [0, 3, 5, 6]),
  (3, [7, 3, 5, 0]),
  (1, [3, 7, 0, 6]),
  (11, [4, 0, 5, 6]),
  (13, [4, 5, 7, 0]),
  (3, [4, 0, 6, 7]),
  (1, [5, 7, 0, 6]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (13, [2, 3, 1, 6]),
  (11, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (3, [6, 2, 4, 1]),
  (0, [1, 2, 4, 7]),
  (12, [1, 2, 6, 5]),
  (3, [5, 1, 7, 2]),
  (1, [2, 6, 1, 7]),
  (13, [1, 5, 4, 3]),
  (12, [1, 4, 6, 3]),
  (3, [3, 1, 7, 4]),
  (3, [1, 3, 5, 6]),
  (30, [1, 7, 3, 5]),
  (3, [3, 1, 7, 6]),
  (13, [4, 5, 1, 6]),
  (11, [5, 1, 4, 7]),
  (1, [4, 6, 1, 7]),
  (3, [5, 1, 7, 6]),
  (12, [2, 4, 5, 3]),
  (13, [2, 6, 4, 3]),
  (3, [3, 2, 7, 4]),
  (3, [2, 3, 6, 5]),
  (13, [3, 7, 5, 2]),
  (13, [2, 3, 7, 6]),
  (13, [4, 6, 2, 5]),
  (3, [5, 4, 7, 2]),
  (3, [6, 2, 4, 7]),
  (12, [2, 5, 7, 6]),
  (3, [4, 5, 6, 3]),
  (13, [5, 7, 3, 4]),
  (12, [3, 4, 6, 7]),
  (3, [7, 3, 5, 6]),
  (13, [4, 5, 7, 6])
]
theorem tagsOK182_4 : checkFootprintTags host182 4 tags182_4 = true := by decide +kernel
theorem tagLabelsOK182_4 : checkTagLabels models4 tags182_4 = true := by decide +kernel

def tags182_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [2, 1, 0, 3, 6]),
  (94, [3, 0, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (94, [0, 6, 2, 4, 1]),
  (11, [0, 1, 2, 4, 7]),
  (86, [1, 2, 0, 6, 5]),
  (86, [0, 5, 1, 7, 2]),
  (13, [0, 2, 6, 1, 7]),
  (94, [1, 4, 0, 5, 3]),
  (86, [1, 4, 0, 6, 3]),
  (86, [0, 3, 1, 7, 4]),
  (11, [1, 0, 3, 5, 6]),
  (94, [1, 7, 3, 5, 0]),
  (13, [1, 3, 7, 0, 6]),
  (94, [4, 1, 0, 5, 6]),
  (94, [5, 0, 1, 4, 7]),
  (13, [0, 4, 6, 1, 7]),
  (13, [1, 5, 7, 0, 6]),
  (86, [2, 4, 0, 5, 3]),
  (94, [2, 4, 0, 6, 3]),
  (86, [0, 3, 2, 7, 4]),
  (11, [2, 0, 3, 6, 5]),
  (86, [2, 7, 3, 5, 0]),
  (77, [2, 3, 7, 0, 6]),
  (94, [4, 2, 0, 6, 5]),
  (86, [0, 5, 4, 7, 2]),
  (30, [0, 6, 2, 4, 7]),
  (76, [2, 5, 7, 0, 6]),
  (11, [4, 0, 5, 6, 3]),
  (86, [4, 7, 5, 3, 0]),
  (76, [4, 3, 7, 0, 6]),
  (3, [7, 3, 5, 0, 6]),
  (77, [4, 5, 7, 0, 6]),
  (86, [3, 5, 1, 4, 2]),
  (86, [3, 6, 2, 4, 1]),
  (11, [3, 1, 2, 7, 4]),
  (86, [1, 2, 3, 6, 5]),
  (94, [3, 5, 1, 7, 2]),
  (77, [3, 2, 6, 1, 7]),
  (86, [5, 6, 4, 2, 1]),
  (11, [5, 1, 4, 7, 2]),
  (3, [6, 2, 4, 1, 7]),
  (76, [5, 2, 6, 1, 7]),
  (86, [1, 4, 5, 6, 3]),
  (94, [5, 3, 1, 7, 4]),
  (76, [3, 4, 6, 1, 7]),
  (30, [1, 7, 3, 5, 6]),
  (77, [5, 4, 6, 1, 7]),
  (86, [2, 4, 6, 5, 3]),
  (86, [3, 5, 7, 4, 2]),
  (86, [3, 6, 2, 4, 7]),
  (86, [2, 7, 3, 5, 6]),
  (86, [5, 6, 4, 2, 7]),
  (86, [4, 7, 5, 3, 6])
]
theorem tagsOK182_5 : checkFootprintTags host182 5 tags182_5 = true := by decide +kernel
theorem tagLabelsOK182_5 : checkTagLabels models5 tags182_5 = true := by decide +kernel

def tags182_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (3448, [0, 3, 6, 2, 4, 1]),
  (1182, [0, 3, 1, 2, 7, 4]),
  (1182, [1, 2, 0, 3, 6, 5]),
  (3448, [1, 2, 7, 3, 5, 0]),
  (1197, [2, 3, 1, 0, 7, 6]),
  (3448, [0, 5, 6, 4, 2, 1]),
  (1182, [0, 5, 1, 4, 7, 2]),
  (94, [0, 6, 2, 4, 1, 7]),
  (1196, [2, 5, 1, 0, 7, 6]),
  (1182, [1, 4, 0, 5, 6, 3]),
  (3448, [1, 4, 7, 5, 3, 0]),
  (1196, [3, 4, 0, 1, 6, 7]),
  (94, [1, 7, 3, 5, 0, 6]),
  (1197, [4, 5, 1, 0, 7, 6]),
  (1182, [2, 4, 0, 6, 5, 3]),
  (3440, [0, 3, 5, 7, 4, 2]),
  (3298, [2, 4, 3, 7, 0, 6]),
  (1110, [2, 7, 3, 5, 0, 6]),
  (3298, [4, 2, 5, 7, 0, 6]),
  (1110, [4, 7, 5, 3, 0, 6]),
  (3440, [1, 2, 4, 6, 5, 3]),
  (1182, [3, 5, 1, 7, 4, 2]),
  (1110, [3, 6, 2, 4, 1, 7]),
  (3298, [3, 5, 2, 6, 1, 7]),
  (1110, [5, 6, 4, 2, 1, 7]),
  (3298, [5, 3, 4, 6, 1, 7]),
  (3440, [2, 4, 7, 5, 3, 6])
]
theorem tagsOK182_6 : checkFootprintTags host182 6 tags182_6 = true := by decide +kernel
theorem tagLabelsOK182_6 : checkTagLabels models6 tags182_6 = true := by decide +kernel

theorem valueTagged182_0 : bTagged0 host182 tags182_4 tags182_5 tags182_6 = 768598328217600000000000 := by decide +kernel
theorem valueTagged182_1 : bTagged1 host182 tags182_4 tags182_5 tags182_6 = 0 := by decide +kernel
theorem valueTagged182_2 : bTagged2 host182 tags182_4 tags182_5 tags182_6 = -194898412800000000000000 := by decide +kernel
theorem valueTagged182_3 : bTagged3 host182 tags182_4 tags182_5 tags182_6 = 0 := by decide +kernel
theorem valueTagged182_4 : bTagged4 host182 tags182_4 tags182_5 tags182_6 = 0 := by decide +kernel
theorem valueTagged182_5 : bTagged5 host182 tags182_4 tags182_5 tags182_6 = 0 := by decide +kernel
theorem valueTagged182_6 : bTagged6 host182 tags182_4 tags182_5 tags182_6 = 0 := by decide +kernel
theorem valueTagged182_7 : bTagged7 host182 tags182_4 tags182_5 tags182_6 = -8375863456213278004569600 := by decide +kernel
theorem valueTagged182_8 : bTagged8 host182 tags182_4 tags182_5 tags182_6 = 0 := by decide +kernel
theorem valueTagged182_9 : bTagged9 host182 tags182_4 tags182_5 tags182_6 = -1405642834118378778681600 := by decide +kernel
theorem valueTagged182_10 : bTagged10 host182 tags182_4 tags182_5 tags182_6 = -7047369894255935792601600 := by decide +kernel
theorem valueTagged182_11 : bTagged11 host182 tags182_4 tags182_5 tags182_6 = -1383462174467031977318400 := by decide +kernel
theorem valueTagged182_12 : bTagged12 host182 tags182_4 tags182_5 tags182_6 = 7952878357636007496038400 := by decide +kernel
theorem valueTagged182_13 : bTagged13 host182 tags182_4 tags182_5 tags182_6 = -3713793560629546899417600 := by decide +kernel
theorem valueTagged182_14 : bTagged14 host182 tags182_4 tags182_5 tags182_6 = 17160219402864425244806400 := by decide +kernel
theorem valueTagged182_15 : bTagged15 host182 tags182_4 tags182_5 tags182_6 = 0 := by decide +kernel
theorem valueTagged182_16 : bTagged16 host182 tags182_4 tags182_5 tags182_6 = -5101086806610605836992000 := by decide +kernel
theorem valueTagged182_17 : bTagged17 host182 tags182_4 tags182_5 tags182_6 = -86135818189812603644160 := by decide +kernel
theorem valueTagged182_18 : bTagged18 host182 tags182_4 tags182_5 tags182_6 = 1135539505152596129042880 := by decide +kernel
theorem valueTagged182_19 : bTagged19 host182 tags182_4 tags182_5 tags182_6 = 232680429600820923557760 := by decide +kernel
end Erdos23Certificate103R1H8Core
