import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags148_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (13, [1, 3, 7, 0]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (1, [0, 1, 4, 7]),
  (13, [0, 1, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (3, [0, 2, 6, 3]),
  (12, [0, 3, 7, 2]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 2, 5, 6]),
  (3, [2, 0, 5, 7]),
  (3, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (12, [0, 3, 4, 6]),
  (3, [3, 4, 7, 0]),
  (1, [0, 6, 3, 5]),
  (1, [3, 7, 0, 5]),
  (12, [0, 3, 7, 6]),
  (1, [0, 6, 4, 5]),
  (0, [0, 4, 5, 7]),
  (1, [0, 6, 4, 7]),
  (1, [0, 6, 5, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (1, [1, 3, 2, 6]),
  (3, [3, 1, 7, 2]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (13, [1, 3, 4, 5]),
  (3, [3, 1, 4, 6]),
  (11, [3, 1, 4, 7]),
  (3, [1, 3, 5, 6]),
  (13, [1, 3, 7, 5]),
  (3, [3, 1, 7, 6]),
  (1, [1, 5, 4, 6]),
  (1, [1, 5, 4, 7]),
  (0, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (3, [4, 2, 3, 6]),
  (13, [3, 4, 2, 7]),
  (1, [2, 5, 3, 6]),
  (12, [2, 3, 7, 5]),
  (1, [3, 7, 2, 6]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [2, 5, 6, 7]),
  (1, [3, 4, 5, 6]),
  (3, [3, 4, 7, 5]),
  (3, [3, 4, 7, 6]),
  (1, [3, 7, 5, 6]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK148_4 : checkFootprintTags host148 4 tags148_4 = true := by decide +kernel
theorem tagLabelsOK148_4 : checkTagLabels models4 tags148_4 = true := by decide +kernel

def tags148_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (77, [0, 1, 3, 2, 6]),
  (86, [0, 3, 1, 7, 2]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (94, [0, 5, 1, 2, 6]),
  (30, [0, 5, 1, 2, 7]),
  (11, [0, 1, 2, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (86, [0, 3, 1, 4, 6]),
  (77, [3, 1, 0, 4, 7]),
  (77, [1, 0, 6, 3, 5]),
  (77, [1, 3, 7, 0, 5]),
  (86, [0, 3, 1, 7, 6]),
  (13, [0, 1, 5, 6, 4]),
  (3, [1, 0, 5, 4, 7]),
  (3, [0, 1, 6, 4, 7]),
  (13, [0, 1, 5, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (86, [0, 4, 2, 3, 6]),
  (86, [2, 3, 4, 7, 0]),
  (13, [0, 2, 5, 6, 3]),
  (76, [2, 3, 7, 0, 5]),
  (76, [0, 3, 7, 2, 6]),
  (77, [2, 0, 6, 4, 5]),
  (11, [2, 0, 4, 5, 7]),
  (13, [0, 2, 4, 6, 7]),
  (13, [0, 2, 5, 6, 7]),
  (12, [0, 3, 4, 6, 5]),
  (3, [3, 4, 7, 0, 5]),
  (76, [3, 0, 6, 4, 7]),
  (12, [0, 3, 7, 6, 5]),
  (1, [0, 6, 4, 5, 7]),
  (236, [1, 2, 4, 3, 5]),
  (13, [3, 4, 2, 1, 6]),
  (77, [3, 4, 2, 1, 7]),
  (13, [1, 5, 2, 3, 6]),
  (86, [3, 5, 1, 2, 7]),
  (3, [3, 1, 7, 2, 6]),
  (13, [2, 5, 1, 4, 6]),
  (13, [2, 5, 1, 4, 7]),
  (1, [2, 4, 1, 6, 7]),
  (3, [5, 1, 2, 6, 7]),
  (13, [1, 3, 4, 5, 6]),
  (77, [3, 1, 5, 4, 7]),
  (11, [3, 1, 4, 7, 6]),
  (13, [1, 3, 7, 5, 6]),
  (1, [1, 5, 4, 6, 7]),
  (13, [2, 4, 3, 5, 6]),
  (86, [2, 3, 4, 7, 5]),
  (13, [3, 4, 2, 7, 6]),
  (12, [2, 3, 7, 5, 6]),
  (3, [2, 4, 5, 6, 7]),
  (3, [3, 4, 7, 5, 6])
]
theorem tagsOK148_5 : checkFootprintTags host148 5 tags148_5 = true := by decide +kernel
theorem tagLabelsOK148_5 : checkTagLabels models5 tags148_5 = true := by decide +kernel

def tags148_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [0, 3, 4, 2, 1, 6]),
  (1260, [3, 0, 2, 4, 1, 7]),
  (1197, [0, 1, 5, 2, 3, 6]),
  (3298, [1, 2, 3, 7, 0, 5]),
  (1110, [0, 3, 1, 7, 2, 6]),
  (1197, [0, 2, 5, 1, 4, 6]),
  (94, [2, 1, 0, 5, 4, 7]),
  (77, [0, 2, 4, 1, 6, 7]),
  (94, [0, 5, 1, 2, 6, 7]),
  (1187, [1, 0, 3, 4, 6, 5]),
  (1109, [1, 3, 4, 7, 0, 5]),
  (1110, [3, 0, 1, 6, 4, 7]),
  (1187, [1, 0, 3, 7, 6, 5]),
  (13, [0, 1, 5, 6, 4, 7]),
  (1187, [2, 0, 4, 3, 6, 5]),
  (1110, [2, 3, 4, 7, 0, 5]),
  (1196, [0, 3, 4, 2, 7, 6]),
  (1185, [0, 2, 3, 7, 5, 6]),
  (77, [2, 0, 6, 4, 5, 7]),
  (76, [3, 0, 6, 4, 7, 5]),
  (236, [1, 2, 4, 3, 5, 6]),
  (1260, [3, 2, 5, 1, 4, 7]),
  (77, [3, 4, 2, 1, 7, 6]),
  (86, [3, 5, 1, 2, 7, 6]),
  (13, [2, 5, 1, 4, 6, 7]),
  (77, [3, 1, 5, 4, 7, 6]),
  (86, [2, 3, 4, 7, 5, 6])
]
theorem tagsOK148_6 : checkFootprintTags host148 6 tags148_6 = true := by decide +kernel
theorem tagLabelsOK148_6 : checkTagLabels models6 tags148_6 = true := by decide +kernel

theorem valueTagged148_0 : bTagged0 host148 tags148_4 tags148_5 tags148_6 = -2105210853043200000000000 := by decide +kernel
theorem valueTagged148_1 : bTagged1 host148 tags148_4 tags148_5 tags148_6 = 0 := by decide +kernel
theorem valueTagged148_2 : bTagged2 host148 tags148_4 tags148_5 tags148_6 = -63106600608000000000000 := by decide +kernel
theorem valueTagged148_3 : bTagged3 host148 tags148_4 tags148_5 tags148_6 = 0 := by decide +kernel
theorem valueTagged148_4 : bTagged4 host148 tags148_4 tags148_5 tags148_6 = 0 := by decide +kernel
theorem valueTagged148_5 : bTagged5 host148 tags148_4 tags148_5 tags148_6 = 0 := by decide +kernel
theorem valueTagged148_6 : bTagged6 host148 tags148_4 tags148_5 tags148_6 = 13102486469095245304896000 := by decide +kernel
theorem valueTagged148_7 : bTagged7 host148 tags148_4 tags148_5 tags148_6 = -2749012131269663283600000 := by decide +kernel
theorem valueTagged148_8 : bTagged8 host148 tags148_4 tags148_5 tags148_6 = -2389704552535051107230400 := by decide +kernel
theorem valueTagged148_9 : bTagged9 host148 tags148_4 tags148_5 tags148_6 = 388913280378648843211200 := by decide +kernel
theorem valueTagged148_10 : bTagged10 host148 tags148_4 tags148_5 tags148_6 = -1323612809503170898291200 := by decide +kernel
theorem valueTagged148_11 : bTagged11 host148 tags148_4 tags148_5 tags148_6 = 2607600867038772462984960 := by decide +kernel
theorem valueTagged148_12 : bTagged12 host148 tags148_4 tags148_5 tags148_6 = -2275933607297759341756800 := by decide +kernel
theorem valueTagged148_13 : bTagged13 host148 tags148_4 tags148_5 tags148_6 = -2009525029763717978841600 := by decide +kernel
theorem valueTagged148_14 : bTagged14 host148 tags148_4 tags148_5 tags148_6 = 0 := by decide +kernel
theorem valueTagged148_15 : bTagged15 host148 tags148_4 tags148_5 tags148_6 = 0 := by decide +kernel
theorem valueTagged148_16 : bTagged16 host148 tags148_4 tags148_5 tags148_6 = -2151318292454618393414400 := by decide +kernel
theorem valueTagged148_17 : bTagged17 host148 tags148_4 tags148_5 tags148_6 = 736997036753421786354240 := by decide +kernel
theorem valueTagged148_18 : bTagged18 host148 tags148_4 tags148_5 tags148_6 = -454649495025566522132640 := by decide +kernel
theorem valueTagged148_19 : bTagged19 host148 tags148_4 tags148_5 tags148_6 = -1372193953279775135081280 := by decide +kernel
end Erdos23Certificate103R1H8Core
