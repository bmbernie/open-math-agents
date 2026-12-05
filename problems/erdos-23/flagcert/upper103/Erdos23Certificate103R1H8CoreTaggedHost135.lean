import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags135_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (13, [0, 2, 7, 1]),
  (13, [1, 3, 4, 0]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [0, 1, 5, 4]),
  (3, [1, 0, 6, 4]),
  (1, [0, 1, 4, 7]),
  (30, [0, 6, 1, 5]),
  (3, [0, 1, 5, 7]),
  (3, [1, 0, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (1, [0, 2, 3, 6]),
  (3, [2, 0, 7, 3]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (11, [2, 0, 4, 7]),
  (13, [0, 5, 6, 2]),
  (13, [0, 2, 7, 5]),
  (3, [2, 0, 7, 6]),
  (12, [0, 3, 4, 5]),
  (1, [3, 4, 0, 6]),
  (1, [3, 4, 0, 7]),
  (3, [5, 0, 6, 3]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (3, [5, 0, 6, 4]),
  (1, [0, 5, 4, 7]),
  (0, [0, 4, 6, 7]),
  (3, [5, 0, 6, 7]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (3, [1, 3, 6, 2]),
  (12, [1, 2, 7, 3]),
  (1, [2, 4, 1, 5]),
  (12, [1, 2, 4, 6]),
  (3, [2, 4, 7, 1]),
  (3, [6, 1, 5, 2]),
  (1, [2, 7, 1, 5]),
  (12, [1, 2, 7, 6]),
  (3, [3, 1, 4, 5]),
  (13, [1, 3, 4, 6]),
  (3, [3, 1, 4, 7]),
  (13, [1, 6, 5, 3]),
  (1, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (3, [6, 1, 5, 4]),
  (0, [1, 4, 5, 7]),
  (1, [1, 6, 4, 7]),
  (3, [6, 1, 5, 7]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (13, [2, 4, 3, 7]),
  (1, [5, 6, 2, 3]),
  (1, [2, 7, 3, 5]),
  (1, [2, 7, 3, 6]),
  (12, [2, 5, 6, 4]),
  (3, [2, 4, 7, 5]),
  (3, [2, 4, 7, 6]),
  (12, [2, 5, 6, 7]),
  (12, [3, 5, 6, 4]),
  (1, [3, 4, 5, 7]),
  (1, [3, 4, 6, 7]),
  (1, [5, 6, 3, 7]),
  (1, [5, 6, 4, 7])
]
theorem tagsOK135_4 : checkFootprintTags host135 4 tags135_4 = true := by decide +kernel
theorem tagLabelsOK135_4 : checkTagLabels models4 tags135_4 = true := by decide +kernel

def tags135_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (77, [1, 0, 2, 3, 6]),
  (86, [1, 2, 0, 7, 3]),
  (77, [0, 2, 4, 1, 5]),
  (86, [1, 2, 0, 4, 6]),
  (77, [2, 0, 1, 4, 7]),
  (94, [0, 6, 1, 5, 2]),
  (77, [0, 2, 7, 1, 5]),
  (86, [1, 2, 0, 7, 6]),
  (86, [0, 3, 1, 4, 5]),
  (77, [1, 3, 4, 0, 6]),
  (13, [1, 3, 4, 0, 7]),
  (94, [1, 5, 0, 6, 3]),
  (13, [0, 1, 3, 5, 7]),
  (11, [1, 0, 3, 6, 7]),
  (30, [0, 6, 1, 5, 4]),
  (3, [0, 1, 5, 4, 7]),
  (3, [1, 0, 6, 4, 7]),
  (30, [0, 6, 1, 5, 7]),
  (86, [0, 4, 2, 3, 5]),
  (13, [2, 4, 3, 0, 6]),
  (77, [2, 4, 3, 0, 7]),
  (13, [0, 5, 6, 2, 3]),
  (13, [0, 2, 7, 5, 3]),
  (3, [2, 0, 7, 3, 6]),
  (86, [2, 5, 0, 6, 4]),
  (77, [2, 0, 5, 4, 7]),
  (11, [2, 0, 4, 7, 6]),
  (86, [2, 5, 0, 6, 7]),
  (76, [5, 3, 4, 0, 6]),
  (12, [0, 3, 4, 5, 7]),
  (1, [3, 4, 0, 6, 7]),
  (3, [5, 0, 6, 3, 7]),
  (3, [5, 0, 6, 4, 7]),
  (13, [3, 4, 2, 1, 5]),
  (86, [1, 4, 3, 2, 6]),
  (86, [2, 3, 4, 1, 7]),
  (13, [1, 6, 5, 3, 2]),
  (12, [1, 2, 7, 3, 5]),
  (76, [1, 2, 7, 3, 6]),
  (76, [6, 2, 4, 1, 5]),
  (3, [2, 4, 7, 1, 5]),
  (76, [2, 1, 6, 4, 7]),
  (76, [6, 2, 7, 1, 5]),
  (86, [3, 6, 1, 5, 4]),
  (3, [3, 1, 4, 5, 7]),
  (13, [1, 3, 4, 6, 7]),
  (13, [1, 6, 5, 3, 7]),
  (3, [6, 1, 5, 4, 7]),
  (76, [4, 5, 6, 2, 3]),
  (13, [2, 4, 3, 7, 5]),
  (13, [2, 4, 3, 7, 6]),
  (12, [2, 5, 6, 7, 3]),
  (76, [2, 5, 6, 4, 7]),
  (12, [3, 5, 6, 4, 7])
]
theorem tagsOK135_5 : checkFootprintTags host135 5 tags135_5 = true := by decide +kernel
theorem tagLabelsOK135_5 : checkTagLabels models5 tags135_5 = true := by decide +kernel

def tags135_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (1260, [1, 2, 4, 3, 0, 6]),
  (1260, [2, 1, 3, 4, 0, 7]),
  (1197, [0, 1, 6, 5, 3, 2]),
  (1187, [0, 1, 2, 7, 3, 5]),
  (1110, [1, 2, 0, 7, 3, 6]),
  (3298, [0, 6, 2, 4, 1, 5]),
  (1109, [0, 2, 4, 7, 1, 5]),
  (1110, [2, 1, 0, 6, 4, 7]),
  (3298, [0, 6, 2, 7, 1, 5]),
  (3298, [1, 5, 3, 4, 0, 6]),
  (86, [0, 3, 1, 4, 5, 7]),
  (77, [1, 3, 4, 0, 6, 7]),
  (94, [1, 5, 0, 6, 3, 7]),
  (30, [0, 6, 1, 5, 4, 7]),
  (1196, [4, 5, 0, 2, 6, 3]),
  (1187, [2, 0, 4, 3, 5, 7]),
  (77, [2, 4, 3, 0, 7, 6]),
  (86, [2, 5, 0, 6, 7, 3]),
  (1110, [2, 5, 0, 6, 4, 7]),
  (76, [5, 3, 4, 0, 6, 7]),
  (1196, [4, 6, 1, 3, 5, 2]),
  (86, [2, 3, 4, 1, 7, 5]),
  (1196, [1, 2, 4, 3, 7, 6]),
  (1185, [1, 6, 2, 7, 5, 3]),
  (1108, [2, 6, 1, 5, 4, 7]),
  (86, [3, 6, 1, 5, 4, 7]),
  (1185, [2, 4, 5, 6, 3, 7])
]
theorem tagsOK135_6 : checkFootprintTags host135 6 tags135_6 = true := by decide +kernel
theorem tagLabelsOK135_6 : checkTagLabels models6 tags135_6 = true := by decide +kernel

theorem valueTagged135_0 : bTagged0 host135 tags135_4 tags135_5 tags135_6 = -3384865798272000000000000 := by decide +kernel
theorem valueTagged135_1 : bTagged1 host135 tags135_4 tags135_5 tags135_6 = 0 := by decide +kernel
theorem valueTagged135_2 : bTagged2 host135 tags135_4 tags135_5 tags135_6 = 134706000576000000000000 := by decide +kernel
theorem valueTagged135_3 : bTagged3 host135 tags135_4 tags135_5 tags135_6 = 0 := by decide +kernel
theorem valueTagged135_4 : bTagged4 host135 tags135_4 tags135_5 tags135_6 = 0 := by decide +kernel
theorem valueTagged135_5 : bTagged5 host135 tags135_4 tags135_5 tags135_6 = 0 := by decide +kernel
theorem valueTagged135_6 : bTagged6 host135 tags135_4 tags135_5 tags135_6 = 4017700492587053456284800 := by decide +kernel
theorem valueTagged135_7 : bTagged7 host135 tags135_4 tags135_5 tags135_6 = 3023868138896853901411200 := by decide +kernel
theorem valueTagged135_8 : bTagged8 host135 tags135_4 tags135_5 tags135_6 = -5121621736492231370606400 := by decide +kernel
theorem valueTagged135_9 : bTagged9 host135 tags135_4 tags135_5 tags135_6 = -2311593697199563709544000 := by decide +kernel
theorem valueTagged135_10 : bTagged10 host135 tags135_4 tags135_5 tags135_6 = -761898816290202517152000 := by decide +kernel
theorem valueTagged135_11 : bTagged11 host135 tags135_4 tags135_5 tags135_6 = -1993079306789361703756800 := by decide +kernel
theorem valueTagged135_12 : bTagged12 host135 tags135_4 tags135_5 tags135_6 = 7043931251011994725612800 := by decide +kernel
theorem valueTagged135_13 : bTagged13 host135 tags135_4 tags135_5 tags135_6 = 0 := by decide +kernel
theorem valueTagged135_14 : bTagged14 host135 tags135_4 tags135_5 tags135_6 = 0 := by decide +kernel
theorem valueTagged135_15 : bTagged15 host135 tags135_4 tags135_5 tags135_6 = -1520774344576576050969600 := by decide +kernel
theorem valueTagged135_16 : bTagged16 host135 tags135_4 tags135_5 tags135_6 = -1958783787115467288192000 := by decide +kernel
theorem valueTagged135_17 : bTagged17 host135 tags135_4 tags135_5 tags135_6 = 858968307640720810464000 := by decide +kernel
theorem valueTagged135_18 : bTagged18 host135 tags135_4 tags135_5 tags135_6 = 2049395012662422973701120 := by decide +kernel
theorem valueTagged135_19 : bTagged19 host135 tags135_4 tags135_5 tags135_6 = -134145049853984552688960 := by decide +kernel
end Erdos23Certificate103R1H8Core
