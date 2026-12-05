import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags204_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (3, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (3, [1, 0, 3, 4]),
  (3, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (13, [1, 3, 7, 0]),
  (12, [0, 4, 5, 1]),
  (3, [0, 1, 6, 4]),
  (1, [0, 1, 4, 7]),
  (3, [0, 1, 6, 5]),
  (1, [0, 1, 5, 7]),
  (3, [0, 1, 6, 7]),
  (3, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (13, [0, 2, 3, 6]),
  (13, [2, 3, 7, 0]),
  (12, [0, 4, 5, 2]),
  (3, [0, 2, 6, 4]),
  (1, [0, 2, 4, 7]),
  (3, [0, 2, 6, 5]),
  (1, [0, 2, 5, 7]),
  (3, [0, 2, 6, 7]),
  (1, [4, 5, 0, 3]),
  (1, [0, 6, 3, 4]),
  (1, [3, 7, 0, 4]),
  (1, [0, 6, 3, 5]),
  (1, [3, 7, 0, 5]),
  (12, [0, 3, 7, 6]),
  (12, [0, 4, 5, 6]),
  (1, [4, 5, 0, 7]),
  (1, [0, 6, 4, 7]),
  (1, [0, 6, 5, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (11, [3, 1, 2, 7]),
  (1, [4, 5, 1, 2]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (12, [1, 4, 5, 3]),
  (1, [1, 3, 4, 6]),
  (3, [3, 1, 7, 4]),
  (1, [1, 3, 5, 6]),
  (3, [3, 1, 7, 5]),
  (3, [3, 1, 7, 6]),
  (1, [4, 5, 1, 6]),
  (1, [4, 5, 1, 7]),
  (0, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (1, [2, 3, 4, 6]),
  (3, [3, 2, 7, 4]),
  (1, [2, 3, 5, 6]),
  (3, [3, 2, 7, 5]),
  (3, [3, 2, 7, 6]),
  (1, [4, 5, 2, 6]),
  (1, [4, 5, 2, 7]),
  (0, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (1, [4, 5, 3, 6]),
  (12, [3, 4, 5, 7]),
  (1, [3, 7, 4, 6]),
  (1, [3, 7, 5, 6]),
  (1, [4, 5, 6, 7])
]
theorem tagsOK204_4 : checkFootprintTags host204 4 tags204_4 = true := by decide +kernel
theorem tagLabelsOK204_4 : checkTagLabels models4 tags204_4 = true := by decide +kernel

def tags204_5 : List (RootTag 8) := [
  (30, [0, 3, 1, 2, 4]),
  (30, [0, 3, 1, 2, 5]),
  (94, [0, 3, 1, 2, 6]),
  (94, [3, 0, 1, 2, 7]),
  (76, [0, 4, 5, 1, 2]),
  (11, [0, 1, 2, 6, 4]),
  (3, [0, 1, 2, 4, 7]),
  (11, [0, 1, 2, 6, 5]),
  (3, [0, 1, 2, 5, 7]),
  (11, [0, 1, 2, 6, 7]),
  (76, [1, 4, 5, 0, 3]),
  (13, [0, 1, 3, 6, 4]),
  (13, [1, 3, 7, 0, 4]),
  (13, [0, 1, 3, 6, 5]),
  (13, [1, 3, 7, 0, 5]),
  (86, [0, 3, 1, 7, 6]),
  (76, [0, 4, 5, 1, 6]),
  (12, [0, 4, 5, 1, 7]),
  (3, [0, 1, 6, 4, 7]),
  (3, [0, 1, 6, 5, 7]),
  (76, [2, 4, 5, 0, 3]),
  (13, [0, 2, 3, 6, 4]),
  (13, [2, 3, 7, 0, 4]),
  (13, [0, 2, 3, 6, 5]),
  (13, [2, 3, 7, 0, 5]),
  (86, [0, 3, 2, 7, 6]),
  (76, [0, 4, 5, 2, 6]),
  (12, [0, 4, 5, 2, 7]),
  (3, [0, 2, 6, 4, 7]),
  (3, [0, 2, 6, 5, 7]),
  (12, [0, 4, 5, 6, 3]),
  (12, [3, 4, 5, 7, 0]),
  (12, [0, 3, 7, 6, 4]),
  (12, [0, 3, 7, 6, 5]),
  (12, [0, 4, 5, 6, 7]),
  (76, [3, 4, 5, 1, 2]),
  (3, [3, 1, 2, 4, 6]),
  (11, [3, 1, 2, 7, 4]),
  (3, [3, 1, 2, 5, 6]),
  (11, [3, 1, 2, 7, 5]),
  (11, [3, 1, 2, 7, 6]),
  (1, [4, 5, 1, 2, 6]),
  (1, [4, 5, 1, 2, 7]),
  (0, [1, 2, 4, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (12, [1, 4, 5, 3, 6]),
  (76, [3, 4, 5, 1, 7]),
  (3, [3, 1, 7, 4, 6]),
  (3, [3, 1, 7, 5, 6]),
  (1, [4, 5, 1, 6, 7]),
  (12, [2, 4, 5, 3, 6]),
  (76, [3, 4, 5, 2, 7]),
  (3, [3, 2, 7, 4, 6]),
  (3, [3, 2, 7, 5, 6]),
  (1, [4, 5, 2, 6, 7]),
  (12, [3, 4, 5, 7, 6])
]
theorem tagsOK204_5 : checkFootprintTags host204 5 tags204_5 = true := by decide +kernel
theorem tagLabelsOK204_5 : checkTagLabels models5 tags204_5 = true := by decide +kernel

def tags204_6 : List (RootTag 8) := [
  (3296, [0, 3, 4, 5, 1, 2]),
  (94, [0, 3, 1, 2, 6, 4]),
  (94, [3, 0, 1, 2, 7, 4]),
  (94, [0, 3, 1, 2, 6, 5]),
  (94, [3, 0, 1, 2, 7, 5]),
  (1182, [0, 3, 1, 2, 7, 6]),
  (1100, [0, 4, 5, 1, 2, 6]),
  (76, [0, 4, 5, 1, 2, 7]),
  (11, [0, 1, 2, 6, 4, 7]),
  (11, [0, 1, 2, 6, 5, 7]),
  (1185, [0, 1, 4, 5, 3, 6]),
  (1185, [1, 3, 4, 5, 7, 0]),
  (86, [0, 3, 1, 7, 6, 4]),
  (86, [0, 3, 1, 7, 6, 5]),
  (76, [0, 4, 5, 1, 6, 7]),
  (1185, [0, 2, 4, 5, 3, 6]),
  (1185, [2, 3, 4, 5, 7, 0]),
  (86, [0, 3, 2, 7, 6, 4]),
  (86, [0, 3, 2, 7, 6, 5]),
  (76, [0, 4, 5, 2, 6, 7]),
  (1184, [0, 3, 4, 5, 7, 6]),
  (76, [3, 4, 5, 1, 2, 6]),
  (1100, [3, 4, 5, 1, 2, 7]),
  (11, [3, 1, 2, 7, 4, 6]),
  (11, [3, 1, 2, 7, 5, 6]),
  (1, [4, 5, 1, 2, 6, 7]),
  (76, [3, 4, 5, 1, 7, 6]),
  (76, [3, 4, 5, 2, 7, 6])
]
theorem tagsOK204_6 : checkFootprintTags host204 6 tags204_6 = true := by decide +kernel
theorem tagLabelsOK204_6 : checkTagLabels models6 tags204_6 = true := by decide +kernel

theorem valueTagged204_0 : bTagged0 host204 tags204_4 tags204_5 tags204_6 = -12937674783744000000000000 := by decide +kernel
theorem valueTagged204_1 : bTagged1 host204 tags204_4 tags204_5 tags204_6 = 743681163264000000000000 := by decide +kernel
theorem valueTagged204_2 : bTagged2 host204 tags204_4 tags204_5 tags204_6 = -405415938240000000000000 := by decide +kernel
theorem valueTagged204_3 : bTagged3 host204 tags204_4 tags204_5 tags204_6 = 0 := by decide +kernel
theorem valueTagged204_4 : bTagged4 host204 tags204_4 tags204_5 tags204_6 = 0 := by decide +kernel
theorem valueTagged204_5 : bTagged5 host204 tags204_4 tags204_5 tags204_6 = -1510241406651103754112000 := by decide +kernel
theorem valueTagged204_6 : bTagged6 host204 tags204_4 tags204_5 tags204_6 = 11224290936630638561011200 := by decide +kernel
theorem valueTagged204_7 : bTagged7 host204 tags204_4 tags204_5 tags204_6 = -7868519716160416318272000 := by decide +kernel
theorem valueTagged204_8 : bTagged8 host204 tags204_4 tags204_5 tags204_6 = 0 := by decide +kernel
theorem valueTagged204_9 : bTagged9 host204 tags204_4 tags204_5 tags204_6 = -3779467442556466083609600 := by decide +kernel
theorem valueTagged204_10 : bTagged10 host204 tags204_4 tags204_5 tags204_6 = 0 := by decide +kernel
theorem valueTagged204_11 : bTagged11 host204 tags204_4 tags204_5 tags204_6 = 0 := by decide +kernel
theorem valueTagged204_12 : bTagged12 host204 tags204_4 tags204_5 tags204_6 = -3198809757814614074649600 := by decide +kernel
theorem valueTagged204_13 : bTagged13 host204 tags204_4 tags204_5 tags204_6 = 0 := by decide +kernel
theorem valueTagged204_14 : bTagged14 host204 tags204_4 tags204_5 tags204_6 = -239780835916804167696000 := by decide +kernel
theorem valueTagged204_15 : bTagged15 host204 tags204_4 tags204_5 tags204_6 = -2182035308988828320985600 := by decide +kernel
theorem valueTagged204_16 : bTagged16 host204 tags204_4 tags204_5 tags204_6 = 12662200850966800017561600 := by decide +kernel
theorem valueTagged204_17 : bTagged17 host204 tags204_4 tags204_5 tags204_6 = 0 := by decide +kernel
theorem valueTagged204_18 : bTagged18 host204 tags204_4 tags204_5 tags204_6 = -95549906605241455334400 := by decide +kernel
theorem valueTagged204_19 : bTagged19 host204 tags204_4 tags204_5 tags204_6 = 381918779064835164673920 := by decide +kernel
end Erdos23Certificate103R1H8Core
