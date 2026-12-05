import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags144_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (1, [0, 1, 4, 6]),
  (1, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (12, [0, 6, 7, 1]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (1, [0, 2, 3, 6]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [2, 0, 5, 6]),
  (3, [2, 0, 5, 7]),
  (12, [0, 6, 7, 2]),
  (1, [3, 4, 0, 5]),
  (1, [3, 4, 0, 6]),
  (1, [3, 4, 0, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (1, [6, 7, 0, 3]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (1, [6, 7, 0, 4]),
  (1, [6, 7, 0, 5]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (1, [1, 3, 2, 6]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (1, [6, 7, 1, 2]),
  (13, [1, 3, 4, 5]),
  (3, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (12, [1, 6, 7, 3]),
  (1, [1, 5, 4, 6]),
  (1, [1, 5, 4, 7]),
  (1, [6, 7, 1, 4]),
  (12, [1, 6, 7, 5]),
  (13, [2, 4, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (1, [2, 5, 3, 6]),
  (1, [2, 5, 3, 7]),
  (1, [6, 7, 2, 3]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (12, [2, 6, 7, 4]),
  (12, [2, 6, 7, 5]),
  (1, [3, 4, 5, 6]),
  (1, [3, 4, 5, 7]),
  (12, [3, 6, 7, 4]),
  (1, [6, 7, 3, 5]),
  (1, [6, 7, 4, 5])
]
theorem tagsOK144_4 : checkFootprintTags host144 4 tags144_4 = true := by decide +kernel
theorem tagLabelsOK144_4 : checkTagLabels models4 tags144_4 = true := by decide +kernel

def tags144_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (13, [0, 1, 3, 2, 6]),
  (13, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (13, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (30, [0, 5, 1, 2, 6]),
  (30, [0, 5, 1, 2, 7]),
  (76, [0, 6, 7, 1, 2]),
  (77, [1, 3, 4, 0, 5]),
  (13, [1, 3, 4, 0, 6]),
  (13, [1, 3, 4, 0, 7]),
  (11, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (76, [1, 6, 7, 0, 3]),
  (3, [1, 0, 5, 4, 6]),
  (3, [1, 0, 5, 4, 7]),
  (12, [0, 6, 7, 1, 4]),
  (76, [1, 6, 7, 0, 5]),
  (77, [2, 4, 3, 0, 5]),
  (13, [2, 4, 3, 0, 6]),
  (13, [2, 4, 3, 0, 7]),
  (3, [2, 0, 5, 3, 6]),
  (3, [2, 0, 5, 3, 7]),
  (12, [0, 6, 7, 2, 3]),
  (11, [2, 0, 4, 5, 6]),
  (11, [2, 0, 4, 5, 7]),
  (76, [2, 6, 7, 0, 4]),
  (76, [2, 6, 7, 0, 5]),
  (1, [3, 4, 0, 5, 6]),
  (1, [3, 4, 0, 5, 7]),
  (12, [3, 6, 7, 4, 0]),
  (1, [6, 7, 0, 3, 5]),
  (1, [6, 7, 0, 4, 5]),
  (236, [1, 2, 4, 3, 5]),
  (13, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (13, [1, 5, 2, 3, 6]),
  (13, [1, 5, 2, 3, 7]),
  (12, [1, 6, 7, 3, 2]),
  (13, [2, 5, 1, 4, 6]),
  (13, [2, 5, 1, 4, 7]),
  (12, [2, 6, 7, 4, 1]),
  (76, [5, 6, 7, 1, 2]),
  (13, [1, 3, 4, 5, 6]),
  (13, [1, 3, 4, 5, 7]),
  (76, [3, 6, 7, 1, 4]),
  (76, [1, 6, 7, 3, 5]),
  (12, [1, 6, 7, 5, 4]),
  (13, [2, 4, 3, 5, 6]),
  (13, [2, 4, 3, 5, 7]),
  (76, [4, 6, 7, 2, 3]),
  (12, [2, 6, 7, 5, 3]),
  (76, [2, 6, 7, 4, 5]),
  (12, [3, 6, 7, 4, 5])
]
theorem tagsOK144_5 : checkFootprintTags host144 5 tags144_5 = true := by decide +kernel
theorem tagLabelsOK144_5 : checkTagLabels models5 tags144_5 = true := by decide +kernel

def tags144_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (236, [0, 3, 4, 2, 1, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (94, [1, 2, 0, 5, 3, 6]),
  (94, [1, 2, 0, 5, 3, 7]),
  (1185, [0, 1, 6, 7, 3, 2]),
  (94, [2, 1, 0, 5, 4, 6]),
  (94, [2, 1, 0, 5, 4, 7]),
  (1185, [0, 2, 6, 7, 4, 1]),
  (3296, [0, 5, 6, 7, 1, 2]),
  (77, [1, 3, 4, 0, 5, 6]),
  (77, [1, 3, 4, 0, 5, 7]),
  (1185, [1, 3, 6, 7, 4, 0]),
  (1100, [1, 6, 7, 0, 3, 5]),
  (76, [1, 6, 7, 0, 5, 4]),
  (77, [2, 4, 3, 0, 5, 6]),
  (77, [2, 4, 3, 0, 5, 7]),
  (1185, [2, 4, 6, 7, 3, 0]),
  (76, [2, 6, 7, 0, 5, 3]),
  (1100, [2, 6, 7, 0, 4, 5]),
  (12, [3, 6, 7, 4, 0, 5]),
  (236, [1, 2, 4, 3, 5, 6]),
  (236, [1, 2, 4, 3, 5, 7]),
  (1185, [3, 4, 6, 7, 2, 1]),
  (1185, [1, 5, 6, 7, 2, 3]),
  (1185, [2, 5, 6, 7, 1, 4]),
  (1185, [1, 3, 6, 7, 4, 5]),
  (1185, [2, 4, 6, 7, 3, 5])
]
theorem tagsOK144_6 : checkFootprintTags host144 6 tags144_6 = true := by decide +kernel
theorem tagLabelsOK144_6 : checkTagLabels models6 tags144_6 = true := by decide +kernel

theorem valueTagged144_0 : bTagged0 host144 tags144_4 tags144_5 tags144_6 = -10115497442073600000000000 := by decide +kernel
theorem valueTagged144_1 : bTagged1 host144 tags144_4 tags144_5 tags144_6 = 0 := by decide +kernel
theorem valueTagged144_2 : bTagged2 host144 tags144_4 tags144_5 tags144_6 = -1799659325568000000000000 := by decide +kernel
theorem valueTagged144_3 : bTagged3 host144 tags144_4 tags144_5 tags144_6 = 0 := by decide +kernel
theorem valueTagged144_4 : bTagged4 host144 tags144_4 tags144_5 tags144_6 = 0 := by decide +kernel
theorem valueTagged144_5 : bTagged5 host144 tags144_4 tags144_5 tags144_6 = 0 := by decide +kernel
theorem valueTagged144_6 : bTagged6 host144 tags144_4 tags144_5 tags144_6 = -42347065280952488105664000 := by decide +kernel
theorem valueTagged144_7 : bTagged7 host144 tags144_4 tags144_5 tags144_6 = -2087612895337370193945600 := by decide +kernel
theorem valueTagged144_8 : bTagged8 host144 tags144_4 tags144_5 tags144_6 = 0 := by decide +kernel
theorem valueTagged144_9 : bTagged9 host144 tags144_4 tags144_5 tags144_6 = 12883798579922670233952000 := by decide +kernel
theorem valueTagged144_10 : bTagged10 host144 tags144_4 tags144_5 tags144_6 = 0 := by decide +kernel
theorem valueTagged144_11 : bTagged11 host144 tags144_4 tags144_5 tags144_6 = -3732812132455601177656320 := by decide +kernel
theorem valueTagged144_12 : bTagged12 host144 tags144_4 tags144_5 tags144_6 = 15847825087369385925350400 := by decide +kernel
theorem valueTagged144_13 : bTagged13 host144 tags144_4 tags144_5 tags144_6 = 17736356136032603562470400 := by decide +kernel
theorem valueTagged144_14 : bTagged14 host144 tags144_4 tags144_5 tags144_6 = 0 := by decide +kernel
theorem valueTagged144_15 : bTagged15 host144 tags144_4 tags144_5 tags144_6 = 13790139972011635179225600 := by decide +kernel
theorem valueTagged144_16 : bTagged16 host144 tags144_4 tags144_5 tags144_6 = 0 := by decide +kernel
theorem valueTagged144_17 : bTagged17 host144 tags144_4 tags144_5 tags144_6 = -186414125334097657363200 := by decide +kernel
theorem valueTagged144_18 : bTagged18 host144 tags144_4 tags144_5 tags144_6 = -5789379980855857900800 := by decide +kernel
theorem valueTagged144_19 : bTagged19 host144 tags144_4 tags144_5 tags144_6 = -41444642877389529912960 := by decide +kernel
end Erdos23Certificate103R1H8Core
