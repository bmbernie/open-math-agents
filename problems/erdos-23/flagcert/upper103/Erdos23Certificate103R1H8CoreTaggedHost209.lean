import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags209_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (3, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (3, [1, 0, 3, 4]),
  (3, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (12, [0, 4, 5, 1]),
  (12, [0, 4, 6, 1]),
  (1, [0, 1, 4, 7]),
  (1, [0, 1, 5, 6]),
  (12, [0, 5, 7, 1]),
  (1, [0, 1, 6, 7]),
  (3, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (12, [0, 4, 5, 2]),
  (12, [0, 4, 6, 2]),
  (1, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (12, [0, 5, 7, 2]),
  (1, [0, 2, 6, 7]),
  (1, [4, 5, 0, 3]),
  (1, [4, 6, 0, 3]),
  (0, [0, 3, 4, 7]),
  (0, [0, 3, 5, 6]),
  (1, [5, 7, 0, 3]),
  (0, [0, 3, 6, 7]),
  (3, [4, 5, 6, 0]),
  (3, [5, 4, 7, 0]),
  (1, [4, 6, 0, 7]),
  (1, [5, 7, 0, 6]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (1, [4, 5, 1, 2]),
  (1, [4, 6, 1, 2]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (1, [5, 7, 1, 2]),
  (0, [1, 2, 6, 7]),
  (12, [1, 4, 5, 3]),
  (12, [1, 4, 6, 3]),
  (1, [1, 3, 4, 7]),
  (1, [1, 3, 5, 6]),
  (12, [1, 5, 7, 3]),
  (1, [1, 3, 6, 7]),
  (3, [4, 5, 6, 1]),
  (3, [5, 4, 7, 1]),
  (1, [4, 6, 1, 7]),
  (1, [5, 7, 1, 6]),
  (12, [2, 4, 5, 3]),
  (12, [2, 4, 6, 3]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (12, [2, 5, 7, 3]),
  (1, [2, 3, 6, 7]),
  (3, [4, 5, 6, 2]),
  (3, [5, 4, 7, 2]),
  (1, [4, 6, 2, 7]),
  (1, [5, 7, 2, 6]),
  (3, [4, 5, 6, 3]),
  (3, [5, 4, 7, 3]),
  (1, [4, 6, 3, 7]),
  (1, [5, 7, 3, 6]),
  (13, [4, 5, 7, 6])
]
theorem tagsOK209_4 : checkFootprintTags host209 4 tags209_4 = true := by decide +kernel
theorem tagLabelsOK209_4 : checkTagLabels models4 tags209_4 = true := by decide +kernel

def tags209_5 : List (RootTag 8) := [
  (30, [0, 3, 1, 2, 4]),
  (30, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (76, [0, 4, 5, 1, 2]),
  (76, [0, 4, 6, 1, 2]),
  (3, [0, 1, 2, 4, 7]),
  (3, [0, 1, 2, 5, 6]),
  (76, [0, 5, 7, 1, 2]),
  (3, [0, 1, 2, 6, 7]),
  (76, [1, 4, 5, 0, 3]),
  (76, [1, 4, 6, 0, 3]),
  (3, [1, 0, 3, 4, 7]),
  (3, [1, 0, 3, 5, 6]),
  (76, [1, 5, 7, 0, 3]),
  (3, [1, 0, 3, 6, 7]),
  (76, [4, 0, 1, 5, 6]),
  (76, [5, 0, 1, 4, 7]),
  (12, [0, 4, 6, 1, 7]),
  (12, [0, 5, 7, 1, 6]),
  (76, [2, 4, 5, 0, 3]),
  (76, [2, 4, 6, 0, 3]),
  (3, [2, 0, 3, 4, 7]),
  (3, [2, 0, 3, 5, 6]),
  (76, [2, 5, 7, 0, 3]),
  (3, [2, 0, 3, 6, 7]),
  (76, [4, 0, 2, 5, 6]),
  (76, [5, 0, 2, 4, 7]),
  (12, [0, 4, 6, 2, 7]),
  (12, [0, 5, 7, 2, 6]),
  (3, [4, 5, 6, 0, 3]),
  (3, [5, 4, 7, 0, 3]),
  (1, [4, 6, 0, 3, 7]),
  (1, [5, 7, 0, 3, 6]),
  (13, [4, 5, 7, 6, 0]),
  (76, [3, 4, 5, 1, 2]),
  (76, [3, 4, 6, 1, 2]),
  (3, [3, 1, 2, 4, 7]),
  (3, [3, 1, 2, 5, 6]),
  (76, [3, 5, 7, 1, 2]),
  (3, [3, 1, 2, 6, 7]),
  (3, [4, 5, 6, 1, 2]),
  (3, [5, 4, 7, 1, 2]),
  (1, [4, 6, 1, 2, 7]),
  (1, [5, 7, 1, 2, 6]),
  (76, [4, 1, 3, 5, 6]),
  (76, [5, 1, 3, 4, 7]),
  (12, [1, 4, 6, 3, 7]),
  (12, [1, 5, 7, 3, 6]),
  (13, [4, 5, 7, 6, 1]),
  (76, [4, 2, 3, 5, 6]),
  (76, [5, 2, 3, 4, 7]),
  (12, [2, 4, 6, 3, 7]),
  (12, [2, 5, 7, 3, 6]),
  (13, [4, 5, 7, 6, 2]),
  (13, [4, 5, 7, 6, 3])
]
theorem tagsOK209_5 : checkFootprintTags host209 5 tags209_5 = true := by decide +kernel
theorem tagLabelsOK209_5 : checkTagLabels models5 tags209_5 = true := by decide +kernel

def tags209_6 : List (RootTag 8) := [
  (3296, [0, 3, 4, 5, 1, 2]),
  (3296, [0, 3, 4, 6, 1, 2]),
  (30, [0, 3, 1, 2, 4, 7]),
  (30, [0, 3, 1, 2, 5, 6]),
  (3296, [0, 3, 5, 7, 1, 2]),
  (30, [0, 3, 1, 2, 6, 7]),
  (1108, [0, 4, 5, 6, 1, 2]),
  (1108, [0, 5, 4, 7, 1, 2]),
  (76, [0, 4, 6, 1, 2, 7]),
  (76, [0, 5, 7, 1, 2, 6]),
  (1108, [1, 4, 5, 6, 0, 3]),
  (1108, [1, 5, 4, 7, 0, 3]),
  (76, [1, 4, 6, 0, 3, 7]),
  (76, [1, 5, 7, 0, 3, 6]),
  (1185, [4, 5, 0, 1, 7, 6]),
  (1108, [2, 4, 5, 6, 0, 3]),
  (1108, [2, 5, 4, 7, 0, 3]),
  (76, [2, 4, 6, 0, 3, 7]),
  (76, [2, 5, 7, 0, 3, 6]),
  (1185, [4, 5, 0, 2, 7, 6]),
  (13, [4, 5, 7, 6, 0, 3]),
  (1108, [3, 4, 5, 6, 1, 2]),
  (1108, [3, 5, 4, 7, 1, 2]),
  (76, [3, 4, 6, 1, 2, 7]),
  (76, [3, 5, 7, 1, 2, 6]),
  (13, [4, 5, 7, 6, 1, 2]),
  (1185, [4, 5, 1, 3, 7, 6]),
  (1185, [4, 5, 2, 3, 7, 6])
]
theorem tagsOK209_6 : checkFootprintTags host209 6 tags209_6 = true := by decide +kernel
theorem tagLabelsOK209_6 : checkTagLabels models6 tags209_6 = true := by decide +kernel

theorem valueTagged209_0 : bTagged0 host209 tags209_4 tags209_5 tags209_6 = -14879851918848000000000000 := by decide +kernel
theorem valueTagged209_1 : bTagged1 host209 tags209_4 tags209_5 tags209_6 = 0 := by decide +kernel
theorem valueTagged209_2 : bTagged2 host209 tags209_4 tags209_5 tags209_6 = 2530433901312000000000000 := by decide +kernel
theorem valueTagged209_3 : bTagged3 host209 tags209_4 tags209_5 tags209_6 = 0 := by decide +kernel
theorem valueTagged209_4 : bTagged4 host209 tags209_4 tags209_5 tags209_6 = 0 := by decide +kernel
theorem valueTagged209_5 : bTagged5 host209 tags209_4 tags209_5 tags209_6 = 0 := by decide +kernel
theorem valueTagged209_6 : bTagged6 host209 tags209_4 tags209_5 tags209_6 = -45078902566284244941504000 := by decide +kernel
theorem valueTagged209_7 : bTagged7 host209 tags209_4 tags209_5 tags209_6 = 0 := by decide +kernel
theorem valueTagged209_8 : bTagged8 host209 tags209_4 tags209_5 tags209_6 = -41236739779348132914470400 := by decide +kernel
theorem valueTagged209_9 : bTagged9 host209 tags209_4 tags209_5 tags209_6 = 38530644643623884084121600 := by decide +kernel
theorem valueTagged209_10 : bTagged10 host209 tags209_4 tags209_5 tags209_6 = 0 := by decide +kernel
theorem valueTagged209_11 : bTagged11 host209 tags209_4 tags209_5 tags209_6 = 0 := by decide +kernel
theorem valueTagged209_12 : bTagged12 host209 tags209_4 tags209_5 tags209_6 = 51566530939547150447078400 := by decide +kernel
theorem valueTagged209_13 : bTagged13 host209 tags209_4 tags209_5 tags209_6 = 0 := by decide +kernel
theorem valueTagged209_14 : bTagged14 host209 tags209_4 tags209_5 tags209_6 = 0 := by decide +kernel
theorem valueTagged209_15 : bTagged15 host209 tags209_4 tags209_5 tags209_6 = 6670408116077210688307200 := by decide +kernel
theorem valueTagged209_16 : bTagged16 host209 tags209_4 tags209_5 tags209_6 = 0 := by decide +kernel
theorem valueTagged209_17 : bTagged17 host209 tags209_4 tags209_5 tags209_6 = 4428083036061644636160 := by decide +kernel
theorem valueTagged209_18 : bTagged18 host209 tags209_4 tags209_5 tags209_6 = 1782429703846718938790400 := by decide +kernel
theorem valueTagged209_19 : bTagged19 host209 tags209_4 tags209_5 tags209_6 = 52497333404012858845440 := by decide +kernel
end Erdos23Certificate103R1H8Core
