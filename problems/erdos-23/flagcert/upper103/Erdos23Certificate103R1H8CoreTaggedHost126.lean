import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags126_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [0, 1, 5, 4]),
  (3, [1, 0, 6, 4]),
  (1, [0, 1, 4, 7]),
  (13, [0, 1, 6, 5]),
  (13, [0, 5, 7, 1]),
  (13, [1, 6, 7, 0]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (1, [0, 2, 3, 6]),
  (1, [0, 2, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [0, 2, 5, 6]),
  (13, [0, 5, 7, 2]),
  (12, [0, 6, 7, 2]),
  (12, [0, 3, 4, 5]),
  (1, [3, 4, 0, 6]),
  (1, [3, 4, 0, 7]),
  (1, [0, 5, 3, 6]),
  (3, [5, 0, 7, 3]),
  (1, [6, 7, 0, 3]),
  (1, [0, 5, 4, 6]),
  (3, [5, 0, 7, 4]),
  (1, [6, 7, 0, 4]),
  (13, [5, 7, 6, 0]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (3, [1, 3, 6, 2]),
  (1, [1, 3, 2, 7]),
  (1, [2, 4, 1, 5]),
  (12, [1, 2, 4, 6]),
  (1, [2, 4, 1, 7]),
  (1, [1, 6, 2, 5]),
  (1, [5, 7, 1, 2]),
  (3, [6, 1, 7, 2]),
  (3, [3, 1, 4, 5]),
  (13, [1, 3, 4, 6]),
  (3, [3, 1, 4, 7]),
  (3, [1, 3, 6, 5]),
  (12, [1, 5, 7, 3]),
  (13, [1, 6, 7, 3]),
  (1, [1, 6, 4, 5]),
  (1, [5, 7, 1, 4]),
  (3, [6, 1, 7, 4]),
  (13, [6, 7, 5, 1]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (0, [2, 3, 5, 6]),
  (1, [5, 7, 2, 3]),
  (1, [6, 7, 2, 3]),
  (1, [2, 4, 5, 6]),
  (12, [2, 5, 7, 4]),
  (12, [2, 6, 7, 4]),
  (3, [7, 5, 6, 2]),
  (1, [3, 4, 5, 6]),
  (12, [3, 5, 7, 4]),
  (12, [3, 6, 7, 4]),
  (3, [7, 5, 6, 3]),
  (3, [7, 5, 6, 4])
]
theorem tagsOK126_4 : checkFootprintTags host126 4 tags126_4 = true := by decide +kernel
theorem tagLabelsOK126_4 : checkTagLabels models4 tags126_4 = true := by decide +kernel

def tags126_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (77, [1, 0, 2, 3, 6]),
  (13, [0, 1, 3, 2, 7]),
  (77, [0, 2, 4, 1, 5]),
  (86, [1, 2, 0, 4, 6]),
  (13, [0, 2, 4, 1, 7]),
  (77, [0, 1, 6, 2, 5]),
  (77, [0, 5, 7, 1, 2]),
  (86, [0, 6, 1, 7, 2]),
  (86, [0, 3, 1, 4, 5]),
  (77, [1, 3, 4, 0, 6]),
  (13, [1, 3, 4, 0, 7]),
  (77, [1, 0, 5, 3, 6]),
  (86, [1, 5, 0, 7, 3]),
  (77, [1, 6, 7, 0, 3]),
  (13, [0, 1, 6, 5, 4]),
  (13, [0, 5, 7, 1, 4]),
  (13, [1, 6, 7, 0, 4]),
  (236, [0, 6, 7, 5, 1]),
  (86, [0, 4, 2, 3, 5]),
  (13, [2, 4, 3, 0, 6]),
  (13, [2, 4, 3, 0, 7]),
  (3, [0, 2, 5, 3, 6]),
  (13, [0, 5, 7, 2, 3]),
  (12, [0, 6, 7, 2, 3]),
  (13, [0, 2, 4, 5, 6]),
  (86, [2, 5, 0, 7, 4]),
  (76, [2, 6, 7, 0, 4]),
  (86, [0, 7, 5, 6, 2]),
  (12, [0, 3, 4, 5, 6]),
  (76, [5, 3, 4, 0, 7]),
  (12, [3, 6, 7, 4, 0]),
  (13, [5, 7, 6, 0, 3]),
  (13, [5, 7, 6, 0, 4]),
  (13, [3, 4, 2, 1, 5]),
  (86, [1, 4, 3, 2, 6]),
  (13, [3, 4, 2, 1, 7]),
  (3, [1, 3, 6, 2, 5]),
  (12, [1, 5, 7, 3, 2]),
  (13, [1, 6, 7, 3, 2]),
  (12, [1, 2, 4, 6, 5]),
  (12, [2, 5, 7, 4, 1]),
  (76, [6, 2, 4, 1, 7]),
  (13, [6, 7, 5, 1, 2]),
  (13, [1, 3, 4, 6, 5]),
  (76, [3, 5, 7, 1, 4]),
  (86, [3, 6, 1, 7, 4]),
  (86, [1, 7, 6, 5, 3]),
  (13, [6, 7, 5, 1, 4]),
  (3, [4, 2, 3, 5, 6]),
  (76, [4, 5, 7, 2, 3]),
  (76, [4, 6, 7, 2, 3]),
  (3, [7, 5, 6, 2, 3]),
  (76, [7, 2, 4, 5, 6]),
  (76, [7, 3, 4, 5, 6])
]
theorem tagsOK126_5 : checkFootprintTags host126 5 tags126_5 = true := by decide +kernel
theorem tagLabelsOK126_5 : checkTagLabels models5 tags126_5 = true := by decide +kernel

def tags126_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (1260, [1, 2, 4, 3, 0, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (1109, [0, 1, 3, 6, 2, 5]),
  (1187, [0, 1, 5, 7, 3, 2]),
  (1187, [1, 0, 6, 7, 2, 3]),
  (1187, [0, 1, 2, 4, 6, 5]),
  (1187, [0, 2, 5, 7, 4, 1]),
  (1196, [2, 6, 1, 0, 7, 4]),
  (1260, [0, 6, 7, 5, 1, 2]),
  (1187, [1, 0, 3, 4, 5, 6]),
  (1196, [3, 5, 0, 1, 7, 4]),
  (1187, [1, 3, 6, 7, 4, 0]),
  (1260, [1, 5, 7, 6, 0, 3]),
  (236, [0, 6, 7, 5, 1, 4]),
  (86, [0, 4, 2, 3, 5, 6]),
  (1196, [4, 5, 0, 2, 7, 3]),
  (1185, [2, 4, 6, 7, 3, 0]),
  (86, [0, 7, 5, 6, 2, 3]),
  (1196, [2, 7, 5, 0, 6, 4]),
  (1185, [5, 7, 3, 4, 6, 0]),
  (86, [1, 4, 3, 2, 6, 5]),
  (1185, [3, 4, 5, 7, 2, 1]),
  (1196, [4, 6, 1, 3, 7, 2]),
  (86, [1, 7, 6, 5, 3, 2]),
  (1185, [6, 7, 2, 4, 5, 1]),
  (1196, [3, 7, 6, 1, 5, 4]),
  (1108, [4, 7, 5, 6, 2, 3])
]
theorem tagsOK126_6 : checkFootprintTags host126 6 tags126_6 = true := by decide +kernel
theorem tagLabelsOK126_6 : checkTagLabels models6 tags126_6 = true := by decide +kernel

theorem valueTagged126_0 : bTagged0 host126 tags126_4 tags126_5 tags126_6 = -9271267051622400000000000 := by decide +kernel
theorem valueTagged126_1 : bTagged1 host126 tags126_4 tags126_5 tags126_6 = 0 := by decide +kernel
theorem valueTagged126_2 : bTagged2 host126 tags126_4 tags126_5 tags126_6 = -1708525066176000000000000 := by decide +kernel
theorem valueTagged126_3 : bTagged3 host126 tags126_4 tags126_5 tags126_6 = 0 := by decide +kernel
theorem valueTagged126_4 : bTagged4 host126 tags126_4 tags126_5 tags126_6 = 0 := by decide +kernel
theorem valueTagged126_5 : bTagged5 host126 tags126_4 tags126_5 tags126_6 = 0 := by decide +kernel
theorem valueTagged126_6 : bTagged6 host126 tags126_4 tags126_5 tags126_6 = 0 := by decide +kernel
theorem valueTagged126_7 : bTagged7 host126 tags126_4 tags126_5 tags126_6 = 2337420801168159993792000 := by decide +kernel
theorem valueTagged126_8 : bTagged8 host126 tags126_4 tags126_5 tags126_6 = 9550892500768754745724800 := by decide +kernel
theorem valueTagged126_9 : bTagged9 host126 tags126_4 tags126_5 tags126_6 = -1824437027353251207052800 := by decide +kernel
theorem valueTagged126_10 : bTagged10 host126 tags126_4 tags126_5 tags126_6 = 8269024957708508452224000 := by decide +kernel
theorem valueTagged126_11 : bTagged11 host126 tags126_4 tags126_5 tags126_6 = -10010325049876031356569600 := by decide +kernel
theorem valueTagged126_12 : bTagged12 host126 tags126_4 tags126_5 tags126_6 = 0 := by decide +kernel
theorem valueTagged126_13 : bTagged13 host126 tags126_4 tags126_5 tags126_6 = 0 := by decide +kernel
theorem valueTagged126_14 : bTagged14 host126 tags126_4 tags126_5 tags126_6 = 0 := by decide +kernel
theorem valueTagged126_15 : bTagged15 host126 tags126_4 tags126_5 tags126_6 = 0 := by decide +kernel
theorem valueTagged126_16 : bTagged16 host126 tags126_4 tags126_5 tags126_6 = 0 := by decide +kernel
theorem valueTagged126_17 : bTagged17 host126 tags126_4 tags126_5 tags126_6 = 2923158056166038803077120 := by decide +kernel
theorem valueTagged126_18 : bTagged18 host126 tags126_4 tags126_5 tags126_6 = -294143361954241980150720 := by decide +kernel
theorem valueTagged126_19 : bTagged19 host126 tags126_4 tags126_5 tags126_6 = -30020499932026304701440 := by decide +kernel
end Erdos23Certificate103R1H8Core
