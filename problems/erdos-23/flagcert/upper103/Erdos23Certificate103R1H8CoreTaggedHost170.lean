import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags170_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (13, [1, 3, 6, 0]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (1, [0, 1, 4, 6]),
  (1, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (12, [0, 6, 7, 1]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (12, [0, 3, 6, 2]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [2, 0, 5, 6]),
  (3, [2, 0, 5, 7]),
  (12, [0, 6, 7, 2]),
  (1, [3, 4, 0, 5]),
  (3, [3, 4, 6, 0]),
  (1, [3, 4, 0, 7]),
  (1, [3, 6, 0, 5]),
  (0, [0, 3, 5, 7]),
  (3, [6, 3, 7, 0]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (1, [6, 7, 0, 4]),
  (1, [6, 7, 0, 5]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (3, [3, 1, 6, 2]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (1, [6, 7, 1, 2]),
  (13, [1, 3, 4, 5]),
  (11, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (13, [1, 3, 6, 5]),
  (3, [1, 3, 5, 7]),
  (13, [3, 6, 7, 1]),
  (1, [1, 5, 4, 6]),
  (1, [1, 5, 4, 7]),
  (1, [6, 7, 1, 4]),
  (12, [1, 6, 7, 5]),
  (13, [2, 4, 3, 5]),
  (13, [3, 4, 2, 6]),
  (3, [4, 2, 3, 7]),
  (12, [2, 3, 6, 5]),
  (1, [2, 5, 3, 7]),
  (3, [6, 3, 7, 2]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (12, [2, 6, 7, 4]),
  (12, [2, 6, 7, 5]),
  (3, [3, 4, 6, 5]),
  (1, [3, 4, 5, 7]),
  (13, [3, 6, 7, 4]),
  (3, [6, 3, 7, 5]),
  (1, [6, 7, 4, 5])
]
theorem tagsOK170_4 : checkFootprintTags host170 4 tags170_4 = true := by decide +kernel
theorem tagLabelsOK170_4 : checkTagLabels models4 tags170_4 = true := by decide +kernel

def tags170_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (86, [0, 3, 1, 6, 2]),
  (13, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (13, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (30, [0, 5, 1, 2, 6]),
  (30, [0, 5, 1, 2, 7]),
  (76, [0, 6, 7, 1, 2]),
  (77, [1, 3, 4, 0, 5]),
  (77, [3, 1, 0, 4, 6]),
  (13, [1, 3, 4, 0, 7]),
  (77, [1, 3, 6, 0, 5]),
  (11, [1, 0, 3, 5, 7]),
  (86, [1, 6, 3, 7, 0]),
  (3, [1, 0, 5, 4, 6]),
  (3, [1, 0, 5, 4, 7]),
  (12, [0, 6, 7, 1, 4]),
  (76, [1, 6, 7, 0, 5]),
  (77, [2, 4, 3, 0, 5]),
  (86, [2, 3, 4, 6, 0]),
  (13, [2, 4, 3, 0, 7]),
  (76, [2, 3, 6, 0, 5]),
  (3, [2, 0, 5, 3, 7]),
  (76, [6, 0, 2, 3, 7]),
  (11, [2, 0, 4, 5, 6]),
  (11, [2, 0, 4, 5, 7]),
  (76, [2, 6, 7, 0, 4]),
  (76, [2, 6, 7, 0, 5]),
  (3, [3, 4, 6, 0, 5]),
  (1, [3, 4, 0, 5, 7]),
  (13, [3, 6, 7, 4, 0]),
  (3, [6, 3, 7, 0, 5]),
  (1, [6, 7, 0, 4, 5]),
  (236, [1, 2, 4, 3, 5]),
  (77, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (86, [3, 5, 1, 2, 6]),
  (13, [1, 5, 2, 3, 7]),
  (13, [3, 6, 7, 1, 2]),
  (13, [2, 5, 1, 4, 6]),
  (13, [2, 5, 1, 4, 7]),
  (12, [2, 6, 7, 4, 1]),
  (76, [5, 6, 7, 1, 2]),
  (77, [3, 1, 5, 4, 6]),
  (13, [1, 3, 4, 5, 7]),
  (77, [3, 6, 7, 1, 4]),
  (86, [1, 6, 3, 7, 5]),
  (12, [1, 6, 7, 5, 4]),
  (86, [2, 3, 4, 6, 5]),
  (13, [2, 4, 3, 5, 7]),
  (86, [4, 6, 3, 7, 2]),
  (76, [6, 2, 5, 3, 7]),
  (76, [2, 6, 7, 4, 5]),
  (13, [3, 6, 7, 4, 5])
]
theorem tagsOK170_5 : checkFootprintTags host170 5 tags170_5 = true := by decide +kernel
theorem tagLabelsOK170_5 : checkTagLabels models5 tags170_5 = true := by decide +kernel

def tags170_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [3, 0, 2, 4, 1, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (3298, [1, 2, 3, 6, 0, 5]),
  (94, [1, 2, 0, 5, 3, 7]),
  (1196, [0, 6, 3, 1, 7, 2]),
  (94, [2, 1, 0, 5, 4, 6]),
  (94, [2, 1, 0, 5, 4, 7]),
  (1185, [0, 2, 6, 7, 4, 1]),
  (3296, [0, 5, 6, 7, 1, 2]),
  (1109, [1, 3, 4, 6, 0, 5]),
  (77, [1, 3, 4, 0, 5, 7]),
  (1187, [3, 1, 6, 7, 0, 4]),
  (1110, [1, 6, 3, 7, 0, 5]),
  (76, [1, 6, 7, 0, 5, 4]),
  (1110, [2, 3, 4, 6, 0, 5]),
  (77, [2, 4, 3, 0, 5, 7]),
  (1196, [2, 6, 3, 4, 7, 0]),
  (1108, [2, 6, 3, 7, 0, 5]),
  (1100, [2, 6, 7, 0, 4, 5]),
  (13, [3, 6, 7, 4, 0, 5]),
  (1260, [3, 2, 5, 1, 4, 6]),
  (236, [1, 2, 4, 3, 5, 7]),
  (1187, [3, 4, 6, 7, 2, 1]),
  (1196, [5, 6, 3, 1, 7, 2]),
  (1185, [2, 5, 6, 7, 1, 4]),
  (1187, [3, 1, 6, 7, 5, 4]),
  (1196, [2, 6, 3, 4, 7, 5])
]
theorem tagsOK170_6 : checkFootprintTags host170 6 tags170_6 = true := by decide +kernel
theorem tagLabelsOK170_6 : checkTagLabels models6 tags170_6 = true := by decide +kernel

theorem valueTagged170_0 : bTagged0 host170 tags170_4 tags170_5 tags170_6 = -4973776928064000000000000 := by decide +kernel
theorem valueTagged170_1 : bTagged1 host170 tags170_4 tags170_5 tags170_6 = 0 := by decide +kernel
theorem valueTagged170_2 : bTagged2 host170 tags170_4 tags170_5 tags170_6 = -793975648608000000000000 := by decide +kernel
theorem valueTagged170_3 : bTagged3 host170 tags170_4 tags170_5 tags170_6 = 0 := by decide +kernel
theorem valueTagged170_4 : bTagged4 host170 tags170_4 tags170_5 tags170_6 = 0 := by decide +kernel
theorem valueTagged170_5 : bTagged5 host170 tags170_4 tags170_5 tags170_6 = 0 := by decide +kernel
theorem valueTagged170_6 : bTagged6 host170 tags170_4 tags170_5 tags170_6 = -18505054182127551445324800 := by decide +kernel
theorem valueTagged170_7 : bTagged7 host170 tags170_4 tags170_5 tags170_6 = 1463285335813296039216000 := by decide +kernel
theorem valueTagged170_8 : bTagged8 host170 tags170_4 tags170_5 tags170_6 = 1499809120749488701008000 := by decide +kernel
theorem valueTagged170_9 : bTagged9 host170 tags170_4 tags170_5 tags170_6 = 3994592869759081095129600 := by decide +kernel
theorem valueTagged170_10 : bTagged10 host170 tags170_4 tags170_5 tags170_6 = 419755226937501317472000 := by decide +kernel
theorem valueTagged170_11 : bTagged11 host170 tags170_4 tags170_5 tags170_6 = -2380095291287587422516480 := by decide +kernel
theorem valueTagged170_12 : bTagged12 host170 tags170_4 tags170_5 tags170_6 = 5759601742680068596924800 := by decide +kernel
theorem valueTagged170_13 : bTagged13 host170 tags170_4 tags170_5 tags170_6 = 9207123890774055668006400 := by decide +kernel
theorem valueTagged170_14 : bTagged14 host170 tags170_4 tags170_5 tags170_6 = 0 := by decide +kernel
theorem valueTagged170_15 : bTagged15 host170 tags170_4 tags170_5 tags170_6 = 4952756727025076893017600 := by decide +kernel
theorem valueTagged170_16 : bTagged16 host170 tags170_4 tags170_5 tags170_6 = -1257390184126304681337600 := by decide +kernel
theorem valueTagged170_17 : bTagged17 host170 tags170_4 tags170_5 tags170_6 = 1411656099087592282862400 := by decide +kernel
theorem valueTagged170_18 : bTagged18 host170 tags170_4 tags170_5 tags170_6 = -406479905918531672714400 := by decide +kernel
theorem valueTagged170_19 : bTagged19 host170 tags170_4 tags170_5 tags170_6 = -450013997857003855525440 := by decide +kernel
end Erdos23Certificate103R1H8Core
