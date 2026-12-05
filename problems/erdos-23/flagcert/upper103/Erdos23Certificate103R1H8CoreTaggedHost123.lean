import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags123_4 : List (RootTag 8) := [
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
  (13, [0, 1, 6, 5]),
  (3, [0, 1, 5, 7]),
  (3, [1, 0, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (1, [0, 2, 3, 6]),
  (3, [2, 0, 7, 3]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (11, [2, 0, 4, 7]),
  (3, [0, 2, 5, 6]),
  (13, [0, 2, 7, 5]),
  (3, [2, 0, 7, 6]),
  (12, [0, 3, 4, 5]),
  (1, [3, 4, 0, 6]),
  (1, [3, 4, 0, 7]),
  (1, [0, 5, 3, 6]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (1, [0, 5, 4, 6]),
  (1, [0, 5, 4, 7]),
  (0, [0, 4, 6, 7]),
  (1, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (3, [1, 3, 6, 2]),
  (12, [1, 2, 7, 3]),
  (1, [2, 4, 1, 5]),
  (12, [1, 2, 4, 6]),
  (3, [2, 4, 7, 1]),
  (1, [1, 6, 2, 5]),
  (1, [2, 7, 1, 5]),
  (12, [1, 2, 7, 6]),
  (3, [3, 1, 4, 5]),
  (13, [1, 3, 4, 6]),
  (3, [3, 1, 4, 7]),
  (3, [1, 3, 6, 5]),
  (1, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (1, [1, 6, 4, 5]),
  (0, [1, 4, 5, 7]),
  (1, [1, 6, 4, 7]),
  (1, [1, 6, 5, 7]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (13, [2, 4, 3, 7]),
  (0, [2, 3, 5, 6]),
  (1, [2, 7, 3, 5]),
  (1, [2, 7, 3, 6]),
  (1, [2, 4, 5, 6]),
  (3, [2, 4, 7, 5]),
  (3, [2, 4, 7, 6]),
  (1, [2, 7, 5, 6]),
  (1, [3, 4, 5, 6]),
  (1, [3, 4, 5, 7]),
  (1, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK123_4 : checkFootprintTags host123 4 tags123_4 = true := by decide +kernel
theorem tagLabelsOK123_4 : checkTagLabels models4 tags123_4 = true := by decide +kernel

def tags123_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (77, [1, 0, 2, 3, 6]),
  (86, [1, 2, 0, 7, 3]),
  (77, [0, 2, 4, 1, 5]),
  (86, [1, 2, 0, 4, 6]),
  (77, [2, 0, 1, 4, 7]),
  (77, [0, 1, 6, 2, 5]),
  (77, [0, 2, 7, 1, 5]),
  (86, [1, 2, 0, 7, 6]),
  (86, [0, 3, 1, 4, 5]),
  (77, [1, 3, 4, 0, 6]),
  (13, [1, 3, 4, 0, 7]),
  (77, [1, 0, 5, 3, 6]),
  (13, [0, 1, 3, 5, 7]),
  (11, [1, 0, 3, 6, 7]),
  (13, [0, 1, 6, 5, 4]),
  (3, [0, 1, 5, 4, 7]),
  (3, [1, 0, 6, 4, 7]),
  (13, [0, 1, 6, 5, 7]),
  (86, [0, 4, 2, 3, 5]),
  (13, [2, 4, 3, 0, 6]),
  (77, [2, 4, 3, 0, 7]),
  (3, [0, 2, 5, 3, 6]),
  (13, [0, 2, 7, 5, 3]),
  (3, [2, 0, 7, 3, 6]),
  (13, [0, 2, 4, 5, 6]),
  (77, [2, 0, 5, 4, 7]),
  (11, [2, 0, 4, 7, 6]),
  (13, [0, 2, 7, 5, 6]),
  (12, [0, 3, 4, 5, 6]),
  (12, [0, 3, 4, 5, 7]),
  (1, [3, 4, 0, 6, 7]),
  (1, [0, 5, 3, 6, 7]),
  (1, [0, 5, 4, 6, 7]),
  (13, [3, 4, 2, 1, 5]),
  (86, [1, 4, 3, 2, 6]),
  (86, [2, 3, 4, 1, 7]),
  (3, [1, 3, 6, 2, 5]),
  (12, [1, 2, 7, 3, 5]),
  (76, [1, 2, 7, 3, 6]),
  (12, [1, 2, 4, 6, 5]),
  (3, [2, 4, 7, 1, 5]),
  (76, [2, 1, 6, 4, 7]),
  (12, [1, 2, 7, 6, 5]),
  (13, [1, 3, 4, 6, 5]),
  (3, [3, 1, 4, 5, 7]),
  (13, [1, 3, 4, 6, 7]),
  (3, [1, 3, 6, 5, 7]),
  (1, [1, 6, 4, 5, 7]),
  (3, [4, 2, 3, 5, 6]),
  (13, [2, 4, 3, 7, 5]),
  (13, [2, 4, 3, 7, 6]),
  (1, [2, 7, 3, 5, 6]),
  (3, [2, 4, 7, 5, 6]),
  (1, [3, 4, 5, 6, 7])
]
theorem tagsOK123_5 : checkFootprintTags host123 5 tags123_5 = true := by decide +kernel
theorem tagLabelsOK123_5 : checkTagLabels models5 tags123_5 = true := by decide +kernel

def tags123_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (1260, [1, 2, 4, 3, 0, 6]),
  (1260, [2, 1, 3, 4, 0, 7]),
  (1109, [0, 1, 3, 6, 2, 5]),
  (1187, [0, 1, 2, 7, 3, 5]),
  (1110, [1, 2, 0, 7, 3, 6]),
  (1187, [0, 1, 2, 4, 6, 5]),
  (1109, [0, 2, 4, 7, 1, 5]),
  (1110, [2, 1, 0, 6, 4, 7]),
  (1187, [0, 1, 2, 7, 6, 5]),
  (1187, [1, 0, 3, 4, 5, 6]),
  (86, [0, 3, 1, 4, 5, 7]),
  (77, [1, 3, 4, 0, 6, 7]),
  (77, [1, 0, 5, 3, 6, 7]),
  (13, [0, 1, 6, 5, 4, 7]),
  (86, [0, 4, 2, 3, 5, 6]),
  (1187, [2, 0, 4, 3, 5, 7]),
  (77, [2, 4, 3, 0, 7, 6]),
  (13, [0, 2, 7, 5, 3, 6]),
  (77, [2, 0, 5, 4, 7, 6]),
  (12, [0, 3, 4, 5, 6, 7]),
  (86, [1, 4, 3, 2, 6, 5]),
  (86, [2, 3, 4, 1, 7, 5]),
  (1196, [1, 2, 4, 3, 7, 6]),
  (76, [1, 2, 7, 3, 6, 5]),
  (76, [2, 1, 6, 4, 7, 5]),
  (13, [1, 3, 4, 6, 5, 7]),
  (13, [2, 4, 3, 7, 5, 6])
]
theorem tagsOK123_6 : checkFootprintTags host123 6 tags123_6 = true := by decide +kernel
theorem tagLabelsOK123_6 : checkTagLabels models6 tags123_6 = true := by decide +kernel

theorem valueTagged123_0 : bTagged0 host123 tags123_4 tags123_5 tags123_6 = -5970759391411200000000000 := by decide +kernel
theorem valueTagged123_1 : bTagged1 host123 tags123_4 tags123_5 tags123_6 = 0 := by decide +kernel
theorem valueTagged123_2 : bTagged2 host123 tags123_4 tags123_5 tags123_6 = -206521515360000000000000 := by decide +kernel
theorem valueTagged123_3 : bTagged3 host123 tags123_4 tags123_5 tags123_6 = 0 := by decide +kernel
theorem valueTagged123_4 : bTagged4 host123 tags123_4 tags123_5 tags123_6 = 0 := by decide +kernel
theorem valueTagged123_5 : bTagged5 host123 tags123_4 tags123_5 tags123_6 = 0 := by decide +kernel
theorem valueTagged123_6 : bTagged6 host123 tags123_4 tags123_5 tags123_6 = 1558028825643307693305600 := by decide +kernel
theorem valueTagged123_7 : bTagged7 host123 tags123_4 tags123_5 tags123_6 = -909887795246215103961600 := by decide +kernel
theorem valueTagged123_8 : bTagged8 host123 tags123_4 tags123_5 tags123_6 = 1244161676379105708336000 := by decide +kernel
theorem valueTagged123_9 : bTagged9 host123 tags123_4 tags123_5 tags123_6 = 1668045708921842753472000 := by decide +kernel
theorem valueTagged123_10 : bTagged10 host123 tags123_4 tags123_5 tags123_6 = 11366294705496043541740800 := by decide +kernel
theorem valueTagged123_11 : bTagged11 host123 tags123_4 tags123_5 tags123_6 = 66932103603554066073600 := by decide +kernel
theorem valueTagged123_12 : bTagged12 host123 tags123_4 tags123_5 tags123_6 = 0 := by decide +kernel
theorem valueTagged123_13 : bTagged13 host123 tags123_4 tags123_5 tags123_6 = 0 := by decide +kernel
theorem valueTagged123_14 : bTagged14 host123 tags123_4 tags123_5 tags123_6 = 0 := by decide +kernel
theorem valueTagged123_15 : bTagged15 host123 tags123_4 tags123_5 tags123_6 = -9842809605407792935776000 := by decide +kernel
theorem valueTagged123_16 : bTagged16 host123 tags123_4 tags123_5 tags123_6 = -930098668094220022732800 := by decide +kernel
theorem valueTagged123_17 : bTagged17 host123 tags123_4 tags123_5 tags123_6 = 2961228477138049465957440 := by decide +kernel
theorem valueTagged123_18 : bTagged18 host123 tags123_4 tags123_5 tags123_6 = -509925340226100512651040 := by decide +kernel
theorem valueTagged123_19 : bTagged19 host123 tags123_4 tags123_5 tags123_6 = -553007492319350081019840 := by decide +kernel
end Erdos23Certificate103R1H8Core
