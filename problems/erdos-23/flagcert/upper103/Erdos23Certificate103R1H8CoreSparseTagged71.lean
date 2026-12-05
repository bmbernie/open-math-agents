import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags71_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (3, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (3, [1, 0, 3, 4]),
  (3, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (1, [0, 1, 4, 5]),
  (1, [0, 1, 4, 6]),
  (1, [0, 1, 4, 7]),
  (1, [0, 1, 5, 6]),
  (1, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (1, [0, 2, 3, 4]),
  (1, [0, 2, 3, 5]),
  (1, [0, 2, 3, 6]),
  (1, [0, 2, 3, 7]),
  (1, [0, 2, 4, 5]),
  (1, [0, 2, 4, 6]),
  (1, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (0, [0, 3, 4, 5]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (1, [1, 3, 2, 4]),
  (1, [1, 3, 2, 5]),
  (1, [1, 3, 2, 6]),
  (1, [1, 3, 2, 7]),
  (0, [1, 2, 4, 5]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (1, [1, 3, 4, 5]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (0, [1, 4, 5, 6]),
  (0, [1, 4, 5, 7]),
  (0, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (0, [2, 3, 4, 5]),
  (0, [2, 3, 4, 6]),
  (0, [2, 3, 4, 7]),
  (0, [2, 3, 5, 6]),
  (0, [2, 3, 5, 7]),
  (0, [2, 3, 6, 7]),
  (0, [2, 4, 5, 6]),
  (0, [2, 4, 5, 7]),
  (0, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK71_4 : checkFootprintTags host71 4 tags71_4 = true := by decide +kernel
theorem tagLabelsOK71_4 : checkTagLabels models4 tags71_4 = true := by decide +kernel

def tags71_5 : List (RootTag 8) := [
  (13, [0, 1, 3, 2, 4]),
  (13, [0, 1, 3, 2, 5]),
  (13, [0, 1, 3, 2, 6]),
  (13, [0, 1, 3, 2, 7]),
  (3, [0, 1, 2, 4, 5]),
  (3, [0, 1, 2, 4, 6]),
  (3, [0, 1, 2, 4, 7]),
  (3, [0, 1, 2, 5, 6]),
  (3, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (3, [1, 0, 3, 4, 5]),
  (3, [1, 0, 3, 4, 6]),
  (3, [1, 0, 3, 4, 7]),
  (3, [1, 0, 3, 5, 6]),
  (3, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (1, [0, 1, 4, 5, 6]),
  (1, [0, 1, 4, 5, 7]),
  (1, [0, 1, 4, 6, 7]),
  (1, [0, 1, 5, 6, 7]),
  (1, [0, 2, 3, 4, 5]),
  (1, [0, 2, 3, 4, 6]),
  (1, [0, 2, 3, 4, 7]),
  (1, [0, 2, 3, 5, 6]),
  (1, [0, 2, 3, 5, 7]),
  (1, [0, 2, 3, 6, 7]),
  (1, [0, 2, 4, 5, 6]),
  (1, [0, 2, 4, 5, 7]),
  (1, [0, 2, 4, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6]),
  (0, [0, 3, 4, 5, 7]),
  (0, [0, 3, 4, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
  (1, [1, 3, 2, 4, 5]),
  (1, [1, 3, 2, 4, 6]),
  (1, [1, 3, 2, 4, 7]),
  (1, [1, 3, 2, 5, 6]),
  (1, [1, 3, 2, 5, 7]),
  (1, [1, 3, 2, 6, 7]),
  (0, [1, 2, 4, 5, 6]),
  (0, [1, 2, 4, 5, 7]),
  (0, [1, 2, 4, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (1, [1, 3, 4, 5, 6]),
  (1, [1, 3, 4, 5, 7]),
  (1, [1, 3, 4, 6, 7]),
  (1, [1, 3, 5, 6, 7]),
  (0, [1, 4, 5, 6, 7]),
  (0, [2, 3, 4, 5, 6]),
  (0, [2, 3, 4, 5, 7]),
  (0, [2, 3, 4, 6, 7]),
  (0, [2, 3, 5, 6, 7]),
  (0, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK71_5 : checkFootprintTags host71 5 tags71_5 = true := by decide +kernel
theorem tagLabelsOK71_5 : checkTagLabels models5 tags71_5 = true := by decide +kernel

def tags71_6 : List (RootTag 8) := [
  (13, [0, 1, 3, 2, 4, 5]),
  (13, [0, 1, 3, 2, 4, 6]),
  (13, [0, 1, 3, 2, 4, 7]),
  (13, [0, 1, 3, 2, 5, 6]),
  (13, [0, 1, 3, 2, 5, 7]),
  (13, [0, 1, 3, 2, 6, 7]),
  (3, [0, 1, 2, 4, 5, 6]),
  (3, [0, 1, 2, 4, 5, 7]),
  (3, [0, 1, 2, 4, 6, 7]),
  (3, [0, 1, 2, 5, 6, 7]),
  (3, [1, 0, 3, 4, 5, 6]),
  (3, [1, 0, 3, 4, 5, 7]),
  (3, [1, 0, 3, 4, 6, 7]),
  (3, [1, 0, 3, 5, 6, 7]),
  (1, [0, 1, 4, 5, 6, 7]),
  (1, [0, 2, 3, 4, 5, 6]),
  (1, [0, 2, 3, 4, 5, 7]),
  (1, [0, 2, 3, 4, 6, 7]),
  (1, [0, 2, 3, 5, 6, 7]),
  (1, [0, 2, 4, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6, 7]),
  (1, [1, 3, 2, 4, 5, 6]),
  (1, [1, 3, 2, 4, 5, 7]),
  (1, [1, 3, 2, 4, 6, 7]),
  (1, [1, 3, 2, 5, 6, 7]),
  (0, [1, 2, 4, 5, 6, 7]),
  (1, [1, 3, 4, 5, 6, 7]),
  (0, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK71_6 : checkFootprintTags host71 6 tags71_6 = true := by decide +kernel
theorem tagLabelsOK71_6 : checkTagLabels models6 tags71_6 = true := by decide +kernel

theorem valueTagged71_0 : bTagged0 host71 tags71_4 tags71_5 tags71_6 = -36716663171174400000000000 := by decide +kernel
theorem valueTagged71_2 : bTagged2 host71 tags71_4 tags71_5 tags71_6 = 0 := by decide +kernel
theorem valueTagged71_3 : bTagged3 host71 tags71_4 tags71_5 tags71_6 = 0 := by decide +kernel
theorem valueTagged71_5 : bTagged5 host71 tags71_4 tags71_5 tags71_6 = -13494865438184348841753600 := by decide +kernel
theorem valueTagged71_6 : bTagged6 host71 tags71_4 tags71_5 tags71_6 = 26766520330054605533913600 := by decide +kernel
theorem valueTagged71_7 : bTagged7 host71 tags71_4 tags71_5 tags71_6 = 0 := by decide +kernel
theorem valueTagged71_8 : bTagged8 host71 tags71_4 tags71_5 tags71_6 = 0 := by decide +kernel
theorem valueTagged71_9 : bTagged9 host71 tags71_4 tags71_5 tags71_6 = 0 := by decide +kernel
theorem valueTagged71_10 : bTagged10 host71 tags71_4 tags71_5 tags71_6 = 0 := by decide +kernel
theorem valueTagged71_11 : bTagged11 host71 tags71_4 tags71_5 tags71_6 = 0 := by decide +kernel
theorem valueTagged71_12 : bTagged12 host71 tags71_4 tags71_5 tags71_6 = 0 := by decide +kernel
theorem valueTagged71_13 : bTagged13 host71 tags71_4 tags71_5 tags71_6 = 0 := by decide +kernel
theorem valueTagged71_14 : bTagged14 host71 tags71_4 tags71_5 tags71_6 = 4842485291879968780512000 := by decide +kernel
theorem valueTagged71_15 : bTagged15 host71 tags71_4 tags71_5 tags71_6 = 0 := by decide +kernel
theorem valueTagged71_16 : bTagged16 host71 tags71_4 tags71_5 tags71_6 = 0 := by decide +kernel
theorem valueTagged71_17 : bTagged17 host71 tags71_4 tags71_5 tags71_6 = -693633172974842724433920 := by decide +kernel
theorem valueTagged71_18 : bTagged18 host71 tags71_4 tags71_5 tags71_6 = 1189223640189783647827200 := by decide +kernel
theorem valueTagged71_19 : bTagged19 host71 tags71_4 tags71_5 tags71_6 = 4980488101030480125542400 := by decide +kernel
end Erdos23Certificate103R1H8Core
