import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags34_4 : List (RootTag 8) := [
  (11, [0, 1, 2, 3]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [0, 1, 3, 4]),
  (11, [0, 1, 3, 5]),
  (11, [0, 1, 3, 6]),
  (3, [0, 1, 3, 7]),
  (11, [0, 1, 4, 5]),
  (11, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (11, [0, 1, 5, 6]),
  (3, [0, 1, 5, 7]),
  (3, [0, 1, 6, 7]),
  (11, [0, 2, 3, 4]),
  (11, [0, 2, 3, 5]),
  (11, [0, 2, 3, 6]),
  (3, [0, 2, 3, 7]),
  (11, [0, 2, 4, 5]),
  (11, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (11, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (3, [0, 2, 6, 7]),
  (11, [0, 3, 4, 5]),
  (11, [0, 3, 4, 6]),
  (3, [0, 3, 4, 7]),
  (11, [0, 3, 5, 6]),
  (3, [0, 3, 5, 7]),
  (3, [0, 3, 6, 7]),
  (11, [0, 4, 5, 6]),
  (3, [0, 4, 5, 7]),
  (3, [0, 4, 6, 7]),
  (3, [0, 5, 6, 7]),
  (0, [1, 2, 3, 4]),
  (0, [1, 2, 3, 5]),
  (0, [1, 2, 3, 6]),
  (0, [1, 2, 3, 7]),
  (0, [1, 2, 4, 5]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (0, [1, 3, 4, 5]),
  (0, [1, 3, 4, 6]),
  (0, [1, 3, 4, 7]),
  (0, [1, 3, 5, 6]),
  (0, [1, 3, 5, 7]),
  (0, [1, 3, 6, 7]),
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
theorem tagsOK34_4 : checkFootprintTags host34 4 tags34_4 = true := by decide +kernel
theorem tagLabelsOK34_4 : checkTagLabels models4 tags34_4 = true := by decide +kernel

def tags34_5 : List (RootTag 8) := [
  (75, [0, 1, 2, 3, 4]),
  (75, [0, 1, 2, 3, 5]),
  (75, [0, 1, 2, 3, 6]),
  (11, [0, 1, 2, 3, 7]),
  (75, [0, 1, 2, 4, 5]),
  (75, [0, 1, 2, 4, 6]),
  (11, [0, 1, 2, 4, 7]),
  (75, [0, 1, 2, 5, 6]),
  (11, [0, 1, 2, 5, 7]),
  (11, [0, 1, 2, 6, 7]),
  (75, [0, 1, 3, 4, 5]),
  (75, [0, 1, 3, 4, 6]),
  (11, [0, 1, 3, 4, 7]),
  (75, [0, 1, 3, 5, 6]),
  (11, [0, 1, 3, 5, 7]),
  (11, [0, 1, 3, 6, 7]),
  (75, [0, 1, 4, 5, 6]),
  (11, [0, 1, 4, 5, 7]),
  (11, [0, 1, 4, 6, 7]),
  (11, [0, 1, 5, 6, 7]),
  (75, [0, 2, 3, 4, 5]),
  (75, [0, 2, 3, 4, 6]),
  (11, [0, 2, 3, 4, 7]),
  (75, [0, 2, 3, 5, 6]),
  (11, [0, 2, 3, 5, 7]),
  (11, [0, 2, 3, 6, 7]),
  (75, [0, 2, 4, 5, 6]),
  (11, [0, 2, 4, 5, 7]),
  (11, [0, 2, 4, 6, 7]),
  (11, [0, 2, 5, 6, 7]),
  (75, [0, 3, 4, 5, 6]),
  (11, [0, 3, 4, 5, 7]),
  (11, [0, 3, 4, 6, 7]),
  (11, [0, 3, 5, 6, 7]),
  (11, [0, 4, 5, 6, 7]),
  (0, [1, 2, 3, 4, 5]),
  (0, [1, 2, 3, 4, 6]),
  (0, [1, 2, 3, 4, 7]),
  (0, [1, 2, 3, 5, 6]),
  (0, [1, 2, 3, 5, 7]),
  (0, [1, 2, 3, 6, 7]),
  (0, [1, 2, 4, 5, 6]),
  (0, [1, 2, 4, 5, 7]),
  (0, [1, 2, 4, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (0, [1, 3, 4, 5, 6]),
  (0, [1, 3, 4, 5, 7]),
  (0, [1, 3, 4, 6, 7]),
  (0, [1, 3, 5, 6, 7]),
  (0, [1, 4, 5, 6, 7]),
  (0, [2, 3, 4, 5, 6]),
  (0, [2, 3, 4, 5, 7]),
  (0, [2, 3, 4, 6, 7]),
  (0, [2, 3, 5, 6, 7]),
  (0, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK34_5 : checkFootprintTags host34 5 tags34_5 = true := by decide +kernel
theorem tagLabelsOK34_5 : checkTagLabels models5 tags34_5 = true := by decide +kernel

def tags34_6 : List (RootTag 8) := [
  (1099, [0, 1, 2, 3, 4, 5]),
  (1099, [0, 1, 2, 3, 4, 6]),
  (75, [0, 1, 2, 3, 4, 7]),
  (1099, [0, 1, 2, 3, 5, 6]),
  (75, [0, 1, 2, 3, 5, 7]),
  (75, [0, 1, 2, 3, 6, 7]),
  (1099, [0, 1, 2, 4, 5, 6]),
  (75, [0, 1, 2, 4, 5, 7]),
  (75, [0, 1, 2, 4, 6, 7]),
  (75, [0, 1, 2, 5, 6, 7]),
  (1099, [0, 1, 3, 4, 5, 6]),
  (75, [0, 1, 3, 4, 5, 7]),
  (75, [0, 1, 3, 4, 6, 7]),
  (75, [0, 1, 3, 5, 6, 7]),
  (75, [0, 1, 4, 5, 6, 7]),
  (1099, [0, 2, 3, 4, 5, 6]),
  (75, [0, 2, 3, 4, 5, 7]),
  (75, [0, 2, 3, 4, 6, 7]),
  (75, [0, 2, 3, 5, 6, 7]),
  (75, [0, 2, 4, 5, 6, 7]),
  (75, [0, 3, 4, 5, 6, 7]),
  (0, [1, 2, 3, 4, 5, 6]),
  (0, [1, 2, 3, 4, 5, 7]),
  (0, [1, 2, 3, 4, 6, 7]),
  (0, [1, 2, 3, 5, 6, 7]),
  (0, [1, 2, 4, 5, 6, 7]),
  (0, [1, 3, 4, 5, 6, 7]),
  (0, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK34_6 : checkFootprintTags host34 6 tags34_6 = true := by decide +kernel
theorem tagLabelsOK34_6 : checkTagLabels models6 tags34_6 = true := by decide +kernel

theorem valueTagged34_0 : bTagged0 host34 tags34_4 tags34_5 tags34_6 = 6140563006464000000000000 := by decide +kernel
theorem valueTagged34_2 : bTagged2 host34 tags34_4 tags34_5 tags34_6 = 11445549648480000000000000 := by decide +kernel
theorem valueTagged34_3 : bTagged3 host34 tags34_4 tags34_5 tags34_6 = 0 := by decide +kernel
theorem valueTagged34_5 : bTagged5 host34 tags34_4 tags34_5 tags34_6 = 3935113842439028216448000 := by decide +kernel
theorem valueTagged34_6 : bTagged6 host34 tags34_4 tags34_5 tags34_6 = 0 := by decide +kernel
theorem valueTagged34_7 : bTagged7 host34 tags34_4 tags34_5 tags34_6 = 0 := by decide +kernel
theorem valueTagged34_8 : bTagged8 host34 tags34_4 tags34_5 tags34_6 = 0 := by decide +kernel
theorem valueTagged34_9 : bTagged9 host34 tags34_4 tags34_5 tags34_6 = 0 := by decide +kernel
theorem valueTagged34_10 : bTagged10 host34 tags34_4 tags34_5 tags34_6 = 0 := by decide +kernel
theorem valueTagged34_11 : bTagged11 host34 tags34_4 tags34_5 tags34_6 = 0 := by decide +kernel
theorem valueTagged34_12 : bTagged12 host34 tags34_4 tags34_5 tags34_6 = 0 := by decide +kernel
theorem valueTagged34_13 : bTagged13 host34 tags34_4 tags34_5 tags34_6 = 0 := by decide +kernel
theorem valueTagged34_14 : bTagged14 host34 tags34_4 tags34_5 tags34_6 = 0 := by decide +kernel
theorem valueTagged34_15 : bTagged15 host34 tags34_4 tags34_5 tags34_6 = 0 := by decide +kernel
theorem valueTagged34_16 : bTagged16 host34 tags34_4 tags34_5 tags34_6 = -6437797121664000000000000 := by decide +kernel
theorem valueTagged34_17 : bTagged17 host34 tags34_4 tags34_5 tags34_6 = 0 := by decide +kernel
theorem valueTagged34_18 : bTagged18 host34 tags34_4 tags34_5 tags34_6 = 0 := by decide +kernel
theorem valueTagged34_19 : bTagged19 host34 tags34_4 tags34_5 tags34_6 = 246472986145281638400000 := by decide +kernel
end Erdos23Certificate103R1H8Core
