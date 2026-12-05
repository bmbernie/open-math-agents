import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags232_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (11, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (3, [1, 0, 3, 6]),
  (13, [0, 1, 3, 7]),
  (11, [0, 1, 4, 5]),
  (13, [0, 4, 6, 1]),
  (11, [0, 1, 4, 7]),
  (13, [0, 5, 6, 1]),
  (11, [0, 1, 5, 7]),
  (3, [0, 1, 7, 6]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (13, [0, 2, 3, 7]),
  (11, [0, 2, 4, 5]),
  (13, [0, 4, 6, 2]),
  (11, [0, 2, 4, 7]),
  (13, [0, 5, 6, 2]),
  (11, [0, 2, 5, 7]),
  (3, [0, 2, 7, 6]),
  (3, [0, 4, 5, 3]),
  (3, [4, 0, 6, 3]),
  (3, [0, 4, 7, 3]),
  (3, [5, 0, 6, 3]),
  (3, [0, 5, 7, 3]),
  (1, [0, 7, 3, 6]),
  (30, [0, 6, 4, 5]),
  (11, [0, 4, 5, 7]),
  (13, [0, 4, 6, 7]),
  (13, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (1, [4, 6, 1, 2]),
  (0, [1, 2, 4, 7]),
  (1, [5, 6, 1, 2]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (1, [1, 3, 4, 5]),
  (12, [1, 4, 6, 3]),
  (1, [1, 3, 4, 7]),
  (12, [1, 5, 6, 3]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (3, [6, 4, 5, 1]),
  (0, [1, 4, 5, 7]),
  (1, [4, 6, 1, 7]),
  (1, [5, 6, 1, 7]),
  (1, [2, 3, 4, 5]),
  (12, [2, 4, 6, 3]),
  (1, [2, 3, 4, 7]),
  (12, [2, 5, 6, 3]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (3, [6, 4, 5, 2]),
  (0, [2, 4, 5, 7]),
  (1, [4, 6, 2, 7]),
  (1, [5, 6, 2, 7]),
  (3, [6, 4, 5, 3]),
  (0, [3, 4, 5, 7]),
  (1, [4, 6, 3, 7]),
  (1, [5, 6, 3, 7]),
  (3, [6, 4, 5, 7])
]
theorem tagsOK232_4 : checkFootprintTags host232 4 tags232_4 = true := by decide +kernel
theorem tagLabelsOK232_4 : checkTagLabels models4 tags232_4 = true := by decide +kernel

def tags232_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (94, [0, 3, 1, 2, 7]),
  (75, [0, 1, 2, 4, 5]),
  (77, [0, 4, 6, 1, 2]),
  (75, [0, 1, 2, 4, 7]),
  (77, [0, 5, 6, 1, 2]),
  (75, [0, 1, 2, 5, 7]),
  (11, [0, 1, 2, 7, 6]),
  (77, [0, 1, 3, 4, 5]),
  (86, [1, 4, 0, 6, 3]),
  (77, [0, 1, 3, 4, 7]),
  (86, [1, 5, 0, 6, 3]),
  (77, [0, 1, 3, 5, 7]),
  (13, [0, 1, 3, 7, 6]),
  (94, [0, 6, 4, 5, 1]),
  (75, [0, 1, 4, 5, 7]),
  (77, [0, 4, 6, 1, 7]),
  (77, [0, 5, 6, 1, 7]),
  (77, [0, 2, 3, 4, 5]),
  (86, [2, 4, 0, 6, 3]),
  (77, [0, 2, 3, 4, 7]),
  (86, [2, 5, 0, 6, 3]),
  (77, [0, 2, 3, 5, 7]),
  (13, [0, 2, 3, 7, 6]),
  (94, [0, 6, 4, 5, 2]),
  (75, [0, 2, 4, 5, 7]),
  (77, [0, 4, 6, 2, 7]),
  (77, [0, 5, 6, 2, 7]),
  (30, [0, 6, 4, 5, 3]),
  (11, [0, 4, 5, 7, 3]),
  (13, [0, 4, 6, 7, 3]),
  (13, [0, 5, 6, 7, 3]),
  (94, [0, 6, 4, 5, 7]),
  (3, [3, 1, 2, 4, 5]),
  (76, [3, 4, 6, 1, 2]),
  (3, [3, 1, 2, 4, 7]),
  (76, [3, 5, 6, 1, 2]),
  (3, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (3, [6, 4, 5, 1, 2]),
  (0, [1, 2, 4, 5, 7]),
  (1, [4, 6, 1, 2, 7]),
  (1, [5, 6, 1, 2, 7]),
  (76, [6, 1, 3, 4, 5]),
  (1, [1, 3, 4, 5, 7]),
  (12, [1, 4, 6, 3, 7]),
  (12, [1, 5, 6, 3, 7]),
  (3, [6, 4, 5, 1, 7]),
  (76, [6, 2, 3, 4, 5]),
  (1, [2, 3, 4, 5, 7]),
  (12, [2, 4, 6, 3, 7]),
  (12, [2, 5, 6, 3, 7]),
  (3, [6, 4, 5, 2, 7]),
  (3, [6, 4, 5, 3, 7])
]
theorem tagsOK232_5 : checkFootprintTags host232 5 tags232_5 = true := by decide +kernel
theorem tagLabelsOK232_5 : checkTagLabels models5 tags232_5 = true := by decide +kernel

def tags232_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (3298, [0, 3, 4, 6, 1, 2]),
  (1118, [0, 3, 1, 2, 4, 7]),
  (3298, [0, 3, 5, 6, 1, 2]),
  (1118, [0, 3, 1, 2, 5, 7]),
  (94, [0, 3, 1, 2, 7, 6]),
  (1118, [0, 6, 4, 5, 1, 2]),
  (1099, [0, 1, 2, 4, 5, 7]),
  (1101, [0, 4, 6, 1, 2, 7]),
  (1101, [0, 5, 6, 1, 2, 7]),
  (3298, [0, 6, 1, 3, 4, 5]),
  (1101, [0, 1, 3, 4, 5, 7]),
  (1187, [0, 1, 4, 6, 3, 7]),
  (1187, [0, 1, 5, 6, 3, 7]),
  (1118, [0, 6, 4, 5, 1, 7]),
  (3298, [0, 6, 2, 3, 4, 5]),
  (1101, [0, 2, 3, 4, 5, 7]),
  (1187, [0, 2, 4, 6, 3, 7]),
  (1187, [0, 2, 5, 6, 3, 7]),
  (1118, [0, 6, 4, 5, 2, 7]),
  (94, [0, 6, 4, 5, 7, 3]),
  (1108, [3, 6, 4, 5, 1, 2]),
  (3, [3, 1, 2, 4, 5, 7]),
  (76, [3, 4, 6, 1, 2, 7]),
  (76, [3, 5, 6, 1, 2, 7]),
  (3, [6, 4, 5, 1, 2, 7]),
  (76, [6, 1, 3, 4, 5, 7]),
  (76, [6, 2, 3, 4, 5, 7])
]
theorem tagsOK232_6 : checkFootprintTags host232 6 tags232_6 = true := by decide +kernel
theorem tagLabelsOK232_6 : checkTagLabels models6 tags232_6 = true := by decide +kernel

theorem valueTagged232_0 : bTagged0 host232 tags232_4 tags232_5 tags232_6 = 5266443146803200000000000 := by decide +kernel
theorem valueTagged232_1 : bTagged1 host232 tags232_4 tags232_5 tags232_6 = 283830976512000000000000 := by decide +kernel
theorem valueTagged232_2 : bTagged2 host232 tags232_4 tags232_5 tags232_6 = 397476976416000000000000 := by decide +kernel
theorem valueTagged232_3 : bTagged3 host232 tags232_4 tags232_5 tags232_6 = 0 := by decide +kernel
theorem valueTagged232_4 : bTagged4 host232 tags232_4 tags232_5 tags232_6 = 0 := by decide +kernel
theorem valueTagged232_5 : bTagged5 host232 tags232_4 tags232_5 tags232_6 = -6498448185380162278867200 := by decide +kernel
theorem valueTagged232_6 : bTagged6 host232 tags232_4 tags232_5 tags232_6 = -3663600118118325743385600 := by decide +kernel
theorem valueTagged232_7 : bTagged7 host232 tags232_4 tags232_5 tags232_6 = -2686555734320449659110400 := by decide +kernel
theorem valueTagged232_8 : bTagged8 host232 tags232_4 tags232_5 tags232_6 = -10906691848877708470886400 := by decide +kernel
theorem valueTagged232_9 : bTagged9 host232 tags232_4 tags232_5 tags232_6 = 21086527123710773989171200 := by decide +kernel
theorem valueTagged232_10 : bTagged10 host232 tags232_4 tags232_5 tags232_6 = 0 := by decide +kernel
theorem valueTagged232_11 : bTagged11 host232 tags232_4 tags232_5 tags232_6 = 0 := by decide +kernel
theorem valueTagged232_12 : bTagged12 host232 tags232_4 tags232_5 tags232_6 = -1395831652691035321958400 := by decide +kernel
theorem valueTagged232_13 : bTagged13 host232 tags232_4 tags232_5 tags232_6 = 0 := by decide +kernel
theorem valueTagged232_14 : bTagged14 host232 tags232_4 tags232_5 tags232_6 = 0 := by decide +kernel
theorem valueTagged232_15 : bTagged15 host232 tags232_4 tags232_5 tags232_6 = 0 := by decide +kernel
theorem valueTagged232_16 : bTagged16 host232 tags232_4 tags232_5 tags232_6 = -939987538444800000000000 := by decide +kernel
theorem valueTagged232_17 : bTagged17 host232 tags232_4 tags232_5 tags232_6 = -390296518969272298126080 := by decide +kernel
theorem valueTagged232_18 : bTagged18 host232 tags232_4 tags232_5 tags232_6 = -1511403305016859863701760 := by decide +kernel
theorem valueTagged232_19 : bTagged19 host232 tags232_4 tags232_5 tags232_6 = 900268964300136722275200 := by decide +kernel
end Erdos23Certificate103R1H8Core
