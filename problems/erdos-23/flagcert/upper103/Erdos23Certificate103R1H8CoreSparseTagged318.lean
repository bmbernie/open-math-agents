import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags318_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (13, [0, 1, 5, 2]),
  (13, [0, 1, 6, 2]),
  (13, [0, 2, 7, 1]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (11, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (11, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [1, 0, 6, 7]),
  (11, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (11, [2, 0, 3, 7]),
  (3, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (11, [2, 0, 4, 7]),
  (1, [0, 2, 5, 6]),
  (3, [2, 0, 7, 5]),
  (3, [2, 0, 7, 6]),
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
  (30, [1, 2, 3, 4]),
  (13, [1, 3, 2, 5]),
  (13, [1, 3, 2, 6]),
  (13, [2, 3, 1, 7]),
  (13, [1, 4, 2, 5]),
  (13, [1, 4, 2, 6]),
  (13, [2, 4, 1, 7]),
  (3, [1, 5, 6, 2]),
  (12, [1, 2, 7, 5]),
  (12, [1, 2, 7, 6]),
  (11, [1, 3, 4, 5]),
  (11, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (11, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (11, [1, 4, 5, 6]),
  (3, [1, 4, 5, 7]),
  (3, [1, 4, 6, 7]),
  (3, [1, 5, 6, 7]),
  (3, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (11, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (3, [2, 3, 7, 5]),
  (3, [2, 3, 7, 6]),
  (1, [2, 4, 5, 6]),
  (3, [2, 4, 7, 5]),
  (3, [2, 4, 7, 6]),
  (1, [2, 7, 5, 6]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK318_4 : checkFootprintTags host318 4 tags318_4 = true := by decide +kernel
theorem tagLabelsOK318_4 : checkTagLabels models4 tags318_4 = true := by decide +kernel

def tags318_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [1, 2, 0, 3, 6]),
  (94, [2, 1, 0, 3, 7]),
  (94, [1, 2, 0, 4, 5]),
  (94, [1, 2, 0, 4, 6]),
  (94, [2, 1, 0, 4, 7]),
  (77, [1, 0, 2, 5, 6]),
  (86, [1, 2, 0, 7, 5]),
  (86, [1, 2, 0, 7, 6]),
  (75, [1, 0, 3, 4, 5]),
  (75, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (75, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (11, [1, 0, 3, 6, 7]),
  (75, [1, 0, 4, 5, 6]),
  (11, [1, 0, 4, 5, 7]),
  (11, [1, 0, 4, 6, 7]),
  (11, [1, 0, 5, 6, 7]),
  (11, [2, 0, 3, 4, 5]),
  (11, [2, 0, 3, 4, 6]),
  (75, [2, 0, 3, 4, 7]),
  (3, [2, 0, 3, 5, 6]),
  (11, [2, 0, 3, 7, 5]),
  (11, [2, 0, 3, 7, 6]),
  (3, [2, 0, 4, 5, 6]),
  (11, [2, 0, 4, 7, 5]),
  (11, [2, 0, 4, 7, 6]),
  (3, [2, 0, 7, 5, 6]),
  (0, [0, 3, 4, 5, 6]),
  (0, [0, 3, 4, 5, 7]),
  (0, [0, 3, 4, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
  (94, [1, 2, 3, 4, 5]),
  (94, [1, 2, 3, 4, 6]),
  (94, [2, 1, 3, 4, 7]),
  (77, [1, 3, 2, 5, 6]),
  (86, [1, 2, 3, 7, 5]),
  (86, [1, 2, 3, 7, 6]),
  (77, [1, 4, 2, 5, 6]),
  (86, [1, 2, 4, 7, 5]),
  (86, [1, 2, 4, 7, 6]),
  (76, [1, 2, 7, 5, 6]),
  (75, [1, 3, 4, 5, 6]),
  (11, [1, 3, 4, 5, 7]),
  (11, [1, 3, 4, 6, 7]),
  (11, [1, 3, 5, 6, 7]),
  (11, [1, 4, 5, 6, 7]),
  (3, [2, 3, 4, 5, 6]),
  (11, [2, 3, 4, 7, 5]),
  (11, [2, 3, 4, 7, 6]),
  (3, [2, 3, 7, 5, 6]),
  (3, [2, 4, 7, 5, 6]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK318_5 : checkFootprintTags host318 5 tags318_5 = true := by decide +kernel
theorem tagLabelsOK318_5 : checkTagLabels models5 tags318_5 = true := by decide +kernel

def tags318_6 : List (RootTag 8) := [
  (1246, [1, 2, 0, 3, 4, 5]),
  (1246, [1, 2, 0, 3, 4, 6]),
  (1246, [2, 1, 0, 3, 4, 7]),
  (1118, [1, 2, 0, 3, 5, 6]),
  (1182, [1, 2, 0, 3, 7, 5]),
  (1182, [1, 2, 0, 3, 7, 6]),
  (1118, [1, 2, 0, 4, 5, 6]),
  (1182, [1, 2, 0, 4, 7, 5]),
  (1182, [1, 2, 0, 4, 7, 6]),
  (1110, [1, 2, 0, 7, 5, 6]),
  (1099, [1, 0, 3, 4, 5, 6]),
  (75, [1, 0, 3, 4, 5, 7]),
  (75, [1, 0, 3, 4, 6, 7]),
  (75, [1, 0, 3, 5, 6, 7]),
  (75, [1, 0, 4, 5, 6, 7]),
  (11, [2, 0, 3, 4, 5, 6]),
  (75, [2, 0, 3, 4, 7, 5]),
  (75, [2, 0, 3, 4, 7, 6]),
  (11, [2, 0, 3, 7, 5, 6]),
  (11, [2, 0, 4, 7, 5, 6]),
  (0, [0, 3, 4, 5, 6, 7]),
  (1118, [1, 2, 3, 4, 5, 6]),
  (1182, [1, 2, 3, 4, 7, 5]),
  (1182, [1, 2, 3, 4, 7, 6]),
  (1110, [1, 2, 3, 7, 5, 6]),
  (1110, [1, 2, 4, 7, 5, 6]),
  (75, [1, 3, 4, 5, 6, 7]),
  (11, [2, 3, 4, 7, 5, 6])
]
theorem tagsOK318_6 : checkFootprintTags host318 6 tags318_6 = true := by decide +kernel
theorem tagLabelsOK318_6 : checkTagLabels models6 tags318_6 = true := by decide +kernel

theorem valueTagged318_0 : bTagged0 host318 tags318_4 tags318_5 tags318_6 = 168074377689600000000000 := by decide +kernel
theorem valueTagged318_2 : bTagged2 host318 tags318_4 tags318_5 tags318_6 = -1245601723968000000000000 := by decide +kernel
theorem valueTagged318_3 : bTagged3 host318 tags318_4 tags318_5 tags318_6 = 1581312894193732767091200 := by decide +kernel
theorem valueTagged318_5 : bTagged5 host318 tags318_4 tags318_5 tags318_6 = -6782345522284342785148800 := by decide +kernel
theorem valueTagged318_6 : bTagged6 host318 tags318_4 tags318_5 tags318_6 = 0 := by decide +kernel
theorem valueTagged318_7 : bTagged7 host318 tags318_4 tags318_5 tags318_6 = 0 := by decide +kernel
theorem valueTagged318_8 : bTagged8 host318 tags318_4 tags318_5 tags318_6 = 1589199193846106043955200 := by decide +kernel
theorem valueTagged318_9 : bTagged9 host318 tags318_4 tags318_5 tags318_6 = 654028812174167513222400 := by decide +kernel
theorem valueTagged318_10 : bTagged10 host318 tags318_4 tags318_5 tags318_6 = 3814173582912000000000000 := by decide +kernel
theorem valueTagged318_11 : bTagged11 host318 tags318_4 tags318_5 tags318_6 = 0 := by decide +kernel
theorem valueTagged318_12 : bTagged12 host318 tags318_4 tags318_5 tags318_6 = 0 := by decide +kernel
theorem valueTagged318_13 : bTagged13 host318 tags318_4 tags318_5 tags318_6 = 0 := by decide +kernel
theorem valueTagged318_14 : bTagged14 host318 tags318_4 tags318_5 tags318_6 = 0 := by decide +kernel
theorem valueTagged318_15 : bTagged15 host318 tags318_4 tags318_5 tags318_6 = 0 := by decide +kernel
theorem valueTagged318_16 : bTagged16 host318 tags318_4 tags318_5 tags318_6 = 5002437109366039056537600 := by decide +kernel
theorem valueTagged318_17 : bTagged17 host318 tags318_4 tags318_5 tags318_6 = 256106922554819538020160 := by decide +kernel
theorem valueTagged318_18 : bTagged18 host318 tags318_4 tags318_5 tags318_6 = -889351822400678073656640 := by decide +kernel
theorem valueTagged318_19 : bTagged19 host318 tags318_4 tags318_5 tags318_6 = -1110942463810584681564480 := by decide +kernel
end Erdos23Certificate103R1H8Core
