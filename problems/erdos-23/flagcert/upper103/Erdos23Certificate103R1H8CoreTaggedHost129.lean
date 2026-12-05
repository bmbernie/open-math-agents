import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags129_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (13, [0, 1, 3, 5]),
  (13, [1, 3, 6, 0]),
  (3, [1, 0, 3, 7]),
  (3, [0, 1, 5, 4]),
  (1, [0, 1, 4, 6]),
  (1, [0, 1, 4, 7]),
  (3, [0, 1, 5, 6]),
  (13, [0, 5, 7, 1]),
  (1, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (12, [0, 3, 6, 2]),
  (1, [0, 2, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [0, 2, 5, 6]),
  (13, [0, 5, 7, 2]),
  (1, [0, 2, 6, 7]),
  (12, [0, 3, 4, 5]),
  (3, [3, 4, 6, 0]),
  (1, [3, 4, 0, 7]),
  (12, [0, 3, 6, 5]),
  (3, [5, 0, 7, 3]),
  (1, [3, 6, 0, 7]),
  (1, [0, 5, 4, 6]),
  (3, [5, 0, 7, 4]),
  (0, [0, 4, 6, 7]),
  (3, [5, 0, 7, 6]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (3, [3, 1, 6, 2]),
  (1, [1, 3, 2, 7]),
  (1, [2, 4, 1, 5]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (0, [1, 2, 5, 6]),
  (1, [5, 7, 1, 2]),
  (0, [1, 2, 6, 7]),
  (3, [3, 1, 4, 5]),
  (11, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (3, [3, 1, 6, 5]),
  (12, [1, 5, 7, 3]),
  (3, [3, 1, 6, 7]),
  (0, [1, 4, 5, 6]),
  (1, [5, 7, 1, 4]),
  (0, [1, 4, 6, 7]),
  (1, [5, 7, 1, 6]),
  (3, [4, 2, 3, 5]),
  (13, [3, 4, 2, 6]),
  (3, [4, 2, 3, 7]),
  (1, [3, 6, 2, 5]),
  (1, [5, 7, 2, 3]),
  (1, [3, 6, 2, 7]),
  (1, [2, 4, 5, 6]),
  (12, [2, 5, 7, 4]),
  (1, [2, 4, 6, 7]),
  (1, [5, 7, 2, 6]),
  (3, [3, 4, 6, 5]),
  (12, [3, 5, 7, 4]),
  (3, [3, 4, 6, 7]),
  (12, [3, 5, 7, 6]),
  (1, [5, 7, 4, 6])
]
theorem tagsOK129_4 : checkFootprintTags host129 4 tags129_4 = true := by decide +kernel
theorem tagLabelsOK129_4 : checkTagLabels models4 tags129_4 = true := by decide +kernel

def tags129_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (86, [0, 3, 1, 6, 2]),
  (13, [0, 1, 3, 2, 7]),
  (77, [0, 2, 4, 1, 5]),
  (13, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (11, [0, 1, 2, 5, 6]),
  (77, [0, 5, 7, 1, 2]),
  (3, [0, 1, 2, 6, 7]),
  (86, [0, 3, 1, 4, 5]),
  (77, [3, 1, 0, 4, 6]),
  (13, [1, 3, 4, 0, 7]),
  (86, [0, 3, 1, 6, 5]),
  (86, [1, 5, 0, 7, 3]),
  (13, [1, 3, 6, 0, 7]),
  (3, [0, 1, 5, 4, 6]),
  (13, [0, 5, 7, 1, 4]),
  (1, [0, 1, 4, 6, 7]),
  (13, [0, 5, 7, 1, 6]),
  (86, [0, 4, 2, 3, 5]),
  (86, [2, 3, 4, 6, 0]),
  (13, [2, 4, 3, 0, 7]),
  (76, [0, 3, 6, 2, 5]),
  (13, [0, 5, 7, 2, 3]),
  (12, [0, 3, 6, 2, 7]),
  (13, [0, 2, 4, 5, 6]),
  (86, [2, 5, 0, 7, 4]),
  (3, [2, 0, 4, 6, 7]),
  (13, [0, 5, 7, 2, 6]),
  (76, [3, 0, 5, 4, 6]),
  (76, [5, 3, 4, 0, 7]),
  (3, [3, 4, 6, 0, 7]),
  (76, [5, 3, 6, 0, 7]),
  (3, [5, 0, 7, 4, 6]),
  (13, [3, 4, 2, 1, 5]),
  (77, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (3, [3, 1, 6, 2, 5]),
  (12, [1, 5, 7, 3, 2]),
  (3, [3, 1, 6, 2, 7]),
  (1, [2, 4, 1, 5, 6]),
  (12, [2, 5, 7, 4, 1]),
  (1, [2, 4, 1, 6, 7]),
  (1, [5, 7, 1, 2, 6]),
  (11, [3, 1, 4, 6, 5]),
  (76, [3, 5, 7, 1, 4]),
  (11, [3, 1, 4, 6, 7]),
  (76, [3, 5, 7, 1, 6]),
  (1, [5, 7, 1, 4, 6]),
  (13, [3, 4, 2, 6, 5]),
  (76, [4, 5, 7, 2, 3]),
  (13, [3, 4, 2, 6, 7]),
  (12, [3, 5, 7, 6, 2]),
  (12, [2, 5, 7, 4, 6]),
  (76, [3, 5, 7, 4, 6])
]
theorem tagsOK129_5 : checkFootprintTags host129 5 tags129_5 = true := by decide +kernel
theorem tagLabelsOK129_5 : checkTagLabels models5 tags129_5 = true := by decide +kernel

def tags129_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (1260, [3, 0, 2, 4, 1, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (1110, [0, 3, 1, 6, 2, 5]),
  (1187, [0, 1, 5, 7, 3, 2]),
  (86, [0, 3, 1, 6, 2, 7]),
  (77, [0, 2, 4, 1, 5, 6]),
  (1187, [0, 2, 5, 7, 4, 1]),
  (13, [0, 2, 4, 1, 6, 7]),
  (77, [0, 5, 7, 1, 2, 6]),
  (1110, [3, 0, 1, 5, 4, 6]),
  (1196, [3, 5, 0, 1, 7, 4]),
  (77, [3, 1, 0, 4, 6, 7]),
  (1196, [3, 5, 0, 1, 7, 6]),
  (13, [0, 5, 7, 1, 4, 6]),
  (1196, [0, 3, 4, 2, 6, 5]),
  (1196, [4, 5, 0, 2, 7, 3]),
  (86, [2, 3, 4, 6, 0, 7]),
  (1185, [0, 5, 3, 6, 7, 2]),
  (86, [2, 5, 0, 7, 4, 6]),
  (1108, [3, 5, 0, 7, 4, 6]),
  (77, [3, 4, 2, 1, 6, 5]),
  (1185, [3, 4, 5, 7, 2, 1]),
  (77, [3, 4, 2, 1, 6, 7]),
  (76, [3, 5, 7, 1, 6, 2]),
  (12, [2, 5, 7, 4, 1, 6]),
  (1100, [3, 5, 7, 1, 4, 6]),
  (1185, [3, 4, 5, 7, 2, 6])
]
theorem tagsOK129_6 : checkFootprintTags host129 6 tags129_6 = true := by decide +kernel
theorem tagLabelsOK129_6 : checkTagLabels models6 tags129_6 = true := by decide +kernel

theorem valueTagged129_0 : bTagged0 host129 tags129_4 tags129_5 tags129_6 = -8492357967321600000000000 := by decide +kernel
theorem valueTagged129_1 : bTagged1 host129 tags129_4 tags129_5 tags129_6 = 0 := by decide +kernel
theorem valueTagged129_2 : bTagged2 host129 tags129_4 tags129_5 tags129_6 = 489524837280000000000000 := by decide +kernel
theorem valueTagged129_3 : bTagged3 host129 tags129_4 tags129_5 tags129_6 = 0 := by decide +kernel
theorem valueTagged129_4 : bTagged4 host129 tags129_4 tags129_5 tags129_6 = 0 := by decide +kernel
theorem valueTagged129_5 : bTagged5 host129 tags129_4 tags129_5 tags129_6 = 0 := by decide +kernel
theorem valueTagged129_6 : bTagged6 host129 tags129_4 tags129_5 tags129_6 = -9350155635553996512710400 := by decide +kernel
theorem valueTagged129_7 : bTagged7 host129 tags129_4 tags129_5 tags129_6 = -642634055052901363411200 := by decide +kernel
theorem valueTagged129_8 : bTagged8 host129 tags129_4 tags129_5 tags129_6 = 9113424724226829124310400 := by decide +kernel
theorem valueTagged129_9 : bTagged9 host129 tags129_4 tags129_5 tags129_6 = 1950110608338285328396800 := by decide +kernel
theorem valueTagged129_10 : bTagged10 host129 tags129_4 tags129_5 tags129_6 = 3793603250103955290432000 := by decide +kernel
theorem valueTagged129_11 : bTagged11 host129 tags129_4 tags129_5 tags129_6 = 611791608828724795964160 := by decide +kernel
theorem valueTagged129_12 : bTagged12 host129 tags129_4 tags129_5 tags129_6 = 0 := by decide +kernel
theorem valueTagged129_13 : bTagged13 host129 tags129_4 tags129_5 tags129_6 = 0 := by decide +kernel
theorem valueTagged129_14 : bTagged14 host129 tags129_4 tags129_5 tags129_6 = 0 := by decide +kernel
theorem valueTagged129_15 : bTagged15 host129 tags129_4 tags129_5 tags129_6 = 1325772564988993060118400 := by decide +kernel
theorem valueTagged129_16 : bTagged16 host129 tags129_4 tags129_5 tags129_6 = 1081078744793456427840000 := by decide +kernel
theorem valueTagged129_17 : bTagged17 host129 tags129_4 tags129_5 tags129_6 = 1178471508121161689497920 := by decide +kernel
theorem valueTagged129_18 : bTagged18 host129 tags129_4 tags129_5 tags129_6 = -199734819121122378413760 := by decide +kernel
theorem valueTagged129_19 : bTagged19 host129 tags129_4 tags129_5 tags129_6 = -917122305268866852221760 := by decide +kernel
end Erdos23Certificate103R1H8Core
