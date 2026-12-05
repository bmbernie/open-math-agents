import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags173_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (13, [0, 2, 7, 1]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (30, [0, 3, 1, 6]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (1, [0, 1, 4, 7]),
  (13, [0, 1, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (13, [0, 6, 3, 2]),
  (3, [2, 0, 7, 3]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (11, [2, 0, 4, 7]),
  (13, [0, 2, 5, 6]),
  (11, [2, 0, 5, 7]),
  (13, [0, 2, 7, 6]),
  (1, [3, 4, 0, 5]),
  (13, [3, 6, 0, 4]),
  (1, [3, 4, 0, 7]),
  (3, [6, 0, 3, 5]),
  (0, [0, 3, 5, 7]),
  (3, [6, 0, 3, 7]),
  (1, [0, 6, 4, 5]),
  (0, [0, 4, 5, 7]),
  (1, [0, 6, 4, 7]),
  (1, [0, 6, 5, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (3, [3, 1, 6, 2]),
  (12, [1, 2, 7, 3]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (3, [2, 4, 7, 1]),
  (3, [5, 1, 2, 6]),
  (13, [2, 5, 1, 7]),
  (1, [2, 7, 1, 6]),
  (13, [1, 3, 4, 5]),
  (11, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (13, [1, 3, 6, 5]),
  (3, [1, 3, 5, 7]),
  (3, [3, 1, 6, 7]),
  (1, [1, 5, 4, 6]),
  (1, [1, 5, 4, 7]),
  (0, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (13, [3, 4, 2, 6]),
  (13, [2, 4, 3, 7]),
  (12, [2, 3, 6, 5]),
  (3, [2, 5, 7, 3]),
  (12, [2, 3, 6, 7]),
  (3, [2, 4, 5, 6]),
  (11, [2, 4, 5, 7]),
  (3, [2, 4, 7, 6]),
  (3, [2, 5, 7, 6]),
  (3, [3, 4, 6, 5]),
  (1, [3, 4, 5, 7]),
  (3, [3, 4, 6, 7]),
  (1, [3, 6, 5, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK173_4 : checkFootprintTags host173 4 tags173_4 = true := by decide +kernel
theorem tagLabelsOK173_4 : checkTagLabels models4 tags173_4 = true := by decide +kernel

def tags173_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (94, [0, 3, 1, 6, 2]),
  (86, [1, 2, 0, 7, 3]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (77, [2, 0, 1, 4, 7]),
  (94, [0, 5, 1, 2, 6]),
  (94, [2, 1, 0, 5, 7]),
  (77, [0, 2, 7, 1, 6]),
  (77, [1, 3, 4, 0, 5]),
  (94, [3, 0, 1, 6, 4]),
  (13, [1, 3, 4, 0, 7]),
  (94, [1, 6, 0, 3, 5]),
  (11, [1, 0, 3, 5, 7]),
  (30, [0, 3, 1, 6, 7]),
  (13, [0, 1, 5, 6, 4]),
  (3, [1, 0, 5, 4, 7]),
  (3, [0, 1, 6, 4, 7]),
  (13, [0, 1, 5, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (236, [0, 3, 4, 2, 6]),
  (77, [2, 4, 3, 0, 7]),
  (86, [2, 6, 0, 3, 5]),
  (11, [2, 0, 5, 7, 3]),
  (86, [2, 6, 0, 3, 7]),
  (77, [2, 0, 6, 4, 5]),
  (75, [2, 0, 4, 5, 7]),
  (77, [2, 0, 6, 4, 7]),
  (77, [2, 0, 6, 5, 7]),
  (13, [3, 6, 0, 4, 5]),
  (1, [3, 4, 0, 5, 7]),
  (13, [3, 6, 0, 4, 7]),
  (3, [6, 0, 3, 5, 7]),
  (1, [0, 6, 4, 5, 7]),
  (236, [1, 2, 4, 3, 5]),
  (77, [3, 4, 2, 1, 6]),
  (86, [2, 3, 4, 1, 7]),
  (86, [3, 5, 1, 2, 6]),
  (86, [1, 2, 5, 7, 3]),
  (76, [3, 2, 7, 1, 6]),
  (13, [2, 5, 1, 4, 6]),
  (77, [2, 5, 1, 4, 7]),
  (3, [2, 4, 7, 1, 6]),
  (13, [2, 5, 1, 7, 6]),
  (77, [3, 1, 5, 4, 6]),
  (13, [1, 3, 4, 5, 7]),
  (11, [3, 1, 4, 6, 7]),
  (13, [1, 3, 6, 5, 7]),
  (1, [1, 5, 4, 6, 7]),
  (86, [2, 3, 4, 6, 5]),
  (77, [2, 4, 3, 5, 7]),
  (86, [2, 3, 4, 6, 7]),
  (76, [2, 3, 6, 5, 7]),
  (11, [2, 4, 5, 7, 6]),
  (3, [3, 4, 6, 5, 7])
]
theorem tagsOK173_5 : checkFootprintTags host173 5 tags173_5 = true := by decide +kernel
theorem tagLabelsOK173_5 : checkTagLabels models5 tags173_5 = true := by decide +kernel

def tags173_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [0, 3, 4, 2, 1, 6]),
  (1260, [2, 1, 3, 4, 0, 7]),
  (3448, [0, 3, 5, 1, 2, 6]),
  (1182, [1, 2, 0, 5, 7, 3]),
  (3298, [0, 3, 2, 7, 1, 6]),
  (1197, [0, 2, 5, 1, 4, 6]),
  (1118, [2, 1, 0, 5, 4, 7]),
  (1109, [0, 2, 4, 7, 1, 6]),
  (1197, [0, 2, 5, 1, 7, 6]),
  (1197, [1, 3, 6, 0, 4, 5]),
  (77, [1, 3, 4, 0, 5, 7]),
  (94, [3, 0, 1, 6, 4, 7]),
  (94, [1, 6, 0, 3, 5, 7]),
  (13, [0, 1, 5, 6, 4, 7]),
  (1260, [2, 3, 6, 0, 4, 5]),
  (1101, [2, 4, 3, 0, 5, 7]),
  (1260, [2, 3, 6, 0, 4, 7]),
  (1110, [2, 6, 0, 3, 5, 7]),
  (1101, [2, 0, 6, 4, 5, 7]),
  (13, [3, 6, 0, 4, 5, 7]),
  (1260, [3, 2, 5, 1, 4, 6]),
  (1260, [2, 1, 3, 4, 5, 7]),
  (1110, [3, 2, 4, 7, 1, 6]),
  (1196, [2, 3, 1, 5, 6, 7]),
  (77, [2, 5, 1, 4, 7, 6]),
  (77, [3, 1, 5, 4, 6, 7]),
  (1110, [2, 3, 4, 6, 5, 7])
]
theorem tagsOK173_6 : checkFootprintTags host173 6 tags173_6 = true := by decide +kernel
theorem tagLabelsOK173_6 : checkTagLabels models6 tags173_6 = true := by decide +kernel

theorem valueTagged173_0 : bTagged0 host173 tags173_4 tags173_5 tags173_6 = 2020055613120000000000000 := by decide +kernel
theorem valueTagged173_1 : bTagged1 host173 tags173_4 tags173_5 tags173_6 = 0 := by decide +kernel
theorem valueTagged173_2 : bTagged2 host173 tags173_4 tags173_5 tags173_6 = -240326294688000000000000 := by decide +kernel
theorem valueTagged173_3 : bTagged3 host173 tags173_4 tags173_5 tags173_6 = 0 := by decide +kernel
theorem valueTagged173_4 : bTagged4 host173 tags173_4 tags173_5 tags173_6 = 0 := by decide +kernel
theorem valueTagged173_5 : bTagged5 host173 tags173_4 tags173_5 tags173_6 = 0 := by decide +kernel
theorem valueTagged173_6 : bTagged6 host173 tags173_4 tags173_5 tags173_6 = 5301678057900488210188800 := by decide +kernel
theorem valueTagged173_7 : bTagged7 host173 tags173_4 tags173_5 tags173_6 = 5351543467036671081542400 := by decide +kernel
theorem valueTagged173_8 : bTagged8 host173 tags173_4 tags173_5 tags173_6 = -2869925781530100398616000 := by decide +kernel
theorem valueTagged173_9 : bTagged9 host173 tags173_4 tags173_5 tags173_6 = -331949921815845285033600 := by decide +kernel
theorem valueTagged173_10 : bTagged10 host173 tags173_4 tags173_5 tags173_6 = -954570862577661852528000 := by decide +kernel
theorem valueTagged173_11 : bTagged11 host173 tags173_4 tags173_5 tags173_6 = 3494286706458571589952000 := by decide +kernel
theorem valueTagged173_12 : bTagged12 host173 tags173_4 tags173_5 tags173_6 = -1900399729905643000406400 := by decide +kernel
theorem valueTagged173_13 : bTagged13 host173 tags173_4 tags173_5 tags173_6 = -5792469014178795851683200 := by decide +kernel
theorem valueTagged173_14 : bTagged14 host173 tags173_4 tags173_5 tags173_6 = 854121830252358231676800 := by decide +kernel
theorem valueTagged173_15 : bTagged15 host173 tags173_4 tags173_5 tags173_6 = 0 := by decide +kernel
theorem valueTagged173_16 : bTagged16 host173 tags173_4 tags173_5 tags173_6 = -818642604254282593488000 := by decide +kernel
theorem valueTagged173_17 : bTagged17 host173 tags173_4 tags173_5 tags173_6 = -1344201239742015263836800 := by decide +kernel
theorem valueTagged173_18 : bTagged18 host173 tags173_4 tags173_5 tags173_6 = -140104253390308390382400 := by decide +kernel
theorem valueTagged173_19 : bTagged19 host173 tags173_4 tags173_5 tags173_6 = -2687274791276870676044160 := by decide +kernel
end Erdos23Certificate103R1H8Core
