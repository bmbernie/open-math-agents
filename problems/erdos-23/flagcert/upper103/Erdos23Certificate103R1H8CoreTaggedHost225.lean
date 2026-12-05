import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags225_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (13, [1, 3, 6, 0]),
  (3, [1, 0, 3, 7]),
  (11, [0, 1, 4, 5]),
  (3, [0, 1, 4, 6]),
  (13, [0, 4, 7, 1]),
  (3, [0, 1, 5, 6]),
  (3, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (13, [2, 3, 6, 0]),
  (3, [2, 0, 3, 7]),
  (11, [0, 2, 4, 5]),
  (3, [0, 2, 4, 6]),
  (13, [0, 4, 7, 2]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (3, [0, 4, 5, 3]),
  (12, [0, 3, 6, 4]),
  (3, [4, 0, 7, 3]),
  (12, [0, 3, 6, 5]),
  (1, [0, 5, 3, 7]),
  (1, [3, 6, 0, 7]),
  (3, [0, 4, 5, 6]),
  (13, [0, 4, 7, 5]),
  (3, [4, 0, 7, 6]),
  (1, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (11, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (0, [1, 2, 4, 6]),
  (1, [4, 7, 1, 2]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (1, [1, 3, 4, 5]),
  (3, [3, 1, 6, 4]),
  (12, [1, 4, 7, 3]),
  (3, [3, 1, 6, 5]),
  (1, [1, 3, 5, 7]),
  (3, [3, 1, 6, 7]),
  (0, [1, 4, 5, 6]),
  (1, [4, 7, 1, 5]),
  (1, [4, 7, 1, 6]),
  (0, [1, 5, 6, 7]),
  (1, [2, 3, 4, 5]),
  (3, [3, 2, 6, 4]),
  (12, [2, 4, 7, 3]),
  (3, [3, 2, 6, 5]),
  (1, [2, 3, 5, 7]),
  (3, [3, 2, 6, 7]),
  (0, [2, 4, 5, 6]),
  (1, [4, 7, 2, 5]),
  (1, [4, 7, 2, 6]),
  (0, [2, 5, 6, 7]),
  (1, [3, 6, 4, 5]),
  (1, [4, 7, 3, 5]),
  (12, [3, 4, 7, 6]),
  (1, [3, 6, 5, 7]),
  (1, [4, 7, 5, 6])
]
theorem tagsOK225_4 : checkFootprintTags host225 4 tags225_4 = true := by decide +kernel
theorem tagLabelsOK225_4 : checkTagLabels models4 tags225_4 = true := by decide +kernel

def tags225_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [3, 0, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (75, [0, 1, 2, 4, 5]),
  (11, [0, 1, 2, 4, 6]),
  (77, [0, 4, 7, 1, 2]),
  (11, [0, 1, 2, 5, 6]),
  (11, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (77, [0, 1, 3, 4, 5]),
  (86, [0, 3, 1, 6, 4]),
  (86, [1, 4, 0, 7, 3]),
  (86, [0, 3, 1, 6, 5]),
  (13, [0, 1, 3, 5, 7]),
  (13, [1, 3, 6, 0, 7]),
  (11, [0, 1, 4, 5, 6]),
  (77, [0, 4, 7, 1, 5]),
  (13, [0, 4, 7, 1, 6]),
  (3, [0, 1, 5, 6, 7]),
  (77, [0, 2, 3, 4, 5]),
  (86, [0, 3, 2, 6, 4]),
  (86, [2, 4, 0, 7, 3]),
  (86, [0, 3, 2, 6, 5]),
  (13, [0, 2, 3, 5, 7]),
  (13, [2, 3, 6, 0, 7]),
  (11, [0, 2, 4, 5, 6]),
  (77, [0, 4, 7, 2, 5]),
  (13, [0, 4, 7, 2, 6]),
  (3, [0, 2, 5, 6, 7]),
  (76, [0, 3, 6, 4, 5]),
  (13, [0, 4, 7, 5, 3]),
  (76, [4, 3, 6, 0, 7]),
  (12, [0, 3, 6, 5, 7]),
  (13, [0, 4, 7, 5, 6]),
  (3, [3, 1, 2, 4, 5]),
  (11, [3, 1, 2, 6, 4]),
  (76, [3, 4, 7, 1, 2]),
  (11, [3, 1, 2, 6, 5]),
  (3, [3, 1, 2, 5, 7]),
  (11, [3, 1, 2, 6, 7]),
  (0, [1, 2, 4, 5, 6]),
  (1, [4, 7, 1, 2, 5]),
  (1, [4, 7, 1, 2, 6]),
  (0, [1, 2, 5, 6, 7]),
  (3, [3, 1, 6, 4, 5]),
  (12, [1, 4, 7, 3, 5]),
  (76, [3, 4, 7, 1, 6]),
  (3, [3, 1, 6, 5, 7]),
  (1, [4, 7, 1, 5, 6]),
  (3, [3, 2, 6, 4, 5]),
  (12, [2, 4, 7, 3, 5]),
  (76, [3, 4, 7, 2, 6]),
  (3, [3, 2, 6, 5, 7]),
  (1, [4, 7, 2, 5, 6]),
  (12, [3, 4, 7, 6, 5])
]
theorem tagsOK225_5 : checkFootprintTags host225 5 tags225_5 = true := by decide +kernel
theorem tagLabelsOK225_5 : checkTagLabels models5 tags225_5 = true := by decide +kernel

def tags225_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (1182, [0, 3, 1, 2, 6, 4]),
  (3298, [0, 3, 4, 7, 1, 2]),
  (1182, [0, 3, 1, 2, 6, 5]),
  (94, [0, 3, 1, 2, 5, 7]),
  (94, [3, 0, 1, 2, 6, 7]),
  (75, [0, 1, 2, 4, 5, 6]),
  (1101, [0, 4, 7, 1, 2, 5]),
  (77, [0, 4, 7, 1, 2, 6]),
  (11, [0, 1, 2, 5, 6, 7]),
  (1110, [0, 3, 1, 6, 4, 5]),
  (1187, [0, 1, 4, 7, 3, 5]),
  (1196, [3, 4, 0, 1, 7, 6]),
  (86, [0, 3, 1, 6, 5, 7]),
  (77, [0, 4, 7, 1, 5, 6]),
  (1110, [0, 3, 2, 6, 4, 5]),
  (1187, [0, 2, 4, 7, 3, 5]),
  (1196, [3, 4, 0, 2, 7, 6]),
  (86, [0, 3, 2, 6, 5, 7]),
  (77, [0, 4, 7, 2, 5, 6]),
  (1185, [0, 4, 3, 6, 7, 5]),
  (11, [3, 1, 2, 6, 4, 5]),
  (76, [3, 4, 7, 1, 2, 5]),
  (1100, [3, 4, 7, 1, 2, 6]),
  (11, [3, 1, 2, 6, 5, 7]),
  (1, [4, 7, 1, 2, 5, 6]),
  (76, [3, 4, 7, 1, 6, 5]),
  (76, [3, 4, 7, 2, 6, 5])
]
theorem tagsOK225_6 : checkFootprintTags host225 6 tags225_6 = true := by decide +kernel
theorem tagLabelsOK225_6 : checkTagLabels models6 tags225_6 = true := by decide +kernel

theorem valueTagged225_0 : bTagged0 host225 tags225_4 tags225_5 tags225_6 = -3471568664256000000000000 := by decide +kernel
theorem valueTagged225_1 : bTagged1 host225 tags225_4 tags225_5 tags225_6 = 281630736384000000000000 := by decide +kernel
theorem valueTagged225_2 : bTagged2 host225 tags225_4 tags225_5 tags225_6 = 344138342688000000000000 := by decide +kernel
theorem valueTagged225_3 : bTagged3 host225 tags225_4 tags225_5 tags225_6 = 0 := by decide +kernel
theorem valueTagged225_4 : bTagged4 host225 tags225_4 tags225_5 tags225_6 = 0 := by decide +kernel
theorem valueTagged225_5 : bTagged5 host225 tags225_4 tags225_5 tags225_6 = 1043716207122802474617600 := by decide +kernel
theorem valueTagged225_6 : bTagged6 host225 tags225_4 tags225_5 tags225_6 = -22298918930881893541238400 := by decide +kernel
theorem valueTagged225_7 : bTagged7 host225 tags225_4 tags225_5 tags225_6 = 3101862323521784665094400 := by decide +kernel
theorem valueTagged225_8 : bTagged8 host225 tags225_4 tags225_5 tags225_6 = 453738839373594060652800 := by decide +kernel
theorem valueTagged225_9 : bTagged9 host225 tags225_4 tags225_5 tags225_6 = 27515793064743018832204800 := by decide +kernel
theorem valueTagged225_10 : bTagged10 host225 tags225_4 tags225_5 tags225_6 = 3068113627589242597862400 := by decide +kernel
theorem valueTagged225_11 : bTagged11 host225 tags225_4 tags225_5 tags225_6 = 0 := by decide +kernel
theorem valueTagged225_12 : bTagged12 host225 tags225_4 tags225_5 tags225_6 = -3034617228957608650915200 := by decide +kernel
theorem valueTagged225_13 : bTagged13 host225 tags225_4 tags225_5 tags225_6 = 0 := by decide +kernel
theorem valueTagged225_14 : bTagged14 host225 tags225_4 tags225_5 tags225_6 = -1066506712746050371975200 := by decide +kernel
theorem valueTagged225_15 : bTagged15 host225 tags225_4 tags225_5 tags225_6 = -2420106560108275859452800 := by decide +kernel
theorem valueTagged225_16 : bTagged16 host225 tags225_4 tags225_5 tags225_6 = -2923884547103884569062400 := by decide +kernel
theorem valueTagged225_17 : bTagged17 host225 tags225_4 tags225_5 tags225_6 = -438345656415404733966720 := by decide +kernel
theorem valueTagged225_18 : bTagged18 host225 tags225_4 tags225_5 tags225_6 = -350480141988361378424640 := by decide +kernel
theorem valueTagged225_19 : bTagged19 host225 tags225_4 tags225_5 tags225_6 = 137151278775247803129600 := by decide +kernel
end Erdos23Certificate103R1H8Core
