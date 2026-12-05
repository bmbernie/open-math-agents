import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags162_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (30, [0, 6, 1, 2]),
  (30, [0, 7, 1, 2]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (11, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [1, 0, 6, 4]),
  (3, [1, 0, 7, 4]),
  (11, [1, 0, 5, 6]),
  (11, [1, 0, 5, 7]),
  (11, [1, 0, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (3, [2, 0, 6, 3]),
  (3, [2, 0, 7, 3]),
  (11, [2, 0, 4, 5]),
  (11, [2, 0, 4, 6]),
  (11, [2, 0, 4, 7]),
  (11, [2, 0, 5, 6]),
  (11, [2, 0, 5, 7]),
  (11, [2, 0, 6, 7]),
  (1, [3, 4, 0, 5]),
  (1, [3, 4, 0, 6]),
  (1, [3, 4, 0, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (13, [1, 6, 2, 3]),
  (13, [1, 7, 2, 3]),
  (13, [2, 5, 1, 4]),
  (13, [2, 6, 1, 4]),
  (13, [2, 7, 1, 4]),
  (30, [1, 2, 5, 6]),
  (30, [1, 2, 5, 7]),
  (30, [1, 2, 6, 7]),
  (13, [1, 3, 4, 5]),
  (13, [1, 3, 4, 6]),
  (13, [1, 3, 4, 7]),
  (11, [1, 3, 5, 6]),
  (11, [1, 3, 5, 7]),
  (11, [1, 3, 6, 7]),
  (3, [1, 5, 6, 4]),
  (3, [1, 5, 7, 4]),
  (3, [1, 6, 7, 4]),
  (11, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (13, [2, 4, 3, 6]),
  (13, [2, 4, 3, 7]),
  (3, [2, 5, 6, 3]),
  (3, [2, 5, 7, 3]),
  (3, [2, 6, 7, 3]),
  (11, [2, 4, 5, 6]),
  (11, [2, 4, 5, 7]),
  (11, [2, 4, 6, 7]),
  (11, [2, 5, 6, 7]),
  (1, [3, 4, 5, 6]),
  (1, [3, 4, 5, 7]),
  (1, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK162_4 : checkFootprintTags host162 4 tags162_4 = true := by decide +kernel
theorem tagLabelsOK162_4 : checkTagLabels models4 tags162_4 = true := by decide +kernel

def tags162_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (94, [1, 2, 0, 6, 3]),
  (94, [1, 2, 0, 7, 3]),
  (94, [2, 1, 0, 5, 4]),
  (94, [2, 1, 0, 6, 4]),
  (94, [2, 1, 0, 7, 4]),
  (222, [1, 2, 0, 5, 6]),
  (222, [1, 2, 0, 5, 7]),
  (222, [1, 2, 0, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (77, [1, 3, 4, 0, 6]),
  (77, [1, 3, 4, 0, 7]),
  (75, [1, 0, 3, 5, 6]),
  (75, [1, 0, 3, 5, 7]),
  (75, [1, 0, 3, 6, 7]),
  (11, [1, 0, 5, 6, 4]),
  (11, [1, 0, 5, 7, 4]),
  (11, [1, 0, 6, 7, 4]),
  (75, [1, 0, 5, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (77, [2, 4, 3, 0, 6]),
  (77, [2, 4, 3, 0, 7]),
  (11, [2, 0, 5, 6, 3]),
  (11, [2, 0, 5, 7, 3]),
  (11, [2, 0, 6, 7, 3]),
  (75, [2, 0, 4, 5, 6]),
  (75, [2, 0, 4, 5, 7]),
  (75, [2, 0, 4, 6, 7]),
  (75, [2, 0, 5, 6, 7]),
  (1, [3, 4, 0, 5, 6]),
  (1, [3, 4, 0, 5, 7]),
  (1, [3, 4, 0, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
  (236, [1, 2, 4, 3, 5]),
  (236, [1, 2, 4, 3, 6]),
  (236, [1, 2, 4, 3, 7]),
  (94, [1, 2, 5, 6, 3]),
  (94, [1, 2, 5, 7, 3]),
  (94, [1, 2, 6, 7, 3]),
  (94, [2, 1, 5, 6, 4]),
  (94, [2, 1, 5, 7, 4]),
  (94, [2, 1, 6, 7, 4]),
  (222, [1, 2, 5, 6, 7]),
  (77, [1, 3, 4, 5, 6]),
  (77, [1, 3, 4, 5, 7]),
  (77, [1, 3, 4, 6, 7]),
  (75, [1, 3, 5, 6, 7]),
  (11, [1, 5, 6, 7, 4]),
  (77, [2, 4, 3, 5, 6]),
  (77, [2, 4, 3, 5, 7]),
  (77, [2, 4, 3, 6, 7]),
  (11, [2, 5, 6, 7, 3]),
  (75, [2, 4, 5, 6, 7]),
  (1, [3, 4, 5, 6, 7])
]
theorem tagsOK162_5 : checkFootprintTags host162 5 tags162_5 = true := by decide +kernel
theorem tagLabelsOK162_5 : checkTagLabels models5 tags162_5 = true := by decide +kernel

def tags162_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [1, 2, 4, 3, 0, 6]),
  (3308, [1, 2, 4, 3, 0, 7]),
  (1246, [1, 2, 0, 5, 6, 3]),
  (1246, [1, 2, 0, 5, 7, 3]),
  (1246, [1, 2, 0, 6, 7, 3]),
  (1246, [2, 1, 0, 5, 6, 4]),
  (1246, [2, 1, 0, 5, 7, 4]),
  (1246, [2, 1, 0, 6, 7, 4]),
  (3294, [1, 2, 0, 5, 6, 7]),
  (1101, [1, 3, 4, 0, 5, 6]),
  (1101, [1, 3, 4, 0, 5, 7]),
  (1101, [1, 3, 4, 0, 6, 7]),
  (1099, [1, 0, 3, 5, 6, 7]),
  (75, [1, 0, 5, 6, 7, 4]),
  (1101, [2, 4, 3, 0, 5, 6]),
  (1101, [2, 4, 3, 0, 5, 7]),
  (1101, [2, 4, 3, 0, 6, 7]),
  (75, [2, 0, 5, 6, 7, 3]),
  (1099, [2, 0, 4, 5, 6, 7]),
  (1, [3, 4, 0, 5, 6, 7]),
  (3308, [1, 2, 4, 3, 5, 6]),
  (3308, [1, 2, 4, 3, 5, 7]),
  (3308, [1, 2, 4, 3, 6, 7]),
  (1246, [1, 2, 5, 6, 7, 3]),
  (1246, [2, 1, 5, 6, 7, 4]),
  (1101, [1, 3, 4, 5, 6, 7]),
  (1101, [2, 4, 3, 5, 6, 7])
]
theorem tagsOK162_6 : checkFootprintTags host162 6 tags162_6 = true := by decide +kernel
theorem tagLabelsOK162_6 : checkTagLabels models6 tags162_6 = true := by decide +kernel

theorem valueTagged162_0 : bTagged0 host162 tags162_4 tags162_5 tags162_6 = 3527917864704000000000000 := by decide +kernel
theorem valueTagged162_1 : bTagged1 host162 tags162_4 tags162_5 tags162_6 = -356438900736000000000000 := by decide +kernel
theorem valueTagged162_2 : bTagged2 host162 tags162_4 tags162_5 tags162_6 = -5433295942080000000000000 := by decide +kernel
theorem valueTagged162_3 : bTagged3 host162 tags162_4 tags162_5 tags162_6 = 574055706775732481243520 := by decide +kernel
theorem valueTagged162_4 : bTagged4 host162 tags162_4 tags162_5 tags162_6 = 0 := by decide +kernel
theorem valueTagged162_5 : bTagged5 host162 tags162_4 tags162_5 tags162_6 = -280943305450999844313600 := by decide +kernel
theorem valueTagged162_6 : bTagged6 host162 tags162_4 tags162_5 tags162_6 = 0 := by decide +kernel
theorem valueTagged162_7 : bTagged7 host162 tags162_4 tags162_5 tags162_6 = -3214386616477827729024000 := by decide +kernel
theorem valueTagged162_8 : bTagged8 host162 tags162_4 tags162_5 tags162_6 = 0 := by decide +kernel
theorem valueTagged162_9 : bTagged9 host162 tags162_4 tags162_5 tags162_6 = 0 := by decide +kernel
theorem valueTagged162_10 : bTagged10 host162 tags162_4 tags162_5 tags162_6 = 8903623228416000000000000 := by decide +kernel
theorem valueTagged162_11 : bTagged11 host162 tags162_4 tags162_5 tags162_6 = 0 := by decide +kernel
theorem valueTagged162_12 : bTagged12 host162 tags162_4 tags162_5 tags162_6 = 0 := by decide +kernel
theorem valueTagged162_13 : bTagged13 host162 tags162_4 tags162_5 tags162_6 = -13046646622309540795584000 := by decide +kernel
theorem valueTagged162_14 : bTagged14 host162 tags162_4 tags162_5 tags162_6 = -1517530438905026378803200 := by decide +kernel
theorem valueTagged162_15 : bTagged15 host162 tags162_4 tags162_5 tags162_6 = 0 := by decide +kernel
theorem valueTagged162_16 : bTagged16 host162 tags162_4 tags162_5 tags162_6 = 3371686731417600000000000 := by decide +kernel
theorem valueTagged162_17 : bTagged17 host162 tags162_4 tags162_5 tags162_6 = 3338230349288648149351680 := by decide +kernel
theorem valueTagged162_18 : bTagged18 host162 tags162_4 tags162_5 tags162_6 = 0 := by decide +kernel
theorem valueTagged162_19 : bTagged19 host162 tags162_4 tags162_5 tags162_6 = 4075495125574758327920640 := by decide +kernel
end Erdos23Certificate103R1H8Core
