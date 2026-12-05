import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags165_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (30, [0, 6, 1, 2]),
  (13, [0, 2, 7, 1]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (13, [1, 3, 7, 0]),
  (3, [1, 0, 5, 4]),
  (3, [1, 0, 6, 4]),
  (1, [0, 1, 4, 7]),
  (11, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [1, 0, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (3, [2, 0, 6, 3]),
  (13, [2, 7, 3, 0]),
  (11, [2, 0, 4, 5]),
  (11, [2, 0, 4, 6]),
  (11, [2, 0, 4, 7]),
  (11, [2, 0, 5, 6]),
  (11, [2, 0, 5, 7]),
  (11, [2, 0, 6, 7]),
  (1, [3, 4, 0, 5]),
  (1, [3, 4, 0, 6]),
  (3, [3, 4, 7, 0]),
  (0, [0, 3, 5, 6]),
  (1, [3, 7, 0, 5]),
  (1, [3, 7, 0, 6]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (13, [1, 6, 2, 3]),
  (13, [3, 7, 2, 1]),
  (13, [2, 5, 1, 4]),
  (13, [2, 6, 1, 4]),
  (3, [2, 4, 7, 1]),
  (30, [1, 2, 5, 6]),
  (13, [2, 5, 1, 7]),
  (13, [2, 6, 1, 7]),
  (13, [1, 3, 4, 5]),
  (13, [1, 3, 4, 6]),
  (11, [3, 1, 4, 7]),
  (11, [1, 3, 5, 6]),
  (13, [1, 3, 7, 5]),
  (13, [1, 3, 7, 6]),
  (3, [1, 5, 6, 4]),
  (1, [1, 5, 4, 7]),
  (1, [1, 6, 4, 7]),
  (3, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (13, [2, 4, 3, 6]),
  (30, [2, 3, 4, 7]),
  (3, [2, 5, 6, 3]),
  (13, [2, 7, 3, 5]),
  (13, [2, 7, 3, 6]),
  (11, [2, 4, 5, 6]),
  (11, [2, 4, 5, 7]),
  (11, [2, 4, 6, 7]),
  (11, [2, 5, 6, 7]),
  (1, [3, 4, 5, 6]),
  (3, [3, 4, 7, 5]),
  (3, [3, 4, 7, 6]),
  (1, [3, 7, 5, 6]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK165_4 : checkFootprintTags host165 4 tags165_4 = true := by decide +kernel
theorem tagLabelsOK165_4 : checkTagLabels models4 tags165_4 = true := by decide +kernel

def tags165_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (94, [1, 2, 0, 6, 3]),
  (236, [0, 3, 7, 2, 1]),
  (94, [2, 1, 0, 5, 4]),
  (94, [2, 1, 0, 6, 4]),
  (77, [2, 0, 1, 4, 7]),
  (222, [1, 2, 0, 5, 6]),
  (94, [2, 1, 0, 5, 7]),
  (94, [2, 1, 0, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (77, [1, 3, 4, 0, 6]),
  (77, [3, 1, 0, 4, 7]),
  (75, [1, 0, 3, 5, 6]),
  (77, [1, 3, 7, 0, 5]),
  (77, [1, 3, 7, 0, 6]),
  (11, [1, 0, 5, 6, 4]),
  (3, [1, 0, 5, 4, 7]),
  (3, [1, 0, 6, 4, 7]),
  (11, [1, 0, 5, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (77, [2, 4, 3, 0, 6]),
  (94, [2, 3, 4, 7, 0]),
  (11, [2, 0, 5, 6, 3]),
  (77, [2, 7, 3, 0, 5]),
  (77, [2, 7, 3, 0, 6]),
  (75, [2, 0, 4, 5, 6]),
  (75, [2, 0, 4, 5, 7]),
  (75, [2, 0, 4, 6, 7]),
  (75, [2, 0, 5, 6, 7]),
  (1, [3, 4, 0, 5, 6]),
  (3, [3, 4, 7, 0, 5]),
  (3, [3, 4, 7, 0, 6]),
  (1, [3, 7, 0, 5, 6]),
  (0, [0, 4, 5, 6, 7]),
  (236, [1, 2, 4, 3, 5]),
  (236, [1, 2, 4, 3, 6]),
  (94, [3, 2, 4, 7, 1]),
  (94, [1, 2, 5, 6, 3]),
  (236, [1, 2, 7, 3, 5]),
  (236, [1, 2, 7, 3, 6]),
  (94, [2, 1, 5, 6, 4]),
  (77, [2, 5, 1, 4, 7]),
  (77, [2, 6, 1, 4, 7]),
  (94, [2, 1, 5, 6, 7]),
  (77, [1, 3, 4, 5, 6]),
  (77, [3, 1, 5, 4, 7]),
  (77, [3, 1, 6, 4, 7]),
  (77, [1, 3, 7, 5, 6]),
  (3, [1, 5, 6, 4, 7]),
  (77, [2, 4, 3, 5, 6]),
  (94, [2, 3, 4, 7, 5]),
  (94, [2, 3, 4, 7, 6]),
  (77, [2, 7, 3, 5, 6]),
  (75, [2, 4, 5, 6, 7]),
  (3, [3, 4, 7, 5, 6])
]
theorem tagsOK165_5 : checkFootprintTags host165 5 tags165_5 = true := by decide +kernel
theorem tagLabelsOK165_5 : checkTagLabels models5 tags165_5 = true := by decide +kernel

def tags165_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [1, 2, 4, 3, 0, 6]),
  (3308, [2, 3, 1, 0, 4, 7]),
  (1246, [1, 2, 0, 5, 6, 3]),
  (3308, [1, 2, 7, 3, 0, 5]),
  (3308, [1, 2, 7, 3, 0, 6]),
  (1246, [2, 1, 0, 5, 6, 4]),
  (1118, [2, 1, 0, 5, 4, 7]),
  (1118, [2, 1, 0, 6, 4, 7]),
  (1246, [2, 1, 0, 5, 6, 7]),
  (1101, [1, 3, 4, 0, 5, 6]),
  (1109, [1, 3, 4, 7, 0, 5]),
  (1109, [1, 3, 4, 7, 0, 6]),
  (1101, [1, 3, 7, 0, 5, 6]),
  (11, [1, 0, 5, 6, 4, 7]),
  (1101, [2, 4, 3, 0, 5, 6]),
  (1118, [2, 3, 4, 7, 0, 5]),
  (1118, [2, 3, 4, 7, 0, 6]),
  (1101, [2, 7, 3, 0, 5, 6]),
  (1099, [2, 0, 4, 5, 6, 7]),
  (3, [3, 4, 7, 0, 5, 6]),
  (3308, [1, 2, 4, 3, 5, 6]),
  (3308, [2, 3, 1, 5, 4, 7]),
  (3308, [2, 3, 1, 6, 4, 7]),
  (3308, [1, 2, 7, 3, 5, 6]),
  (1118, [2, 1, 5, 6, 4, 7]),
  (1109, [1, 3, 4, 7, 5, 6]),
  (1118, [2, 3, 4, 7, 5, 6])
]
theorem tagsOK165_6 : checkFootprintTags host165 6 tags165_6 = true := by decide +kernel
theorem tagLabelsOK165_6 : checkTagLabels models6 tags165_6 = true := by decide +kernel

theorem valueTagged165_0 : bTagged0 host165 tags165_4 tags165_5 tags165_6 = 2484273523276800000000000 := by decide +kernel
theorem valueTagged165_1 : bTagged1 host165 tags165_4 tags165_5 tags165_6 = -178219450368000000000000 := by decide +kernel
theorem valueTagged165_2 : bTagged2 host165 tags165_4 tags165_5 tags165_6 = -3259977565248000000000000 := by decide +kernel
theorem valueTagged165_3 : bTagged3 host165 tags165_4 tags165_5 tags165_6 = -1019870122126267232908800 := by decide +kernel
theorem valueTagged165_4 : bTagged4 host165 tags165_4 tags165_5 tags165_6 = 0 := by decide +kernel
theorem valueTagged165_5 : bTagged5 host165 tags165_4 tags165_5 tags165_6 = -3891376883786811671635200 := by decide +kernel
theorem valueTagged165_6 : bTagged6 host165 tags165_4 tags165_5 tags165_6 = 0 := by decide +kernel
theorem valueTagged165_7 : bTagged7 host165 tags165_4 tags165_5 tags165_6 = 7174889304941514432384000 := by decide +kernel
theorem valueTagged165_8 : bTagged8 host165 tags165_4 tags165_5 tags165_6 = -689680555293524237424000 := by decide +kernel
theorem valueTagged165_9 : bTagged9 host165 tags165_4 tags165_5 tags165_6 = 0 := by decide +kernel
theorem valueTagged165_10 : bTagged10 host165 tags165_4 tags165_5 tags165_6 = -2072020483008000000000000 := by decide +kernel
theorem valueTagged165_11 : bTagged11 host165 tags165_4 tags165_5 tags165_6 = 0 := by decide +kernel
theorem valueTagged165_12 : bTagged12 host165 tags165_4 tags165_5 tags165_6 = 0 := by decide +kernel
theorem valueTagged165_13 : bTagged13 host165 tags165_4 tags165_5 tags165_6 = -3971320467133748216371200 := by decide +kernel
theorem valueTagged165_14 : bTagged14 host165 tags165_4 tags165_5 tags165_6 = 0 := by decide +kernel
theorem valueTagged165_15 : bTagged15 host165 tags165_4 tags165_5 tags165_6 = 0 := by decide +kernel
theorem valueTagged165_16 : bTagged16 host165 tags165_4 tags165_5 tags165_6 = 3372865271078400000000000 := by decide +kernel
theorem valueTagged165_17 : bTagged17 host165 tags165_4 tags165_5 tags165_6 = 2252089270789895503882560 := by decide +kernel
theorem valueTagged165_18 : bTagged18 host165 tags165_4 tags165_5 tags165_6 = -1025100957898438872667200 := by decide +kernel
theorem valueTagged165_19 : bTagged19 host165 tags165_4 tags165_5 tags165_6 = 765197810133809321400960 := by decide +kernel
end Erdos23Certificate103R1H8Core
