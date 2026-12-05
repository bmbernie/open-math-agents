import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags222_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [0, 1, 4, 5]),
  (13, [0, 1, 6, 4]),
  (3, [0, 1, 4, 7]),
  (13, [0, 1, 6, 5]),
  (3, [0, 1, 5, 7]),
  (13, [1, 6, 7, 0]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (11, [0, 2, 4, 5]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (12, [0, 6, 7, 2]),
  (3, [0, 4, 5, 3]),
  (1, [0, 4, 3, 6]),
  (1, [0, 4, 3, 7]),
  (1, [0, 5, 3, 6]),
  (1, [0, 5, 3, 7]),
  (1, [6, 7, 0, 3]),
  (3, [0, 4, 5, 6]),
  (3, [0, 4, 5, 7]),
  (12, [0, 6, 7, 4]),
  (12, [0, 6, 7, 5]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (13, [1, 3, 2, 6]),
  (3, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (1, [1, 6, 2, 4]),
  (0, [1, 2, 4, 7]),
  (1, [1, 6, 2, 5]),
  (0, [1, 2, 5, 7]),
  (3, [6, 1, 7, 2]),
  (1, [1, 3, 4, 5]),
  (3, [1, 3, 6, 4]),
  (1, [1, 3, 4, 7]),
  (3, [1, 3, 6, 5]),
  (1, [1, 3, 5, 7]),
  (13, [1, 6, 7, 3]),
  (1, [1, 6, 4, 5]),
  (0, [1, 4, 5, 7]),
  (3, [6, 1, 7, 4]),
  (3, [6, 1, 7, 5]),
  (1, [2, 3, 4, 5]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (12, [2, 6, 7, 3]),
  (0, [2, 4, 5, 6]),
  (0, [2, 4, 5, 7]),
  (1, [6, 7, 2, 4]),
  (1, [6, 7, 2, 5]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (1, [6, 7, 3, 4]),
  (1, [6, 7, 3, 5]),
  (1, [6, 7, 4, 5])
]
theorem tagsOK222_4 : checkFootprintTags host222 4 tags222_4 = true := by decide +kernel
theorem tagLabelsOK222_4 : checkTagLabels models4 tags222_4 = true := by decide +kernel

def tags222_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [1, 2, 0, 3, 6]),
  (30, [0, 3, 1, 2, 7]),
  (75, [0, 1, 2, 4, 5]),
  (77, [0, 1, 6, 2, 4]),
  (11, [0, 1, 2, 4, 7]),
  (77, [0, 1, 6, 2, 5]),
  (11, [0, 1, 2, 5, 7]),
  (86, [0, 6, 1, 7, 2]),
  (77, [0, 1, 3, 4, 5]),
  (77, [1, 0, 4, 3, 6]),
  (13, [0, 1, 3, 4, 7]),
  (77, [1, 0, 5, 3, 6]),
  (13, [0, 1, 3, 5, 7]),
  (77, [1, 6, 7, 0, 3]),
  (77, [0, 1, 6, 4, 5]),
  (11, [0, 1, 4, 5, 7]),
  (86, [0, 6, 1, 7, 4]),
  (86, [0, 6, 1, 7, 5]),
  (77, [0, 2, 3, 4, 5]),
  (13, [0, 2, 3, 4, 6]),
  (13, [0, 2, 3, 4, 7]),
  (13, [0, 2, 3, 5, 6]),
  (13, [0, 2, 3, 5, 7]),
  (76, [2, 6, 7, 0, 3]),
  (11, [0, 2, 4, 5, 6]),
  (11, [0, 2, 4, 5, 7]),
  (76, [0, 6, 7, 2, 4]),
  (76, [0, 6, 7, 2, 5]),
  (3, [0, 4, 5, 3, 6]),
  (3, [0, 4, 5, 3, 7]),
  (12, [0, 6, 7, 4, 3]),
  (12, [0, 6, 7, 5, 3]),
  (76, [0, 6, 7, 4, 5]),
  (3, [3, 1, 2, 4, 5]),
  (13, [1, 3, 2, 6, 4]),
  (3, [3, 1, 2, 4, 7]),
  (13, [1, 3, 2, 6, 5]),
  (3, [3, 1, 2, 5, 7]),
  (86, [3, 6, 1, 7, 2]),
  (1, [1, 6, 2, 4, 5]),
  (0, [1, 2, 4, 5, 7]),
  (3, [6, 1, 7, 2, 4]),
  (3, [6, 1, 7, 2, 5]),
  (3, [1, 3, 6, 4, 5]),
  (1, [1, 3, 4, 5, 7]),
  (13, [1, 6, 7, 3, 4]),
  (13, [1, 6, 7, 3, 5]),
  (3, [6, 1, 7, 4, 5]),
  (1, [2, 3, 4, 5, 6]),
  (1, [2, 3, 4, 5, 7]),
  (12, [2, 6, 7, 3, 4]),
  (12, [2, 6, 7, 3, 5]),
  (1, [6, 7, 2, 4, 5]),
  (1, [6, 7, 3, 4, 5])
]
theorem tagsOK222_5 : checkFootprintTags host222 5 tags222_5 = true := by decide +kernel
theorem tagLabelsOK222_5 : checkTagLabels models5 tags222_5 = true := by decide +kernel

def tags222_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (1197, [0, 1, 3, 2, 6, 4]),
  (94, [0, 3, 1, 2, 4, 7]),
  (1197, [0, 1, 3, 2, 6, 5]),
  (94, [0, 3, 1, 2, 5, 7]),
  (3298, [1, 2, 6, 7, 0, 3]),
  (1101, [0, 1, 6, 2, 4, 5]),
  (75, [0, 1, 2, 4, 5, 7]),
  (1110, [0, 6, 1, 7, 2, 4]),
  (1110, [0, 6, 1, 7, 2, 5]),
  (1109, [0, 1, 3, 6, 4, 5]),
  (77, [0, 1, 3, 4, 5, 7]),
  (1187, [1, 0, 6, 7, 4, 3]),
  (1187, [1, 0, 6, 7, 5, 3]),
  (1110, [0, 6, 1, 7, 4, 5]),
  (77, [0, 2, 3, 4, 5, 6]),
  (77, [0, 2, 3, 4, 5, 7]),
  (1185, [0, 2, 6, 7, 3, 4]),
  (1185, [0, 2, 6, 7, 3, 5]),
  (1100, [0, 6, 7, 2, 4, 5]),
  (76, [0, 6, 7, 4, 5, 3]),
  (13, [1, 3, 2, 6, 4, 5]),
  (3, [3, 1, 2, 4, 5, 7]),
  (86, [3, 6, 1, 7, 2, 4]),
  (86, [3, 6, 1, 7, 2, 5]),
  (3, [6, 1, 7, 2, 4, 5]),
  (13, [1, 6, 7, 3, 4, 5]),
  (12, [2, 6, 7, 3, 4, 5])
]
theorem tagsOK222_6 : checkFootprintTags host222 6 tags222_6 = true := by decide +kernel
theorem tagLabelsOK222_6 : checkTagLabels models6 tags222_6 = true := by decide +kernel

theorem valueTagged222_0 : bTagged0 host222 tags222_4 tags222_5 tags222_6 = -3063143725747200000000000 := by decide +kernel
theorem valueTagged222_1 : bTagged1 host222 tags222_4 tags222_5 tags222_6 = 327835779072000000000000 := by decide +kernel
theorem valueTagged222_2 : bTagged2 host222 tags222_4 tags222_5 tags222_6 = 295413739488000000000000 := by decide +kernel
theorem valueTagged222_3 : bTagged3 host222 tags222_4 tags222_5 tags222_6 = 0 := by decide +kernel
theorem valueTagged222_4 : bTagged4 host222 tags222_4 tags222_5 tags222_6 = 0 := by decide +kernel
theorem valueTagged222_5 : bTagged5 host222 tags222_4 tags222_5 tags222_6 = -773146786702250915539200 := by decide +kernel
theorem valueTagged222_6 : bTagged6 host222 tags222_4 tags222_5 tags222_6 = 9945468852484971135974400 := by decide +kernel
theorem valueTagged222_7 : bTagged7 host222 tags222_4 tags222_5 tags222_6 = -201014638917613379712000 := by decide +kernel
theorem valueTagged222_8 : bTagged8 host222 tags222_4 tags222_5 tags222_6 = -4875969336209885489068800 := by decide +kernel
theorem valueTagged222_9 : bTagged9 host222 tags222_4 tags222_5 tags222_6 = -4569824642044534642857600 := by decide +kernel
theorem valueTagged222_10 : bTagged10 host222 tags222_4 tags222_5 tags222_6 = 0 := by decide +kernel
theorem valueTagged222_11 : bTagged11 host222 tags222_4 tags222_5 tags222_6 = 777805700929647774796800 := by decide +kernel
theorem valueTagged222_12 : bTagged12 host222 tags222_4 tags222_5 tags222_6 = 6227262815265985683456000 := by decide +kernel
theorem valueTagged222_13 : bTagged13 host222 tags222_4 tags222_5 tags222_6 = 0 := by decide +kernel
theorem valueTagged222_14 : bTagged14 host222 tags222_4 tags222_5 tags222_6 = 0 := by decide +kernel
theorem valueTagged222_15 : bTagged15 host222 tags222_4 tags222_5 tags222_6 = -5359810535580907592971200 := by decide +kernel
theorem valueTagged222_16 : bTagged16 host222 tags222_4 tags222_5 tags222_6 = 1878483489871543187212800 := by decide +kernel
theorem valueTagged222_17 : bTagged17 host222 tags222_4 tags222_5 tags222_6 = -545696990282028195401280 := by decide +kernel
theorem valueTagged222_18 : bTagged18 host222 tags222_4 tags222_5 tags222_6 = 701730728484672178026720 := by decide +kernel
theorem valueTagged222_19 : bTagged19 host222 tags222_4 tags222_5 tags222_6 = -823632876791300607439680 := by decide +kernel
end Erdos23Certificate103R1H8Core
