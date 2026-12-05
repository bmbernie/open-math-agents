import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags313_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (13, [0, 1, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (13, [0, 1, 4, 5]),
  (3, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (13, [0, 5, 6, 1]),
  (13, [0, 5, 7, 1]),
  (1, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 5, 6, 2]),
  (13, [0, 5, 7, 2]),
  (1, [0, 2, 6, 7]),
  (1, [0, 5, 3, 4]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (3, [5, 0, 6, 3]),
  (3, [5, 0, 7, 3]),
  (0, [0, 3, 6, 7]),
  (3, [5, 0, 6, 4]),
  (3, [5, 0, 7, 4]),
  (0, [0, 4, 6, 7]),
  (11, [5, 0, 6, 7]),
  (30, [1, 2, 3, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (3, [4, 1, 2, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (1, [5, 6, 1, 2]),
  (1, [5, 7, 1, 2]),
  (0, [1, 2, 6, 7]),
  (3, [1, 3, 4, 5]),
  (3, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (12, [1, 5, 6, 3]),
  (12, [1, 5, 7, 3]),
  (1, [1, 3, 6, 7]),
  (12, [1, 5, 6, 4]),
  (12, [1, 5, 7, 4]),
  (1, [1, 4, 6, 7]),
  (3, [5, 6, 7, 1]),
  (3, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (12, [2, 5, 6, 3]),
  (12, [2, 5, 7, 3]),
  (1, [2, 3, 6, 7]),
  (12, [2, 5, 6, 4]),
  (12, [2, 5, 7, 4]),
  (1, [2, 4, 6, 7]),
  (3, [5, 6, 7, 2]),
  (1, [5, 6, 3, 4]),
  (1, [5, 7, 3, 4]),
  (0, [3, 4, 6, 7]),
  (3, [5, 6, 7, 3]),
  (3, [5, 6, 7, 4])
]
theorem tagsOK313_4 : checkFootprintTags host313 4 tags313_4 = true := by decide +kernel
theorem tagLabelsOK313_4 : checkTagLabels models4 tags313_4 = true := by decide +kernel

def tags313_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [0, 4, 1, 2, 5]),
  (30, [0, 4, 1, 2, 6]),
  (30, [0, 4, 1, 2, 7]),
  (77, [0, 5, 6, 1, 2]),
  (77, [0, 5, 7, 1, 2]),
  (3, [0, 1, 2, 6, 7]),
  (77, [1, 0, 5, 3, 4]),
  (11, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (86, [1, 5, 0, 6, 3]),
  (86, [1, 5, 0, 7, 3]),
  (3, [1, 0, 3, 6, 7]),
  (86, [1, 5, 0, 6, 4]),
  (86, [1, 5, 0, 7, 4]),
  (3, [1, 0, 4, 6, 7]),
  (77, [5, 0, 1, 6, 7]),
  (77, [2, 0, 5, 3, 4]),
  (11, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (86, [2, 5, 0, 6, 3]),
  (86, [2, 5, 0, 7, 3]),
  (3, [2, 0, 3, 6, 7]),
  (86, [2, 5, 0, 6, 4]),
  (86, [2, 5, 0, 7, 4]),
  (3, [2, 0, 4, 6, 7]),
  (77, [5, 0, 2, 6, 7]),
  (3, [5, 0, 6, 3, 4]),
  (3, [5, 0, 7, 3, 4]),
  (0, [0, 3, 4, 6, 7]),
  (11, [5, 0, 6, 7, 3]),
  (11, [5, 0, 6, 7, 4]),
  (30, [1, 2, 3, 4, 5]),
  (30, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (76, [3, 5, 6, 1, 2]),
  (76, [3, 5, 7, 1, 2]),
  (3, [3, 1, 2, 6, 7]),
  (76, [4, 5, 6, 1, 2]),
  (76, [4, 5, 7, 1, 2]),
  (3, [4, 1, 2, 6, 7]),
  (3, [5, 6, 7, 1, 2]),
  (76, [1, 5, 6, 3, 4]),
  (76, [1, 5, 7, 3, 4]),
  (3, [1, 3, 4, 6, 7]),
  (76, [5, 1, 3, 6, 7]),
  (76, [5, 1, 4, 6, 7]),
  (76, [2, 5, 6, 3, 4]),
  (76, [2, 5, 7, 3, 4]),
  (3, [2, 3, 4, 6, 7]),
  (76, [5, 2, 3, 6, 7]),
  (76, [5, 2, 4, 6, 7]),
  (3, [5, 6, 7, 3, 4])
]
theorem tagsOK313_5 : checkFootprintTags host313 5 tags313_5 = true := by decide +kernel
theorem tagLabelsOK313_5 : checkTagLabels models5 tags313_5 = true := by decide +kernel

def tags313_6 : List (RootTag 8) := [
  (3302, [1, 2, 0, 5, 3, 4]),
  (222, [1, 2, 0, 3, 4, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (3298, [0, 3, 5, 6, 1, 2]),
  (3298, [0, 3, 5, 7, 1, 2]),
  (30, [0, 3, 1, 2, 6, 7]),
  (3298, [0, 4, 5, 6, 1, 2]),
  (3298, [0, 4, 5, 7, 1, 2]),
  (30, [0, 4, 1, 2, 6, 7]),
  (1109, [0, 5, 6, 7, 1, 2]),
  (1110, [1, 5, 0, 6, 3, 4]),
  (1110, [1, 5, 0, 7, 3, 4]),
  (11, [1, 0, 3, 4, 6, 7]),
  (1110, [5, 1, 0, 3, 6, 7]),
  (1110, [5, 1, 0, 4, 6, 7]),
  (1110, [2, 5, 0, 6, 3, 4]),
  (1110, [2, 5, 0, 7, 3, 4]),
  (11, [2, 0, 3, 4, 6, 7]),
  (1110, [5, 2, 0, 3, 6, 7]),
  (1110, [5, 2, 0, 4, 6, 7]),
  (11, [5, 0, 6, 7, 3, 4]),
  (3296, [1, 2, 5, 6, 3, 4]),
  (3296, [1, 2, 5, 7, 3, 4]),
  (30, [1, 2, 3, 4, 6, 7]),
  (1108, [3, 5, 6, 7, 1, 2]),
  (1108, [4, 5, 6, 7, 1, 2]),
  (1108, [1, 5, 6, 7, 3, 4]),
  (1108, [2, 5, 6, 7, 3, 4])
]
theorem tagsOK313_6 : checkFootprintTags host313 6 tags313_6 = true := by decide +kernel
theorem tagLabelsOK313_6 : checkTagLabels models6 tags313_6 = true := by decide +kernel

theorem valueTagged313_0 : bTagged0 host313 tags313_4 tags313_5 tags313_6 = -1157401552435200000000000 := by decide +kernel
theorem valueTagged313_1 : bTagged1 host313 tags313_4 tags313_5 tags313_6 = 283830976512000000000000 := by decide +kernel
theorem valueTagged313_2 : bTagged2 host313 tags313_4 tags313_5 tags313_6 = 194898412800000000000000 := by decide +kernel
theorem valueTagged313_3 : bTagged3 host313 tags313_4 tags313_5 tags313_6 = -601076331173823294635520 := by decide +kernel
theorem valueTagged313_4 : bTagged4 host313 tags313_4 tags313_5 tags313_6 = 0 := by decide +kernel
theorem valueTagged313_5 : bTagged5 host313 tags313_4 tags313_5 tags313_6 = -1300355457662364213849600 := by decide +kernel
theorem valueTagged313_6 : bTagged6 host313 tags313_4 tags313_5 tags313_6 = 0 := by decide +kernel
theorem valueTagged313_7 : bTagged7 host313 tags313_4 tags313_5 tags313_6 = 0 := by decide +kernel
theorem valueTagged313_8 : bTagged8 host313 tags313_4 tags313_5 tags313_6 = -369472355929089315590400 := by decide +kernel
theorem valueTagged313_9 : bTagged9 host313 tags313_4 tags313_5 tags313_6 = 0 := by decide +kernel
theorem valueTagged313_10 : bTagged10 host313 tags313_4 tags313_5 tags313_6 = -1011199172638846561344000 := by decide +kernel
theorem valueTagged313_11 : bTagged11 host313 tags313_4 tags313_5 tags313_6 = 0 := by decide +kernel
theorem valueTagged313_12 : bTagged12 host313 tags313_4 tags313_5 tags313_6 = -1176349274039568993753600 := by decide +kernel
theorem valueTagged313_13 : bTagged13 host313 tags313_4 tags313_5 tags313_6 = 0 := by decide +kernel
theorem valueTagged313_14 : bTagged14 host313 tags313_4 tags313_5 tags313_6 = 0 := by decide +kernel
theorem valueTagged313_15 : bTagged15 host313 tags313_4 tags313_5 tags313_6 = -4109466499314438361392000 := by decide +kernel
theorem valueTagged313_16 : bTagged16 host313 tags313_4 tags313_5 tags313_6 = -732079035433140461568000 := by decide +kernel
theorem valueTagged313_17 : bTagged17 host313 tags313_4 tags313_5 tags313_6 = 493475652988261495891200 := by decide +kernel
theorem valueTagged313_18 : bTagged18 host313 tags313_4 tags313_5 tags313_6 = 4405450657347794374115520 := by decide +kernel
theorem valueTagged313_19 : bTagged19 host313 tags313_4 tags313_5 tags313_6 = 5021415893998857192702720 := by decide +kernel
end Erdos23Certificate103R1H8Core
