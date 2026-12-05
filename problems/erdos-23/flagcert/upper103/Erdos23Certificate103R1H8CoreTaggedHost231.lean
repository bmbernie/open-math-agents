import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags231_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [0, 1, 4, 5]),
  (13, [0, 4, 6, 1]),
  (3, [0, 1, 4, 7]),
  (13, [0, 5, 6, 1]),
  (3, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (11, [0, 2, 4, 5]),
  (13, [0, 4, 6, 2]),
  (3, [0, 2, 4, 7]),
  (13, [0, 5, 6, 2]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (3, [0, 4, 5, 3]),
  (3, [4, 0, 6, 3]),
  (1, [0, 4, 3, 7]),
  (3, [5, 0, 6, 3]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (30, [0, 6, 4, 5]),
  (3, [0, 4, 5, 7]),
  (3, [4, 0, 6, 7]),
  (3, [5, 0, 6, 7]),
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
theorem tagsOK231_4 : checkFootprintTags host231 4 tags231_4 = true := by decide +kernel
theorem tagLabelsOK231_4 : checkTagLabels models4 tags231_4 = true := by decide +kernel

def tags231_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (75, [0, 1, 2, 4, 5]),
  (77, [0, 4, 6, 1, 2]),
  (11, [0, 1, 2, 4, 7]),
  (77, [0, 5, 6, 1, 2]),
  (11, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (77, [0, 1, 3, 4, 5]),
  (86, [1, 4, 0, 6, 3]),
  (13, [0, 1, 3, 4, 7]),
  (86, [1, 5, 0, 6, 3]),
  (13, [0, 1, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (94, [0, 6, 4, 5, 1]),
  (11, [0, 1, 4, 5, 7]),
  (13, [0, 4, 6, 1, 7]),
  (13, [0, 5, 6, 1, 7]),
  (77, [0, 2, 3, 4, 5]),
  (86, [2, 4, 0, 6, 3]),
  (13, [0, 2, 3, 4, 7]),
  (86, [2, 5, 0, 6, 3]),
  (13, [0, 2, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (94, [0, 6, 4, 5, 2]),
  (11, [0, 2, 4, 5, 7]),
  (13, [0, 4, 6, 2, 7]),
  (13, [0, 5, 6, 2, 7]),
  (30, [0, 6, 4, 5, 3]),
  (3, [0, 4, 5, 3, 7]),
  (3, [4, 0, 6, 3, 7]),
  (3, [5, 0, 6, 3, 7]),
  (30, [0, 6, 4, 5, 7]),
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
theorem tagsOK231_5 : checkFootprintTags host231 5 tags231_5 = true := by decide +kernel
theorem tagLabelsOK231_5 : checkTagLabels models5 tags231_5 = true := by decide +kernel

def tags231_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (3298, [0, 3, 4, 6, 1, 2]),
  (94, [0, 3, 1, 2, 4, 7]),
  (3298, [0, 3, 5, 6, 1, 2]),
  (94, [0, 3, 1, 2, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (1118, [0, 6, 4, 5, 1, 2]),
  (75, [0, 1, 2, 4, 5, 7]),
  (77, [0, 4, 6, 1, 2, 7]),
  (77, [0, 5, 6, 1, 2, 7]),
  (3298, [0, 6, 1, 3, 4, 5]),
  (77, [0, 1, 3, 4, 5, 7]),
  (86, [1, 4, 0, 6, 3, 7]),
  (86, [1, 5, 0, 6, 3, 7]),
  (94, [0, 6, 4, 5, 1, 7]),
  (3298, [0, 6, 2, 3, 4, 5]),
  (77, [0, 2, 3, 4, 5, 7]),
  (86, [2, 4, 0, 6, 3, 7]),
  (86, [2, 5, 0, 6, 3, 7]),
  (94, [0, 6, 4, 5, 2, 7]),
  (30, [0, 6, 4, 5, 3, 7]),
  (1108, [3, 6, 4, 5, 1, 2]),
  (3, [3, 1, 2, 4, 5, 7]),
  (76, [3, 4, 6, 1, 2, 7]),
  (76, [3, 5, 6, 1, 2, 7]),
  (3, [6, 4, 5, 1, 2, 7]),
  (76, [6, 1, 3, 4, 5, 7]),
  (76, [6, 2, 3, 4, 5, 7])
]
theorem tagsOK231_6 : checkFootprintTags host231 6 tags231_6 = true := by decide +kernel
theorem tagLabelsOK231_6 : checkTagLabels models6 tags231_6 = true := by decide +kernel

theorem valueTagged231_0 : bTagged0 host231 tags231_4 tags231_5 tags231_6 = -457471842508800000000000 := by decide +kernel
theorem valueTagged231_1 : bTagged1 host231 tags231_4 tags231_5 tags231_6 = 327835779072000000000000 := by decide +kernel
theorem valueTagged231_2 : bTagged2 host231 tags231_4 tags231_5 tags231_6 = 1310516743968000000000000 := by decide +kernel
theorem valueTagged231_3 : bTagged3 host231 tags231_4 tags231_5 tags231_6 = 0 := by decide +kernel
theorem valueTagged231_4 : bTagged4 host231 tags231_4 tags231_5 tags231_6 = 0 := by decide +kernel
theorem valueTagged231_5 : bTagged5 host231 tags231_4 tags231_5 tags231_6 = 307247088369133274284800 := by decide +kernel
theorem valueTagged231_6 : bTagged6 host231 tags231_4 tags231_5 tags231_6 = 3052986992267117705740800 := by decide +kernel
theorem valueTagged231_7 : bTagged7 host231 tags231_4 tags231_5 tags231_6 = 7497017270161518612441600 := by decide +kernel
theorem valueTagged231_8 : bTagged8 host231 tags231_4 tags231_5 tags231_6 = -4995597921088855297651200 := by decide +kernel
theorem valueTagged231_9 : bTagged9 host231 tags231_4 tags231_5 tags231_6 = 0 := by decide +kernel
theorem valueTagged231_10 : bTagged10 host231 tags231_4 tags231_5 tags231_6 = 0 := by decide +kernel
theorem valueTagged231_11 : bTagged11 host231 tags231_4 tags231_5 tags231_6 = 0 := by decide +kernel
theorem valueTagged231_12 : bTagged12 host231 tags231_4 tags231_5 tags231_6 = -16619676610304093881305600 := by decide +kernel
theorem valueTagged231_13 : bTagged13 host231 tags231_4 tags231_5 tags231_6 = 0 := by decide +kernel
theorem valueTagged231_14 : bTagged14 host231 tags231_4 tags231_5 tags231_6 = 0 := by decide +kernel
theorem valueTagged231_15 : bTagged15 host231 tags231_4 tags231_5 tags231_6 = 6679537960058299827302400 := by decide +kernel
theorem valueTagged231_16 : bTagged16 host231 tags231_4 tags231_5 tags231_6 = 0 := by decide +kernel
theorem valueTagged231_17 : bTagged17 host231 tags231_4 tags231_5 tags231_6 = -55163740157498305075200 := by decide +kernel
theorem valueTagged231_18 : bTagged18 host231 tags231_4 tags231_5 tags231_6 = 2335164770838132800394240 := by decide +kernel
theorem valueTagged231_19 : bTagged19 host231 tags231_4 tags231_5 tags231_6 = 559486722729476975043840 := by decide +kernel
end Erdos23Certificate103R1H8Core
