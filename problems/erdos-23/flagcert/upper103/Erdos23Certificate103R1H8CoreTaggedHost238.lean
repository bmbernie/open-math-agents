import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags238_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (13, [0, 1, 5, 4]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [0, 2, 4, 5]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [0, 4, 3, 5]),
  (1, [0, 4, 3, 6]),
  (1, [0, 4, 3, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (1, [0, 4, 5, 6]),
  (1, [0, 4, 5, 7]),
  (1, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (1, [1, 5, 2, 4]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (1, [1, 5, 2, 6]),
  (1, [1, 5, 2, 7]),
  (0, [1, 2, 6, 7]),
  (3, [1, 3, 5, 4]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (1, [1, 5, 4, 6]),
  (1, [1, 5, 4, 7]),
  (0, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (1, [2, 3, 4, 5]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (0, [2, 4, 5, 6]),
  (0, [2, 4, 5, 7]),
  (0, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK238_4 : checkFootprintTags host238 4 tags238_4 = true := by decide +kernel
theorem tagLabelsOK238_4 : checkTagLabels models4 tags238_4 = true := by decide +kernel

def tags238_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (77, [0, 1, 5, 2, 4]),
  (11, [0, 1, 2, 4, 6]),
  (11, [0, 1, 2, 4, 7]),
  (13, [0, 1, 5, 2, 6]),
  (13, [0, 1, 5, 2, 7]),
  (3, [0, 1, 2, 6, 7]),
  (77, [1, 0, 4, 3, 5]),
  (13, [0, 1, 3, 4, 6]),
  (13, [0, 1, 3, 4, 7]),
  (11, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (13, [0, 1, 5, 4, 6]),
  (13, [0, 1, 5, 4, 7]),
  (3, [0, 1, 4, 6, 7]),
  (3, [1, 0, 5, 6, 7]),
  (13, [0, 2, 3, 4, 5]),
  (13, [0, 2, 3, 4, 6]),
  (13, [0, 2, 3, 4, 7]),
  (3, [2, 0, 3, 5, 6]),
  (3, [2, 0, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (3, [0, 2, 4, 5, 6]),
  (3, [0, 2, 4, 5, 7]),
  (3, [0, 2, 4, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (1, [0, 4, 3, 5, 6]),
  (1, [0, 4, 3, 5, 7]),
  (1, [0, 4, 3, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (1, [0, 4, 5, 6, 7]),
  (13, [1, 3, 2, 5, 4]),
  (3, [3, 1, 2, 4, 6]),
  (3, [3, 1, 2, 4, 7]),
  (13, [1, 3, 2, 5, 6]),
  (13, [1, 3, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (1, [1, 5, 2, 4, 6]),
  (1, [1, 5, 2, 4, 7]),
  (0, [1, 2, 4, 6, 7]),
  (1, [1, 5, 2, 6, 7]),
  (3, [1, 3, 5, 4, 6]),
  (3, [1, 3, 5, 4, 7]),
  (1, [1, 3, 4, 6, 7]),
  (3, [1, 3, 5, 6, 7]),
  (1, [1, 5, 4, 6, 7]),
  (1, [2, 3, 4, 5, 6]),
  (1, [2, 3, 4, 5, 7]),
  (1, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (0, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK238_5 : checkFootprintTags host238 5 tags238_5 = true := by decide +kernel
theorem tagLabelsOK238_5 : checkTagLabels models5 tags238_5 = true := by decide +kernel

def tags238_6 : List (RootTag 8) := [
  (1197, [0, 1, 3, 2, 5, 4]),
  (94, [0, 3, 1, 2, 4, 6]),
  (94, [0, 3, 1, 2, 4, 7]),
  (94, [1, 2, 0, 3, 5, 6]),
  (94, [1, 2, 0, 3, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (77, [0, 1, 5, 2, 4, 6]),
  (77, [0, 1, 5, 2, 4, 7]),
  (11, [0, 1, 2, 4, 6, 7]),
  (13, [0, 1, 5, 2, 6, 7]),
  (77, [1, 0, 4, 3, 5, 6]),
  (77, [1, 0, 4, 3, 5, 7]),
  (13, [0, 1, 3, 4, 6, 7]),
  (11, [1, 0, 3, 5, 6, 7]),
  (13, [0, 1, 5, 4, 6, 7]),
  (13, [0, 2, 3, 4, 5, 6]),
  (13, [0, 2, 3, 4, 5, 7]),
  (13, [0, 2, 3, 4, 6, 7]),
  (3, [2, 0, 3, 5, 6, 7]),
  (3, [0, 2, 4, 5, 6, 7]),
  (1, [0, 4, 3, 5, 6, 7]),
  (13, [1, 3, 2, 5, 4, 6]),
  (13, [1, 3, 2, 5, 4, 7]),
  (3, [3, 1, 2, 4, 6, 7]),
  (13, [1, 3, 2, 5, 6, 7]),
  (1, [1, 5, 2, 4, 6, 7]),
  (3, [1, 3, 5, 4, 6, 7]),
  (1, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK238_6 : checkFootprintTags host238 6 tags238_6 = true := by decide +kernel
theorem tagLabelsOK238_6 : checkTagLabels models6 tags238_6 = true := by decide +kernel

theorem valueTagged238_0 : bTagged0 host238 tags238_4 tags238_5 tags238_6 = -14910252910617600000000000 := by decide +kernel
theorem valueTagged238_1 : bTagged1 host238 tags238_4 tags238_5 tags238_6 = 167218249728000000000000 := by decide +kernel
theorem valueTagged238_2 : bTagged2 host238 tags238_4 tags238_5 tags238_6 = 0 := by decide +kernel
theorem valueTagged238_3 : bTagged3 host238 tags238_4 tags238_5 tags238_6 = 0 := by decide +kernel
theorem valueTagged238_4 : bTagged4 host238 tags238_4 tags238_5 tags238_6 = 0 := by decide +kernel
theorem valueTagged238_5 : bTagged5 host238 tags238_4 tags238_5 tags238_6 = 5578084062227430134265600 := by decide +kernel
theorem valueTagged238_6 : bTagged6 host238 tags238_4 tags238_5 tags238_6 = 165204380225032414905600 := by decide +kernel
theorem valueTagged238_7 : bTagged7 host238 tags238_4 tags238_5 tags238_6 = -587958163218086901120000 := by decide +kernel
theorem valueTagged238_8 : bTagged8 host238 tags238_4 tags238_5 tags238_6 = 0 := by decide +kernel
theorem valueTagged238_9 : bTagged9 host238 tags238_4 tags238_5 tags238_6 = 0 := by decide +kernel
theorem valueTagged238_10 : bTagged10 host238 tags238_4 tags238_5 tags238_6 = 0 := by decide +kernel
theorem valueTagged238_11 : bTagged11 host238 tags238_4 tags238_5 tags238_6 = 974861741605550456908800 := by decide +kernel
theorem valueTagged238_12 : bTagged12 host238 tags238_4 tags238_5 tags238_6 = 0 := by decide +kernel
theorem valueTagged238_13 : bTagged13 host238 tags238_4 tags238_5 tags238_6 = 0 := by decide +kernel
theorem valueTagged238_14 : bTagged14 host238 tags238_4 tags238_5 tags238_6 = 7109381418838531383292800 := by decide +kernel
theorem valueTagged238_15 : bTagged15 host238 tags238_4 tags238_5 tags238_6 = -1827901788732274700390400 := by decide +kernel
theorem valueTagged238_16 : bTagged16 host238 tags238_4 tags238_5 tags238_6 = 0 := by decide +kernel
theorem valueTagged238_17 : bTagged17 host238 tags238_4 tags238_5 tags238_6 = -451327119930530898226560 := by decide +kernel
theorem valueTagged238_18 : bTagged18 host238 tags238_4 tags238_5 tags238_6 = -872817041388403214572800 := by decide +kernel
theorem valueTagged238_19 : bTagged19 host238 tags238_4 tags238_5 tags238_6 = 4597299491410893059940480 := by decide +kernel
end Erdos23Certificate103R1H8Core
