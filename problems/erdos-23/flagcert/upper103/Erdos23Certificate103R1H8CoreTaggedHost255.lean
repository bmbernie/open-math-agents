import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags255_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (3, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (13, [0, 4, 5, 1]),
  (13, [0, 4, 6, 1]),
  (3, [0, 1, 4, 7]),
  (1, [0, 1, 5, 6]),
  (12, [0, 5, 7, 1]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (13, [0, 4, 6, 2]),
  (3, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (12, [0, 5, 7, 2]),
  (1, [0, 2, 6, 7]),
  (3, [4, 0, 5, 3]),
  (3, [4, 0, 6, 3]),
  (1, [0, 4, 3, 7]),
  (0, [0, 3, 5, 6]),
  (1, [5, 7, 0, 3]),
  (0, [0, 3, 6, 7]),
  (11, [4, 0, 5, 6]),
  (13, [4, 5, 7, 0]),
  (3, [4, 0, 6, 7]),
  (1, [5, 7, 0, 6]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (1, [4, 5, 1, 2]),
  (1, [4, 6, 1, 2]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (1, [5, 7, 1, 2]),
  (0, [1, 2, 6, 7]),
  (12, [1, 4, 5, 3]),
  (12, [1, 4, 6, 3]),
  (1, [1, 3, 4, 7]),
  (1, [1, 3, 5, 6]),
  (12, [1, 5, 7, 3]),
  (1, [1, 3, 6, 7]),
  (3, [4, 5, 6, 1]),
  (3, [5, 4, 7, 1]),
  (1, [4, 6, 1, 7]),
  (1, [5, 7, 1, 6]),
  (12, [2, 4, 5, 3]),
  (12, [2, 4, 6, 3]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (12, [2, 5, 7, 3]),
  (1, [2, 3, 6, 7]),
  (3, [4, 5, 6, 2]),
  (3, [5, 4, 7, 2]),
  (1, [4, 6, 2, 7]),
  (1, [5, 7, 2, 6]),
  (3, [4, 5, 6, 3]),
  (3, [5, 4, 7, 3]),
  (1, [4, 6, 3, 7]),
  (1, [5, 7, 3, 6]),
  (13, [4, 5, 7, 6])
]
theorem tagsOK255_4 : checkFootprintTags host255 4 tags255_4 = true := by decide +kernel
theorem tagLabelsOK255_4 : checkTagLabels models4 tags255_4 = true := by decide +kernel

def tags255_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (30, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (77, [0, 4, 5, 1, 2]),
  (77, [0, 4, 6, 1, 2]),
  (11, [0, 1, 2, 4, 7]),
  (3, [0, 1, 2, 5, 6]),
  (76, [0, 5, 7, 1, 2]),
  (3, [0, 1, 2, 6, 7]),
  (86, [1, 4, 0, 5, 3]),
  (86, [1, 4, 0, 6, 3]),
  (13, [0, 1, 3, 4, 7]),
  (3, [1, 0, 3, 5, 6]),
  (76, [1, 5, 7, 0, 3]),
  (3, [1, 0, 3, 6, 7]),
  (77, [4, 0, 1, 5, 6]),
  (86, [0, 5, 4, 7, 1]),
  (13, [0, 4, 6, 1, 7]),
  (12, [0, 5, 7, 1, 6]),
  (86, [2, 4, 0, 5, 3]),
  (86, [2, 4, 0, 6, 3]),
  (13, [0, 2, 3, 4, 7]),
  (3, [2, 0, 3, 5, 6]),
  (76, [2, 5, 7, 0, 3]),
  (3, [2, 0, 3, 6, 7]),
  (77, [4, 0, 2, 5, 6]),
  (86, [0, 5, 4, 7, 2]),
  (13, [0, 4, 6, 2, 7]),
  (12, [0, 5, 7, 2, 6]),
  (11, [4, 0, 5, 6, 3]),
  (13, [4, 5, 7, 0, 3]),
  (3, [4, 0, 6, 3, 7]),
  (1, [5, 7, 0, 3, 6]),
  (77, [4, 5, 7, 0, 6]),
  (76, [3, 4, 5, 1, 2]),
  (76, [3, 4, 6, 1, 2]),
  (3, [3, 1, 2, 4, 7]),
  (3, [3, 1, 2, 5, 6]),
  (76, [3, 5, 7, 1, 2]),
  (3, [3, 1, 2, 6, 7]),
  (3, [4, 5, 6, 1, 2]),
  (3, [5, 4, 7, 1, 2]),
  (1, [4, 6, 1, 2, 7]),
  (1, [5, 7, 1, 2, 6]),
  (76, [4, 1, 3, 5, 6]),
  (76, [5, 1, 3, 4, 7]),
  (12, [1, 4, 6, 3, 7]),
  (12, [1, 5, 7, 3, 6]),
  (13, [4, 5, 7, 6, 1]),
  (76, [4, 2, 3, 5, 6]),
  (76, [5, 2, 3, 4, 7]),
  (12, [2, 4, 6, 3, 7]),
  (12, [2, 5, 7, 3, 6]),
  (13, [4, 5, 7, 6, 2]),
  (13, [4, 5, 7, 6, 3])
]
theorem tagsOK255_5 : checkFootprintTags host255 5 tags255_5 = true := by decide +kernel
theorem tagLabelsOK255_5 : checkTagLabels models5 tags255_5 = true := by decide +kernel

def tags255_6 : List (RootTag 8) := [
  (3298, [0, 3, 4, 5, 1, 2]),
  (3298, [0, 3, 4, 6, 1, 2]),
  (94, [0, 3, 1, 2, 4, 7]),
  (30, [0, 3, 1, 2, 5, 6]),
  (3296, [0, 3, 5, 7, 1, 2]),
  (30, [0, 3, 1, 2, 6, 7]),
  (1109, [0, 4, 5, 6, 1, 2]),
  (1110, [0, 5, 4, 7, 1, 2]),
  (77, [0, 4, 6, 1, 2, 7]),
  (76, [0, 5, 7, 1, 2, 6]),
  (1110, [4, 1, 0, 3, 5, 6]),
  (1196, [1, 5, 4, 0, 7, 3]),
  (86, [1, 4, 0, 6, 3, 7]),
  (76, [1, 5, 7, 0, 3, 6]),
  (1187, [4, 0, 5, 7, 1, 6]),
  (1110, [4, 2, 0, 3, 5, 6]),
  (1196, [2, 5, 4, 0, 7, 3]),
  (86, [2, 4, 0, 6, 3, 7]),
  (76, [2, 5, 7, 0, 3, 6]),
  (1187, [4, 0, 5, 7, 2, 6]),
  (77, [4, 5, 7, 0, 6, 3]),
  (1108, [3, 4, 5, 6, 1, 2]),
  (1108, [3, 5, 4, 7, 1, 2]),
  (76, [3, 4, 6, 1, 2, 7]),
  (76, [3, 5, 7, 1, 2, 6]),
  (13, [4, 5, 7, 6, 1, 2]),
  (1185, [4, 5, 1, 3, 7, 6]),
  (1185, [4, 5, 2, 3, 7, 6])
]
theorem tagsOK255_6 : checkFootprintTags host255 6 tags255_6 = true := by decide +kernel
theorem tagLabelsOK255_6 : checkTagLabels models6 tags255_6 = true := by decide +kernel

theorem valueTagged255_0 : bTagged0 host255 tags255_4 tags255_5 tags255_6 = -5786422006464000000000000 := by decide +kernel
theorem valueTagged255_1 : bTagged1 host255 tags255_4 tags255_5 tags255_6 = 0 := by decide +kernel
theorem valueTagged255_2 : bTagged2 host255 tags255_4 tags255_5 tags255_6 = 683888819904000000000000 := by decide +kernel
theorem valueTagged255_3 : bTagged3 host255 tags255_4 tags255_5 tags255_6 = 0 := by decide +kernel
theorem valueTagged255_4 : bTagged4 host255 tags255_4 tags255_5 tags255_6 = 0 := by decide +kernel
theorem valueTagged255_5 : bTagged5 host255 tags255_4 tags255_5 tags255_6 = 0 := by decide +kernel
theorem valueTagged255_6 : bTagged6 host255 tags255_4 tags255_5 tags255_6 = -1729363574777548531420800 := by decide +kernel
theorem valueTagged255_7 : bTagged7 host255 tags255_4 tags255_5 tags255_6 = -5954501587550098692873600 := by decide +kernel
theorem valueTagged255_8 : bTagged8 host255 tags255_4 tags255_5 tags255_6 = -8311264626068855532216000 := by decide +kernel
theorem valueTagged255_9 : bTagged9 host255 tags255_4 tags255_5 tags255_6 = 9572699953924480971936000 := by decide +kernel
theorem valueTagged255_10 : bTagged10 host255 tags255_4 tags255_5 tags255_6 = -5084370908139978068601600 := by decide +kernel
theorem valueTagged255_11 : bTagged11 host255 tags255_4 tags255_5 tags255_6 = 0 := by decide +kernel
theorem valueTagged255_12 : bTagged12 host255 tags255_4 tags255_5 tags255_6 = 10990807701377209688563200 := by decide +kernel
theorem valueTagged255_13 : bTagged13 host255 tags255_4 tags255_5 tags255_6 = 0 := by decide +kernel
theorem valueTagged255_14 : bTagged14 host255 tags255_4 tags255_5 tags255_6 = 0 := by decide +kernel
theorem valueTagged255_15 : bTagged15 host255 tags255_4 tags255_5 tags255_6 = 4289933490036068031897600 := by decide +kernel
theorem valueTagged255_16 : bTagged16 host255 tags255_4 tags255_5 tags255_6 = -2863316445418592789875200 := by decide +kernel
theorem valueTagged255_17 : bTagged17 host255 tags255_4 tags255_5 tags255_6 = 550024761235400240813760 := by decide +kernel
theorem valueTagged255_18 : bTagged18 host255 tags255_4 tags255_5 tags255_6 = 3641134868388829233426240 := by decide +kernel
theorem valueTagged255_19 : bTagged19 host255 tags255_4 tags255_5 tags255_6 = -57488783858076901695360 := by decide +kernel
end Erdos23Certificate103R1H8Core
