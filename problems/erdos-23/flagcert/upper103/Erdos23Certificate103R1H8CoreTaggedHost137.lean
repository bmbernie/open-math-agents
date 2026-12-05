import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags137_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (13, [0, 2, 7, 1]),
  (13, [1, 3, 4, 0]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (13, [1, 3, 7, 0]),
  (3, [0, 1, 5, 4]),
  (3, [1, 0, 6, 4]),
  (1, [0, 1, 4, 7]),
  (30, [0, 6, 1, 5]),
  (3, [0, 1, 5, 7]),
  (3, [1, 0, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (1, [0, 2, 3, 6]),
  (13, [2, 7, 3, 0]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (11, [2, 0, 4, 7]),
  (13, [0, 5, 6, 2]),
  (13, [0, 2, 7, 5]),
  (3, [2, 0, 7, 6]),
  (12, [0, 3, 4, 5]),
  (1, [3, 4, 0, 6]),
  (3, [3, 4, 7, 0]),
  (3, [5, 0, 6, 3]),
  (12, [0, 3, 7, 5]),
  (1, [3, 7, 0, 6]),
  (3, [5, 0, 6, 4]),
  (1, [0, 5, 4, 7]),
  (0, [0, 4, 6, 7]),
  (3, [5, 0, 6, 7]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (3, [1, 3, 6, 2]),
  (13, [3, 7, 2, 1]),
  (1, [2, 4, 1, 5]),
  (12, [1, 2, 4, 6]),
  (3, [2, 4, 7, 1]),
  (3, [6, 1, 5, 2]),
  (1, [2, 7, 1, 5]),
  (12, [1, 2, 7, 6]),
  (3, [3, 1, 4, 5]),
  (13, [1, 3, 4, 6]),
  (11, [3, 1, 4, 7]),
  (13, [1, 6, 5, 3]),
  (3, [3, 1, 7, 5]),
  (13, [1, 3, 7, 6]),
  (3, [6, 1, 5, 4]),
  (0, [1, 4, 5, 7]),
  (1, [1, 6, 4, 7]),
  (3, [6, 1, 5, 7]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (30, [2, 3, 4, 7]),
  (1, [5, 6, 2, 3]),
  (3, [7, 2, 3, 5]),
  (3, [7, 2, 3, 6]),
  (12, [2, 5, 6, 4]),
  (3, [2, 4, 7, 5]),
  (3, [2, 4, 7, 6]),
  (12, [2, 5, 6, 7]),
  (12, [3, 5, 6, 4]),
  (3, [3, 4, 7, 5]),
  (3, [3, 4, 7, 6]),
  (12, [3, 5, 6, 7]),
  (1, [5, 6, 4, 7])
]
theorem tagsOK137_4 : checkFootprintTags host137 4 tags137_4 = true := by decide +kernel
theorem tagLabelsOK137_4 : checkTagLabels models4 tags137_4 = true := by decide +kernel

def tags137_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (77, [1, 0, 2, 3, 6]),
  (236, [0, 3, 7, 2, 1]),
  (77, [0, 2, 4, 1, 5]),
  (86, [1, 2, 0, 4, 6]),
  (77, [2, 0, 1, 4, 7]),
  (94, [0, 6, 1, 5, 2]),
  (77, [0, 2, 7, 1, 5]),
  (86, [1, 2, 0, 7, 6]),
  (86, [0, 3, 1, 4, 5]),
  (77, [1, 3, 4, 0, 6]),
  (77, [3, 1, 0, 4, 7]),
  (94, [1, 5, 0, 6, 3]),
  (86, [0, 3, 1, 7, 5]),
  (77, [1, 3, 7, 0, 6]),
  (30, [0, 6, 1, 5, 4]),
  (3, [0, 1, 5, 4, 7]),
  (3, [1, 0, 6, 4, 7]),
  (30, [0, 6, 1, 5, 7]),
  (86, [0, 4, 2, 3, 5]),
  (13, [2, 4, 3, 0, 6]),
  (94, [2, 3, 4, 7, 0]),
  (13, [0, 5, 6, 2, 3]),
  (86, [0, 7, 2, 3, 5]),
  (13, [2, 7, 3, 0, 6]),
  (86, [2, 5, 0, 6, 4]),
  (77, [2, 0, 5, 4, 7]),
  (11, [2, 0, 4, 7, 6]),
  (86, [2, 5, 0, 6, 7]),
  (76, [5, 3, 4, 0, 6]),
  (76, [3, 0, 5, 4, 7]),
  (3, [3, 4, 7, 0, 6]),
  (76, [5, 3, 7, 0, 6]),
  (3, [5, 0, 6, 4, 7]),
  (13, [3, 4, 2, 1, 5]),
  (86, [1, 4, 3, 2, 6]),
  (94, [3, 2, 4, 7, 1]),
  (13, [1, 6, 5, 3, 2]),
  (13, [3, 7, 2, 1, 5]),
  (86, [1, 7, 3, 2, 6]),
  (76, [6, 2, 4, 1, 5]),
  (3, [2, 4, 7, 1, 5]),
  (76, [2, 1, 6, 4, 7]),
  (76, [6, 2, 7, 1, 5]),
  (86, [3, 6, 1, 5, 4]),
  (11, [3, 1, 4, 7, 5]),
  (77, [3, 1, 6, 4, 7]),
  (86, [3, 6, 1, 5, 7]),
  (3, [6, 1, 5, 4, 7]),
  (76, [4, 5, 6, 2, 3]),
  (30, [2, 3, 4, 7, 5]),
  (30, [2, 3, 4, 7, 6]),
  (76, [7, 5, 6, 2, 3]),
  (76, [2, 5, 6, 4, 7]),
  (76, [3, 5, 6, 4, 7])
]
theorem tagsOK137_5 : checkFootprintTags host137 5 tags137_5 = true := by decide +kernel
theorem tagLabelsOK137_5 : checkTagLabels models5 tags137_5 = true := by decide +kernel

def tags137_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (1260, [1, 2, 4, 3, 0, 6]),
  (3308, [2, 3, 1, 0, 4, 7]),
  (1197, [0, 1, 6, 5, 3, 2]),
  (1260, [0, 3, 7, 2, 1, 5]),
  (1260, [1, 2, 7, 3, 0, 6]),
  (3298, [0, 6, 2, 4, 1, 5]),
  (1109, [0, 2, 4, 7, 1, 5]),
  (1110, [2, 1, 0, 6, 4, 7]),
  (3298, [0, 6, 2, 7, 1, 5]),
  (3298, [1, 5, 3, 4, 0, 6]),
  (1110, [3, 0, 1, 5, 4, 7]),
  (1109, [1, 3, 4, 7, 0, 6]),
  (3298, [1, 5, 3, 7, 0, 6]),
  (30, [0, 6, 1, 5, 4, 7]),
  (1196, [4, 5, 0, 2, 6, 3]),
  (3298, [2, 3, 0, 5, 4, 7]),
  (94, [2, 3, 4, 7, 0, 6]),
  (1196, [5, 7, 2, 0, 3, 6]),
  (1110, [2, 5, 0, 6, 4, 7]),
  (1108, [3, 5, 0, 6, 4, 7]),
  (1196, [4, 6, 1, 3, 5, 2]),
  (94, [3, 2, 4, 7, 1, 5]),
  (3298, [3, 2, 1, 6, 4, 7]),
  (1196, [6, 7, 3, 1, 2, 5]),
  (1108, [2, 6, 1, 5, 4, 7]),
  (1110, [3, 6, 1, 5, 4, 7]),
  (3296, [2, 3, 5, 6, 4, 7])
]
theorem tagsOK137_6 : checkFootprintTags host137 6 tags137_6 = true := by decide +kernel
theorem tagLabelsOK137_6 : checkTagLabels models6 tags137_6 = true := by decide +kernel

theorem valueTagged137_0 : bTagged0 host137 tags137_4 tags137_5 tags137_6 = -3276715124044800000000000 := by decide +kernel
theorem valueTagged137_1 : bTagged1 host137 tags137_4 tags137_5 tags137_6 = 0 := by decide +kernel
theorem valueTagged137_2 : bTagged2 host137 tags137_4 tags137_5 tags137_6 = -714627513600000000000000 := by decide +kernel
theorem valueTagged137_3 : bTagged3 host137 tags137_4 tags137_5 tags137_6 = 0 := by decide +kernel
theorem valueTagged137_4 : bTagged4 host137 tags137_4 tags137_5 tags137_6 = 0 := by decide +kernel
theorem valueTagged137_5 : bTagged5 host137 tags137_4 tags137_5 tags137_6 = 0 := by decide +kernel
theorem valueTagged137_6 : bTagged6 host137 tags137_4 tags137_5 tags137_6 = 0 := by decide +kernel
theorem valueTagged137_7 : bTagged7 host137 tags137_4 tags137_5 tags137_6 = 316415826731784795436800 := by decide +kernel
theorem valueTagged137_8 : bTagged8 host137 tags137_4 tags137_5 tags137_6 = -9599703404113711673049600 := by decide +kernel
theorem valueTagged137_9 : bTagged9 host137 tags137_4 tags137_5 tags137_6 = 0 := by decide +kernel
theorem valueTagged137_10 : bTagged10 host137 tags137_4 tags137_5 tags137_6 = 5513379643575262241280000 := by decide +kernel
theorem valueTagged137_11 : bTagged11 host137 tags137_4 tags137_5 tags137_6 = -2060643645088483784947200 := by decide +kernel
theorem valueTagged137_12 : bTagged12 host137 tags137_4 tags137_5 tags137_6 = 8275681895052935785939200 := by decide +kernel
theorem valueTagged137_13 : bTagged13 host137 tags137_4 tags137_5 tags137_6 = 132451065367410210048000 := by decide +kernel
theorem valueTagged137_14 : bTagged14 host137 tags137_4 tags137_5 tags137_6 = 0 := by decide +kernel
theorem valueTagged137_15 : bTagged15 host137 tags137_4 tags137_5 tags137_6 = -1575213428582021399961600 := by decide +kernel
theorem valueTagged137_16 : bTagged16 host137 tags137_4 tags137_5 tags137_6 = -1597287808756926423360000 := by decide +kernel
theorem valueTagged137_17 : bTagged17 host137 tags137_4 tags137_5 tags137_6 = 492782517940359649161600 := by decide +kernel
theorem valueTagged137_18 : bTagged18 host137 tags137_4 tags137_5 tags137_6 = 2431908774368183133966720 := by decide +kernel
theorem valueTagged137_19 : bTagged19 host137 tags137_4 tags137_5 tags137_6 = 1603340170689151948439040 := by decide +kernel
end Erdos23Certificate103R1H8Core
