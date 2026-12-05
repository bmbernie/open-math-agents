import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags133_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [0, 1, 5, 4]),
  (3, [1, 0, 6, 4]),
  (1, [0, 1, 4, 7]),
  (30, [0, 6, 1, 5]),
  (3, [0, 1, 5, 7]),
  (3, [1, 0, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (1, [0, 2, 3, 6]),
  (1, [0, 2, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 5, 6, 2]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (12, [0, 3, 4, 5]),
  (1, [3, 4, 0, 6]),
  (1, [3, 4, 0, 7]),
  (3, [5, 0, 6, 3]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (3, [5, 0, 6, 4]),
  (1, [0, 5, 4, 7]),
  (0, [0, 4, 6, 7]),
  (3, [5, 0, 6, 7]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (3, [1, 3, 6, 2]),
  (1, [1, 3, 2, 7]),
  (1, [2, 4, 1, 5]),
  (12, [1, 2, 4, 6]),
  (1, [2, 4, 1, 7]),
  (3, [6, 1, 5, 2]),
  (0, [1, 2, 5, 7]),
  (1, [1, 6, 2, 7]),
  (3, [3, 1, 4, 5]),
  (13, [1, 3, 4, 6]),
  (3, [3, 1, 4, 7]),
  (13, [1, 6, 5, 3]),
  (1, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (3, [6, 1, 5, 4]),
  (0, [1, 4, 5, 7]),
  (1, [1, 6, 4, 7]),
  (3, [6, 1, 5, 7]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (1, [5, 6, 2, 3]),
  (0, [2, 3, 5, 7]),
  (0, [2, 3, 6, 7]),
  (12, [2, 5, 6, 4]),
  (1, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [5, 6, 2, 7]),
  (12, [3, 5, 6, 4]),
  (1, [3, 4, 5, 7]),
  (1, [3, 4, 6, 7]),
  (1, [5, 6, 3, 7]),
  (1, [5, 6, 4, 7])
]
theorem tagsOK133_4 : checkFootprintTags host133 4 tags133_4 = true := by decide +kernel
theorem tagLabelsOK133_4 : checkTagLabels models4 tags133_4 = true := by decide +kernel

def tags133_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (77, [1, 0, 2, 3, 6]),
  (13, [0, 1, 3, 2, 7]),
  (77, [0, 2, 4, 1, 5]),
  (86, [1, 2, 0, 4, 6]),
  (13, [0, 2, 4, 1, 7]),
  (94, [0, 6, 1, 5, 2]),
  (11, [0, 1, 2, 5, 7]),
  (13, [0, 1, 6, 2, 7]),
  (86, [0, 3, 1, 4, 5]),
  (77, [1, 3, 4, 0, 6]),
  (13, [1, 3, 4, 0, 7]),
  (94, [1, 5, 0, 6, 3]),
  (13, [0, 1, 3, 5, 7]),
  (11, [1, 0, 3, 6, 7]),
  (30, [0, 6, 1, 5, 4]),
  (3, [0, 1, 5, 4, 7]),
  (3, [1, 0, 6, 4, 7]),
  (30, [0, 6, 1, 5, 7]),
  (86, [0, 4, 2, 3, 5]),
  (13, [2, 4, 3, 0, 6]),
  (13, [2, 4, 3, 0, 7]),
  (13, [0, 5, 6, 2, 3]),
  (3, [0, 2, 5, 3, 7]),
  (1, [0, 2, 3, 6, 7]),
  (86, [2, 5, 0, 6, 4]),
  (13, [0, 2, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (13, [0, 5, 6, 2, 7]),
  (76, [5, 3, 4, 0, 6]),
  (12, [0, 3, 4, 5, 7]),
  (1, [3, 4, 0, 6, 7]),
  (3, [5, 0, 6, 3, 7]),
  (3, [5, 0, 6, 4, 7]),
  (13, [3, 4, 2, 1, 5]),
  (86, [1, 4, 3, 2, 6]),
  (13, [3, 4, 2, 1, 7]),
  (13, [1, 6, 5, 3, 2]),
  (1, [1, 3, 2, 5, 7]),
  (3, [1, 3, 6, 2, 7]),
  (76, [6, 2, 4, 1, 5]),
  (1, [2, 4, 1, 5, 7]),
  (12, [1, 2, 4, 6, 7]),
  (3, [6, 1, 5, 2, 7]),
  (86, [3, 6, 1, 5, 4]),
  (3, [3, 1, 4, 5, 7]),
  (13, [1, 3, 4, 6, 7]),
  (13, [1, 6, 5, 3, 7]),
  (3, [6, 1, 5, 4, 7]),
  (76, [4, 5, 6, 2, 3]),
  (3, [4, 2, 3, 5, 7]),
  (3, [4, 2, 3, 6, 7]),
  (1, [5, 6, 2, 3, 7]),
  (12, [2, 5, 6, 4, 7]),
  (12, [3, 5, 6, 4, 7])
]
theorem tagsOK133_5 : checkFootprintTags host133 5 tags133_5 = true := by decide +kernel
theorem tagLabelsOK133_5 : checkTagLabels models5 tags133_5 = true := by decide +kernel

def tags133_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (1260, [1, 2, 4, 3, 0, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (1197, [0, 1, 6, 5, 3, 2]),
  (77, [0, 1, 3, 2, 5, 7]),
  (77, [1, 0, 2, 3, 6, 7]),
  (3298, [0, 6, 2, 4, 1, 5]),
  (77, [0, 2, 4, 1, 5, 7]),
  (86, [1, 2, 0, 4, 6, 7]),
  (94, [0, 6, 1, 5, 2, 7]),
  (3298, [1, 5, 3, 4, 0, 6]),
  (86, [0, 3, 1, 4, 5, 7]),
  (77, [1, 3, 4, 0, 6, 7]),
  (94, [1, 5, 0, 6, 3, 7]),
  (30, [0, 6, 1, 5, 4, 7]),
  (1196, [4, 5, 0, 2, 6, 3]),
  (86, [0, 4, 2, 3, 5, 7]),
  (13, [2, 4, 3, 0, 6, 7]),
  (13, [0, 5, 6, 2, 3, 7]),
  (86, [2, 5, 0, 6, 4, 7]),
  (76, [5, 3, 4, 0, 6, 7]),
  (1196, [4, 6, 1, 3, 5, 2]),
  (13, [3, 4, 2, 1, 5, 7]),
  (86, [1, 4, 3, 2, 6, 7]),
  (13, [1, 6, 5, 3, 2, 7]),
  (76, [6, 2, 4, 1, 5, 7]),
  (86, [3, 6, 1, 5, 4, 7]),
  (76, [4, 5, 6, 2, 3, 7])
]
theorem tagsOK133_6 : checkFootprintTags host133 6 tags133_6 = true := by decide +kernel
theorem tagLabelsOK133_6 : checkTagLabels models6 tags133_6 = true := by decide +kernel

theorem valueTagged133_0 : bTagged0 host133 tags133_4 tags133_5 tags133_6 = -4370966513280000000000000 := by decide +kernel
theorem valueTagged133_1 : bTagged1 host133 tags133_4 tags133_5 tags133_6 = 0 := by decide +kernel
theorem valueTagged133_2 : bTagged2 host133 tags133_4 tags133_5 tags133_6 = 914542936896000000000000 := by decide +kernel
theorem valueTagged133_3 : bTagged3 host133 tags133_4 tags133_5 tags133_6 = 0 := by decide +kernel
theorem valueTagged133_4 : bTagged4 host133 tags133_4 tags133_5 tags133_6 = 0 := by decide +kernel
theorem valueTagged133_5 : bTagged5 host133 tags133_4 tags133_5 tags133_6 = 0 := by decide +kernel
theorem valueTagged133_6 : bTagged6 host133 tags133_4 tags133_5 tags133_6 = -4625917794529769672409600 := by decide +kernel
theorem valueTagged133_7 : bTagged7 host133 tags133_4 tags133_5 tags133_6 = 15813645567881889725856000 := by decide +kernel
theorem valueTagged133_8 : bTagged8 host133 tags133_4 tags133_5 tags133_6 = 0 := by decide +kernel
theorem valueTagged133_9 : bTagged9 host133 tags133_4 tags133_5 tags133_6 = 0 := by decide +kernel
theorem valueTagged133_10 : bTagged10 host133 tags133_4 tags133_5 tags133_6 = -4759759232210356493126400 := by decide +kernel
theorem valueTagged133_11 : bTagged11 host133 tags133_4 tags133_5 tags133_6 = -1860178759596911980546560 := by decide +kernel
theorem valueTagged133_12 : bTagged12 host133 tags133_4 tags133_5 tags133_6 = -1639946377990066456281600 := by decide +kernel
theorem valueTagged133_13 : bTagged13 host133 tags133_4 tags133_5 tags133_6 = 0 := by decide +kernel
theorem valueTagged133_14 : bTagged14 host133 tags133_4 tags133_5 tags133_6 = 0 := by decide +kernel
theorem valueTagged133_15 : bTagged15 host133 tags133_4 tags133_5 tags133_6 = -752941020764625438873600 := by decide +kernel
theorem valueTagged133_16 : bTagged16 host133 tags133_4 tags133_5 tags133_6 = 0 := by decide +kernel
theorem valueTagged133_17 : bTagged17 host133 tags133_4 tags133_5 tags133_6 = -100268727280701078190080 := by decide +kernel
theorem valueTagged133_18 : bTagged18 host133 tags133_4 tags133_5 tags133_6 = 1474294379958458584992960 := by decide +kernel
theorem valueTagged133_19 : bTagged19 host133 tags133_4 tags133_5 tags133_6 = -150603763584531844185600 := by decide +kernel
end Erdos23Certificate103R1H8Core
