import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags254_4 : List (RootTag 8) := [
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
  (13, [0, 4, 7, 1]),
  (1, [0, 1, 5, 6]),
  (1, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (13, [0, 4, 6, 2]),
  (13, [0, 4, 7, 2]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (3, [4, 0, 5, 3]),
  (3, [4, 0, 6, 3]),
  (3, [4, 0, 7, 3]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (11, [4, 0, 5, 6]),
  (11, [4, 0, 5, 7]),
  (11, [4, 0, 6, 7]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (1, [4, 5, 1, 2]),
  (1, [4, 6, 1, 2]),
  (1, [4, 7, 1, 2]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (12, [1, 4, 5, 3]),
  (12, [1, 4, 6, 3]),
  (12, [1, 4, 7, 3]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (3, [4, 5, 6, 1]),
  (3, [4, 5, 7, 1]),
  (3, [4, 6, 7, 1]),
  (0, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (12, [2, 4, 6, 3]),
  (12, [2, 4, 7, 3]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (3, [4, 5, 6, 2]),
  (3, [4, 5, 7, 2]),
  (3, [4, 6, 7, 2]),
  (0, [2, 5, 6, 7]),
  (3, [4, 5, 6, 3]),
  (3, [4, 5, 7, 3]),
  (3, [4, 6, 7, 3]),
  (0, [3, 5, 6, 7]),
  (11, [4, 5, 6, 7])
]
theorem tagsOK254_4 : checkFootprintTags host254 4 tags254_4 = true := by decide +kernel
theorem tagLabelsOK254_4 : checkTagLabels models4 tags254_4 = true := by decide +kernel

def tags254_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (30, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (77, [0, 4, 5, 1, 2]),
  (77, [0, 4, 6, 1, 2]),
  (77, [0, 4, 7, 1, 2]),
  (3, [0, 1, 2, 5, 6]),
  (3, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (86, [1, 4, 0, 5, 3]),
  (86, [1, 4, 0, 6, 3]),
  (86, [1, 4, 0, 7, 3]),
  (3, [1, 0, 3, 5, 6]),
  (3, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (77, [4, 0, 1, 5, 6]),
  (77, [4, 0, 1, 5, 7]),
  (77, [4, 0, 1, 6, 7]),
  (1, [0, 1, 5, 6, 7]),
  (86, [2, 4, 0, 5, 3]),
  (86, [2, 4, 0, 6, 3]),
  (86, [2, 4, 0, 7, 3]),
  (3, [2, 0, 3, 5, 6]),
  (3, [2, 0, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (77, [4, 0, 2, 5, 6]),
  (77, [4, 0, 2, 5, 7]),
  (77, [4, 0, 2, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (11, [4, 0, 5, 6, 3]),
  (11, [4, 0, 5, 7, 3]),
  (11, [4, 0, 6, 7, 3]),
  (0, [0, 3, 5, 6, 7]),
  (75, [4, 0, 5, 6, 7]),
  (76, [3, 4, 5, 1, 2]),
  (76, [3, 4, 6, 1, 2]),
  (76, [3, 4, 7, 1, 2]),
  (3, [3, 1, 2, 5, 6]),
  (3, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (3, [4, 5, 6, 1, 2]),
  (3, [4, 5, 7, 1, 2]),
  (3, [4, 6, 7, 1, 2]),
  (0, [1, 2, 5, 6, 7]),
  (76, [4, 1, 3, 5, 6]),
  (76, [4, 1, 3, 5, 7]),
  (76, [4, 1, 3, 6, 7]),
  (1, [1, 3, 5, 6, 7]),
  (11, [4, 5, 6, 7, 1]),
  (76, [4, 2, 3, 5, 6]),
  (76, [4, 2, 3, 5, 7]),
  (76, [4, 2, 3, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (11, [4, 5, 6, 7, 2]),
  (11, [4, 5, 6, 7, 3])
]
theorem tagsOK254_5 : checkFootprintTags host254 5 tags254_5 = true := by decide +kernel
theorem tagLabelsOK254_5 : checkTagLabels models5 tags254_5 = true := by decide +kernel

def tags254_6 : List (RootTag 8) := [
  (3298, [0, 3, 4, 5, 1, 2]),
  (3298, [0, 3, 4, 6, 1, 2]),
  (3298, [0, 3, 4, 7, 1, 2]),
  (30, [0, 3, 1, 2, 5, 6]),
  (30, [0, 3, 1, 2, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (1109, [0, 4, 5, 6, 1, 2]),
  (1109, [0, 4, 5, 7, 1, 2]),
  (1109, [0, 4, 6, 7, 1, 2]),
  (3, [0, 1, 2, 5, 6, 7]),
  (1110, [4, 1, 0, 3, 5, 6]),
  (1110, [4, 1, 0, 3, 5, 7]),
  (1110, [4, 1, 0, 3, 6, 7]),
  (3, [1, 0, 3, 5, 6, 7]),
  (1101, [4, 0, 1, 5, 6, 7]),
  (1110, [4, 2, 0, 3, 5, 6]),
  (1110, [4, 2, 0, 3, 5, 7]),
  (1110, [4, 2, 0, 3, 6, 7]),
  (3, [2, 0, 3, 5, 6, 7]),
  (1101, [4, 0, 2, 5, 6, 7]),
  (75, [4, 0, 5, 6, 7, 3]),
  (1108, [3, 4, 5, 6, 1, 2]),
  (1108, [3, 4, 5, 7, 1, 2]),
  (1108, [3, 4, 6, 7, 1, 2]),
  (3, [3, 1, 2, 5, 6, 7]),
  (11, [4, 5, 6, 7, 1, 2]),
  (1100, [4, 1, 3, 5, 6, 7]),
  (1100, [4, 2, 3, 5, 6, 7])
]
theorem tagsOK254_6 : checkFootprintTags host254 6 tags254_6 = true := by decide +kernel
theorem tagLabelsOK254_6 : checkTagLabels models6 tags254_6 = true := by decide +kernel

theorem valueTagged254_0 : bTagged0 host254 tags254_4 tags254_5 tags254_6 = -2349548503488000000000000 := by decide +kernel
theorem valueTagged254_1 : bTagged1 host254 tags254_4 tags254_5 tags254_6 = 281630736384000000000000 := by decide +kernel
theorem valueTagged254_2 : bTagged2 host254 tags254_4 tags254_5 tags254_6 = 901650939552000000000000 := by decide +kernel
theorem valueTagged254_3 : bTagged3 host254 tags254_4 tags254_5 tags254_6 = 0 := by decide +kernel
theorem valueTagged254_4 : bTagged4 host254 tags254_4 tags254_5 tags254_6 = 0 := by decide +kernel
theorem valueTagged254_5 : bTagged5 host254 tags254_4 tags254_5 tags254_6 = -2296532524921969022092800 := by decide +kernel
theorem valueTagged254_6 : bTagged6 host254 tags254_4 tags254_5 tags254_6 = 0 := by decide +kernel
theorem valueTagged254_7 : bTagged7 host254 tags254_4 tags254_5 tags254_6 = 2135863870070267796192000 := by decide +kernel
theorem valueTagged254_8 : bTagged8 host254 tags254_4 tags254_5 tags254_6 = -27030135659087489984553600 := by decide +kernel
theorem valueTagged254_9 : bTagged9 host254 tags254_4 tags254_5 tags254_6 = 0 := by decide +kernel
theorem valueTagged254_10 : bTagged10 host254 tags254_4 tags254_5 tags254_6 = 0 := by decide +kernel
theorem valueTagged254_11 : bTagged11 host254 tags254_4 tags254_5 tags254_6 = 0 := by decide +kernel
theorem valueTagged254_12 : bTagged12 host254 tags254_4 tags254_5 tags254_6 = 10362703776575367578803200 := by decide +kernel
theorem valueTagged254_13 : bTagged13 host254 tags254_4 tags254_5 tags254_6 = 0 := by decide +kernel
theorem valueTagged254_14 : bTagged14 host254 tags254_4 tags254_5 tags254_6 = 0 := by decide +kernel
theorem valueTagged254_15 : bTagged15 host254 tags254_4 tags254_5 tags254_6 = 8397905136689807378323200 := by decide +kernel
theorem valueTagged254_16 : bTagged16 host254 tags254_4 tags254_5 tags254_6 = -257895303874117510348800 := by decide +kernel
theorem valueTagged254_17 : bTagged17 host254 tags254_4 tags254_5 tags254_6 = -1169110143562346058502080 := by decide +kernel
theorem valueTagged254_18 : bTagged18 host254 tags254_4 tags254_5 tags254_6 = 11016506117152615401815040 := by decide +kernel
theorem valueTagged254_19 : bTagged19 host254 tags254_4 tags254_5 tags254_6 = -51228646184345345465280 := by decide +kernel
end Erdos23Certificate103R1H8Core
