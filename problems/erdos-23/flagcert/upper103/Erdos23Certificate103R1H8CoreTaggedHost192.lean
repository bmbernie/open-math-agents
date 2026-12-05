import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags192_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (13, [0, 1, 7, 2]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (11, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (3, [1, 0, 7, 4]),
  (30, [0, 5, 1, 6]),
  (11, [1, 0, 5, 7]),
  (13, [0, 1, 7, 6]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (3, [0, 2, 6, 3]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (30, [0, 5, 2, 6]),
  (3, [2, 0, 5, 7]),
  (3, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (12, [0, 3, 4, 6]),
  (1, [3, 4, 0, 7]),
  (3, [6, 0, 5, 3]),
  (0, [0, 3, 5, 7]),
  (1, [0, 6, 3, 7]),
  (3, [6, 0, 5, 4]),
  (0, [0, 4, 5, 7]),
  (1, [0, 6, 4, 7]),
  (3, [6, 0, 5, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (1, [1, 3, 2, 6]),
  (3, [1, 3, 7, 2]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (12, [1, 2, 4, 7]),
  (11, [5, 1, 2, 6]),
  (13, [1, 5, 2, 7]),
  (1, [1, 7, 2, 6]),
  (13, [1, 3, 4, 5]),
  (3, [3, 1, 4, 6]),
  (13, [1, 3, 4, 7]),
  (13, [1, 5, 6, 3]),
  (11, [1, 3, 5, 7]),
  (3, [1, 3, 7, 6]),
  (3, [5, 1, 6, 4]),
  (3, [1, 5, 7, 4]),
  (1, [1, 7, 4, 6]),
  (13, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (3, [5, 2, 6, 3]),
  (1, [2, 5, 3, 7]),
  (0, [2, 3, 6, 7]),
  (13, [2, 5, 6, 4]),
  (3, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (3, [5, 2, 6, 7]),
  (12, [3, 5, 6, 4]),
  (1, [3, 4, 5, 7]),
  (1, [3, 4, 6, 7]),
  (1, [5, 6, 3, 7]),
  (1, [5, 6, 4, 7])
]
theorem tagsOK192_4 : checkFootprintTags host192 4 tags192_4 = true := by decide +kernel
theorem tagLabelsOK192_4 : checkTagLabels models4 tags192_4 = true := by decide +kernel

def tags192_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (77, [0, 1, 3, 2, 6]),
  (77, [1, 0, 2, 3, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (86, [1, 2, 0, 4, 7]),
  (222, [0, 5, 1, 2, 6]),
  (94, [1, 2, 0, 5, 7]),
  (77, [0, 1, 7, 2, 6]),
  (77, [1, 3, 4, 0, 5]),
  (86, [0, 3, 1, 4, 6]),
  (77, [1, 3, 4, 0, 7]),
  (94, [1, 6, 0, 5, 3]),
  (75, [1, 0, 3, 5, 7]),
  (77, [1, 0, 6, 3, 7]),
  (30, [0, 5, 1, 6, 4]),
  (11, [1, 0, 5, 7, 4]),
  (13, [0, 1, 7, 6, 4]),
  (94, [1, 6, 0, 5, 7]),
  (77, [2, 4, 3, 0, 5]),
  (86, [0, 4, 2, 3, 6]),
  (13, [2, 4, 3, 0, 7]),
  (30, [0, 5, 2, 6, 3]),
  (3, [2, 0, 5, 3, 7]),
  (3, [0, 2, 6, 3, 7]),
  (94, [2, 6, 0, 5, 4]),
  (11, [2, 0, 4, 5, 7]),
  (13, [0, 2, 4, 6, 7]),
  (30, [0, 5, 2, 6, 7]),
  (76, [6, 3, 4, 0, 5]),
  (1, [3, 4, 0, 5, 7]),
  (12, [0, 3, 4, 6, 7]),
  (3, [6, 0, 5, 3, 7]),
  (3, [6, 0, 5, 4, 7]),
  (236, [1, 2, 4, 3, 5]),
  (13, [3, 4, 2, 1, 6]),
  (86, [1, 4, 3, 2, 7]),
  (77, [5, 1, 3, 2, 6]),
  (77, [1, 5, 2, 3, 7]),
  (3, [1, 3, 7, 2, 6]),
  (77, [5, 2, 4, 1, 6]),
  (86, [1, 2, 5, 4, 7]),
  (12, [1, 2, 4, 7, 6]),
  (77, [5, 1, 7, 2, 6]),
  (86, [3, 5, 1, 6, 4]),
  (77, [1, 3, 4, 5, 7]),
  (13, [1, 3, 4, 7, 6]),
  (77, [1, 5, 6, 3, 7]),
  (13, [1, 5, 6, 7, 4]),
  (86, [4, 5, 2, 6, 3]),
  (13, [2, 4, 3, 5, 7]),
  (3, [4, 2, 3, 6, 7]),
  (3, [5, 2, 6, 3, 7]),
  (13, [2, 5, 6, 4, 7]),
  (12, [3, 5, 6, 4, 7])
]
theorem tagsOK192_5 : checkFootprintTags host192 5 tags192_5 = true := by decide +kernel
theorem tagLabelsOK192_5 : checkTagLabels models5 tags192_5 = true := by decide +kernel

def tags192_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [0, 3, 4, 2, 1, 6]),
  (1260, [1, 2, 4, 3, 0, 7]),
  (3302, [0, 5, 1, 3, 2, 6]),
  (1118, [1, 2, 0, 5, 3, 7]),
  (1109, [0, 1, 3, 7, 2, 6]),
  (3302, [0, 5, 2, 4, 1, 6]),
  (1182, [1, 2, 0, 5, 4, 7]),
  (1187, [0, 1, 2, 4, 7, 6]),
  (3302, [0, 5, 1, 7, 2, 6]),
  (3298, [1, 6, 3, 4, 0, 5]),
  (1101, [1, 3, 4, 0, 5, 7]),
  (1187, [1, 0, 3, 4, 6, 7]),
  (1118, [1, 6, 0, 5, 3, 7]),
  (94, [1, 6, 0, 5, 7, 4]),
  (3298, [2, 6, 4, 3, 0, 5]),
  (77, [2, 4, 3, 0, 5, 7]),
  (86, [0, 4, 2, 3, 6, 7]),
  (30, [0, 5, 2, 6, 3, 7]),
  (94, [2, 6, 0, 5, 4, 7]),
  (76, [6, 3, 4, 0, 5, 7]),
  (1260, [5, 3, 4, 2, 1, 6]),
  (1260, [1, 2, 4, 3, 5, 7]),
  (86, [1, 4, 3, 2, 7, 6]),
  (1109, [1, 5, 2, 6, 3, 7]),
  (1187, [5, 1, 2, 4, 7, 6]),
  (1187, [1, 3, 5, 6, 4, 7]),
  (86, [4, 5, 2, 6, 3, 7])
]
theorem tagsOK192_6 : checkFootprintTags host192 6 tags192_6 = true := by decide +kernel
theorem tagLabelsOK192_6 : checkTagLabels models6 tags192_6 = true := by decide +kernel

theorem valueTagged192_0 : bTagged0 host192 tags192_4 tags192_5 tags192_6 = 3477674621721600000000000 := by decide +kernel
theorem valueTagged192_1 : bTagged1 host192 tags192_4 tags192_5 tags192_6 = 0 := by decide +kernel
theorem valueTagged192_2 : bTagged2 host192 tags192_4 tags192_5 tags192_6 = 192928357824000000000000 := by decide +kernel
theorem valueTagged192_3 : bTagged3 host192 tags192_4 tags192_5 tags192_6 = 397467383259974161372800 := by decide +kernel
theorem valueTagged192_4 : bTagged4 host192 tags192_4 tags192_5 tags192_6 = 0 := by decide +kernel
theorem valueTagged192_5 : bTagged5 host192 tags192_4 tags192_5 tags192_6 = 0 := by decide +kernel
theorem valueTagged192_6 : bTagged6 host192 tags192_4 tags192_5 tags192_6 = 2975030945856633434860800 := by decide +kernel
theorem valueTagged192_7 : bTagged7 host192 tags192_4 tags192_5 tags192_6 = -2246083674508467142444800 := by decide +kernel
theorem valueTagged192_8 : bTagged8 host192 tags192_4 tags192_5 tags192_6 = -3869949564945622305820800 := by decide +kernel
theorem valueTagged192_9 : bTagged9 host192 tags192_4 tags192_5 tags192_6 = -7485916746965111487043200 := by decide +kernel
theorem valueTagged192_10 : bTagged10 host192 tags192_4 tags192_5 tags192_6 = 0 := by decide +kernel
theorem valueTagged192_11 : bTagged11 host192 tags192_4 tags192_5 tags192_6 = -1128306746525684102956800 := by decide +kernel
theorem valueTagged192_12 : bTagged12 host192 tags192_4 tags192_5 tags192_6 = 12535421680853679963369600 := by decide +kernel
theorem valueTagged192_13 : bTagged13 host192 tags192_4 tags192_5 tags192_6 = -3577373910213600720960000 := by decide +kernel
theorem valueTagged192_14 : bTagged14 host192 tags192_4 tags192_5 tags192_6 = 0 := by decide +kernel
theorem valueTagged192_15 : bTagged15 host192 tags192_4 tags192_5 tags192_6 = -2635313874877474052889600 := by decide +kernel
theorem valueTagged192_16 : bTagged16 host192 tags192_4 tags192_5 tags192_6 = 0 := by decide +kernel
theorem valueTagged192_17 : bTagged17 host192 tags192_4 tags192_5 tags192_6 = 3013415522535246280449600 := by decide +kernel
theorem valueTagged192_18 : bTagged18 host192 tags192_4 tags192_5 tags192_6 = -1564449564036682348426080 := by decide +kernel
theorem valueTagged192_19 : bTagged19 host192 tags192_4 tags192_5 tags192_6 = -142787881869159530771520 := by decide +kernel
end Erdos23Certificate103R1H8Core
