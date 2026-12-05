import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags271_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (13, [0, 2, 6, 1]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (30, [0, 5, 1, 4]),
  (3, [0, 1, 4, 6]),
  (13, [0, 4, 7, 1]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (13, [0, 2, 6, 4]),
  (13, [0, 4, 7, 2]),
  (3, [2, 0, 6, 5]),
  (1, [0, 2, 5, 7]),
  (3, [2, 0, 6, 7]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (3, [4, 0, 7, 3]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (3, [4, 0, 5, 6]),
  (11, [4, 0, 5, 7]),
  (3, [4, 0, 7, 6]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (13, [2, 3, 1, 6]),
  (3, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (1, [2, 6, 1, 4]),
  (1, [4, 7, 1, 2]),
  (12, [1, 2, 6, 5]),
  (1, [1, 5, 2, 7]),
  (1, [2, 6, 1, 7]),
  (13, [1, 5, 4, 3]),
  (1, [1, 3, 4, 6]),
  (12, [1, 4, 7, 3]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (3, [5, 1, 4, 6]),
  (13, [4, 5, 1, 7]),
  (1, [4, 7, 1, 6]),
  (1, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (3, [2, 3, 6, 4]),
  (12, [2, 4, 7, 3]),
  (3, [2, 3, 6, 5]),
  (1, [2, 3, 5, 7]),
  (3, [2, 3, 6, 7]),
  (12, [2, 4, 5, 6]),
  (3, [4, 5, 7, 2]),
  (12, [2, 4, 7, 6]),
  (1, [2, 6, 5, 7]),
  (1, [4, 5, 3, 6]),
  (3, [4, 5, 7, 3]),
  (1, [4, 7, 3, 6]),
  (0, [3, 5, 6, 7]),
  (3, [4, 5, 7, 6])
]
theorem tagsOK271_4 : checkFootprintTags host271 4 tags271_4 = true := by decide +kernel
theorem tagLabelsOK271_4 : checkTagLabels models4 tags271_4 = true := by decide +kernel

def tags271_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [2, 1, 0, 3, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (77, [0, 2, 6, 1, 4]),
  (77, [0, 4, 7, 1, 2]),
  (86, [1, 2, 0, 6, 5]),
  (13, [0, 1, 5, 2, 7]),
  (13, [0, 2, 6, 1, 7]),
  (94, [1, 4, 0, 5, 3]),
  (13, [0, 1, 3, 4, 6]),
  (86, [1, 4, 0, 7, 3]),
  (11, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (30, [0, 5, 1, 4, 6]),
  (94, [4, 1, 0, 5, 7]),
  (13, [0, 4, 7, 1, 6]),
  (3, [1, 0, 5, 6, 7]),
  (86, [2, 4, 0, 5, 3]),
  (77, [2, 0, 4, 3, 6]),
  (86, [2, 4, 0, 7, 3]),
  (11, [2, 0, 3, 6, 5]),
  (3, [2, 0, 3, 5, 7]),
  (11, [2, 0, 3, 6, 7]),
  (86, [2, 4, 0, 5, 6]),
  (77, [4, 0, 2, 5, 7]),
  (86, [2, 4, 0, 7, 6]),
  (3, [2, 0, 6, 5, 7]),
  (3, [4, 0, 5, 3, 6]),
  (11, [4, 0, 5, 7, 3]),
  (3, [4, 0, 7, 3, 6]),
  (0, [0, 3, 5, 6, 7]),
  (11, [4, 0, 5, 7, 6]),
  (86, [3, 5, 1, 4, 2]),
  (13, [2, 3, 1, 6, 4]),
  (76, [3, 4, 7, 1, 2]),
  (86, [1, 2, 3, 6, 5]),
  (13, [1, 3, 2, 5, 7]),
  (13, [2, 3, 1, 6, 7]),
  (76, [5, 2, 6, 1, 4]),
  (13, [4, 5, 1, 7, 2]),
  (12, [2, 4, 7, 6, 1]),
  (12, [1, 2, 6, 5, 7]),
  (13, [1, 5, 4, 3, 6]),
  (86, [1, 4, 5, 7, 3]),
  (12, [1, 4, 7, 3, 6]),
  (3, [1, 3, 5, 6, 7]),
  (13, [4, 5, 1, 7, 6]),
  (76, [2, 4, 5, 3, 6]),
  (76, [4, 2, 3, 5, 7]),
  (76, [2, 4, 7, 3, 6]),
  (3, [2, 3, 6, 5, 7]),
  (76, [4, 2, 6, 5, 7]),
  (3, [4, 5, 7, 3, 6])
]
theorem tagsOK271_5 : checkFootprintTags host271 5 tags271_5 = true := by decide +kernel
theorem tagLabelsOK271_5 : checkTagLabels models5 tags271_5 = true := by decide +kernel

def tags271_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (1197, [0, 2, 3, 1, 6, 4]),
  (3298, [0, 3, 4, 7, 1, 2]),
  (1182, [1, 2, 0, 3, 6, 5]),
  (94, [1, 2, 0, 3, 5, 7]),
  (94, [2, 1, 0, 3, 6, 7]),
  (3298, [0, 5, 2, 6, 1, 4]),
  (1197, [0, 4, 5, 1, 7, 2]),
  (1187, [0, 2, 4, 7, 6, 1]),
  (86, [1, 2, 0, 6, 5, 7]),
  (94, [1, 4, 0, 5, 3, 6]),
  (1182, [1, 4, 0, 5, 7, 3]),
  (86, [1, 4, 0, 7, 3, 6]),
  (11, [1, 0, 3, 5, 6, 7]),
  (94, [4, 1, 0, 5, 7, 6]),
  (1110, [2, 4, 0, 5, 3, 6]),
  (1110, [4, 2, 0, 3, 5, 7]),
  (1110, [2, 4, 0, 7, 3, 6]),
  (11, [2, 0, 3, 6, 5, 7]),
  (1110, [4, 2, 0, 6, 5, 7]),
  (11, [4, 0, 5, 7, 3, 6]),
  (1196, [2, 5, 1, 3, 4, 6]),
  (1196, [3, 4, 5, 1, 7, 2]),
  (1185, [2, 3, 4, 7, 1, 6]),
  (86, [1, 2, 3, 6, 5, 7]),
  (1185, [4, 5, 2, 6, 1, 7]),
  (86, [1, 4, 5, 7, 3, 6]),
  (1108, [2, 4, 5, 7, 3, 6])
]
theorem tagsOK271_6 : checkFootprintTags host271 6 tags271_6 = true := by decide +kernel
theorem tagLabelsOK271_6 : checkTagLabels models6 tags271_6 = true := by decide +kernel

theorem valueTagged271_0 : bTagged0 host271 tags271_4 tags271_5 tags271_6 = -2134245705292800000000000 := by decide +kernel
theorem valueTagged271_1 : bTagged1 host271 tags271_4 tags271_5 tags271_6 = 283830976512000000000000 := by decide +kernel
theorem valueTagged271_2 : bTagged2 host271 tags271_4 tags271_5 tags271_6 = -14381997408000000000000 := by decide +kernel
theorem valueTagged271_3 : bTagged3 host271 tags271_4 tags271_5 tags271_6 = 0 := by decide +kernel
theorem valueTagged271_4 : bTagged4 host271 tags271_4 tags271_5 tags271_6 = 0 := by decide +kernel
theorem valueTagged271_5 : bTagged5 host271 tags271_4 tags271_5 tags271_6 = -225525517521224423232000 := by decide +kernel
theorem valueTagged271_6 : bTagged6 host271 tags271_4 tags271_5 tags271_6 = 0 := by decide +kernel
theorem valueTagged271_7 : bTagged7 host271 tags271_4 tags271_5 tags271_6 = 74073413752457852678400 := by decide +kernel
theorem valueTagged271_8 : bTagged8 host271 tags271_4 tags271_5 tags271_6 = 2263813989370579592812800 := by decide +kernel
theorem valueTagged271_9 : bTagged9 host271 tags271_4 tags271_5 tags271_6 = 9411128121378374508067200 := by decide +kernel
theorem valueTagged271_10 : bTagged10 host271 tags271_4 tags271_5 tags271_6 = -905423083109094312633600 := by decide +kernel
theorem valueTagged271_11 : bTagged11 host271 tags271_4 tags271_5 tags271_6 = -4970722026465464199091200 := by decide +kernel
theorem valueTagged271_12 : bTagged12 host271 tags271_4 tags271_5 tags271_6 = -6553663880048581206528000 := by decide +kernel
theorem valueTagged271_13 : bTagged13 host271 tags271_4 tags271_5 tags271_6 = 0 := by decide +kernel
theorem valueTagged271_14 : bTagged14 host271 tags271_4 tags271_5 tags271_6 = -1116645501494968813900800 := by decide +kernel
theorem valueTagged271_15 : bTagged15 host271 tags271_4 tags271_5 tags271_6 = 0 := by decide +kernel
theorem valueTagged271_16 : bTagged16 host271 tags271_4 tags271_5 tags271_6 = 3054962083763717124307200 := by decide +kernel
theorem valueTagged271_17 : bTagged17 host271 tags271_4 tags271_5 tags271_6 = -229489633491186718254720 := by decide +kernel
theorem valueTagged271_18 : bTagged18 host271 tags271_4 tags271_5 tags271_6 = 125718714980858299986720 := by decide +kernel
theorem valueTagged271_19 : bTagged19 host271 tags271_4 tags271_5 tags271_6 = 878336417651385163818240 := by decide +kernel
end Erdos23Certificate103R1H8Core
