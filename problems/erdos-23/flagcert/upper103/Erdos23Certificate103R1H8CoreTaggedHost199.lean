import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags199_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (3, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (3, [1, 0, 3, 4]),
  (3, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (12, [0, 4, 5, 1]),
  (1, [0, 1, 4, 6]),
  (1, [0, 1, 4, 7]),
  (1, [0, 1, 5, 6]),
  (1, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (3, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (12, [0, 4, 5, 2]),
  (1, [0, 2, 4, 6]),
  (1, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [4, 5, 0, 3]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (1, [4, 5, 0, 6]),
  (1, [4, 5, 0, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (1, [4, 5, 1, 2]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (12, [1, 4, 5, 3]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (1, [4, 5, 1, 6]),
  (1, [4, 5, 1, 7]),
  (0, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (1, [4, 5, 2, 6]),
  (1, [4, 5, 2, 7]),
  (0, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (1, [4, 5, 3, 6]),
  (1, [4, 5, 3, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (1, [4, 5, 6, 7])
]
theorem tagsOK199_4 : checkFootprintTags host199 4 tags199_4 = true := by decide +kernel
theorem tagLabelsOK199_4 : checkTagLabels models4 tags199_4 = true := by decide +kernel

def tags199_5 : List (RootTag 8) := [
  (30, [0, 3, 1, 2, 4]),
  (30, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (76, [0, 4, 5, 1, 2]),
  (3, [0, 1, 2, 4, 6]),
  (3, [0, 1, 2, 4, 7]),
  (3, [0, 1, 2, 5, 6]),
  (3, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (76, [1, 4, 5, 0, 3]),
  (3, [1, 0, 3, 4, 6]),
  (3, [1, 0, 3, 4, 7]),
  (3, [1, 0, 3, 5, 6]),
  (3, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (12, [0, 4, 5, 1, 6]),
  (12, [0, 4, 5, 1, 7]),
  (1, [0, 1, 4, 6, 7]),
  (1, [0, 1, 5, 6, 7]),
  (76, [2, 4, 5, 0, 3]),
  (3, [2, 0, 3, 4, 6]),
  (3, [2, 0, 3, 4, 7]),
  (3, [2, 0, 3, 5, 6]),
  (3, [2, 0, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (12, [0, 4, 5, 2, 6]),
  (12, [0, 4, 5, 2, 7]),
  (1, [0, 2, 4, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (1, [4, 5, 0, 3, 6]),
  (1, [4, 5, 0, 3, 7]),
  (0, [0, 3, 4, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (1, [4, 5, 0, 6, 7]),
  (76, [3, 4, 5, 1, 2]),
  (3, [3, 1, 2, 4, 6]),
  (3, [3, 1, 2, 4, 7]),
  (3, [3, 1, 2, 5, 6]),
  (3, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (1, [4, 5, 1, 2, 6]),
  (1, [4, 5, 1, 2, 7]),
  (0, [1, 2, 4, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (12, [1, 4, 5, 3, 6]),
  (12, [1, 4, 5, 3, 7]),
  (1, [1, 3, 4, 6, 7]),
  (1, [1, 3, 5, 6, 7]),
  (1, [4, 5, 1, 6, 7]),
  (12, [2, 4, 5, 3, 6]),
  (12, [2, 4, 5, 3, 7]),
  (1, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (1, [4, 5, 2, 6, 7]),
  (1, [4, 5, 3, 6, 7])
]
theorem tagsOK199_5 : checkFootprintTags host199 5 tags199_5 = true := by decide +kernel
theorem tagLabelsOK199_5 : checkTagLabels models5 tags199_5 = true := by decide +kernel

def tags199_6 : List (RootTag 8) := [
  (3296, [0, 3, 4, 5, 1, 2]),
  (30, [0, 3, 1, 2, 4, 6]),
  (30, [0, 3, 1, 2, 4, 7]),
  (30, [0, 3, 1, 2, 5, 6]),
  (30, [0, 3, 1, 2, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (76, [0, 4, 5, 1, 2, 6]),
  (76, [0, 4, 5, 1, 2, 7]),
  (3, [0, 1, 2, 4, 6, 7]),
  (3, [0, 1, 2, 5, 6, 7]),
  (76, [1, 4, 5, 0, 3, 6]),
  (76, [1, 4, 5, 0, 3, 7]),
  (3, [1, 0, 3, 4, 6, 7]),
  (3, [1, 0, 3, 5, 6, 7]),
  (12, [0, 4, 5, 1, 6, 7]),
  (76, [2, 4, 5, 0, 3, 6]),
  (76, [2, 4, 5, 0, 3, 7]),
  (3, [2, 0, 3, 4, 6, 7]),
  (3, [2, 0, 3, 5, 6, 7]),
  (12, [0, 4, 5, 2, 6, 7]),
  (1, [4, 5, 0, 3, 6, 7]),
  (76, [3, 4, 5, 1, 2, 6]),
  (76, [3, 4, 5, 1, 2, 7]),
  (3, [3, 1, 2, 4, 6, 7]),
  (3, [3, 1, 2, 5, 6, 7]),
  (1, [4, 5, 1, 2, 6, 7]),
  (12, [1, 4, 5, 3, 6, 7]),
  (12, [2, 4, 5, 3, 6, 7])
]
theorem tagsOK199_6 : checkFootprintTags host199 6 tags199_6 = true := by decide +kernel
theorem tagLabelsOK199_6 : checkTagLabels models6 tags199_6 = true := by decide +kernel

theorem valueTagged199_0 : bTagged0 host199 tags199_4 tags199_5 tags199_6 = -24044893617254400000000000 := by decide +kernel
theorem valueTagged199_1 : bTagged1 host199 tags199_4 tags199_5 tags199_6 = 1839400747008000000000000 := by decide +kernel
theorem valueTagged199_2 : bTagged2 host199 tags199_4 tags199_5 tags199_6 = 1250801302272000000000000 := by decide +kernel
theorem valueTagged199_3 : bTagged3 host199 tags199_4 tags199_5 tags199_6 = 0 := by decide +kernel
theorem valueTagged199_4 : bTagged4 host199 tags199_4 tags199_5 tags199_6 = 0 := by decide +kernel
theorem valueTagged199_5 : bTagged5 host199 tags199_4 tags199_5 tags199_6 = -13846452634268497013990400 := by decide +kernel
theorem valueTagged199_6 : bTagged6 host199 tags199_4 tags199_5 tags199_6 = -31760104813740587951539200 := by decide +kernel
theorem valueTagged199_7 : bTagged7 host199 tags199_4 tags199_5 tags199_6 = 0 := by decide +kernel
theorem valueTagged199_8 : bTagged8 host199 tags199_4 tags199_5 tags199_6 = 0 := by decide +kernel
theorem valueTagged199_9 : bTagged9 host199 tags199_4 tags199_5 tags199_6 = 0 := by decide +kernel
theorem valueTagged199_10 : bTagged10 host199 tags199_4 tags199_5 tags199_6 = 0 := by decide +kernel
theorem valueTagged199_11 : bTagged11 host199 tags199_4 tags199_5 tags199_6 = 0 := by decide +kernel
theorem valueTagged199_12 : bTagged12 host199 tags199_4 tags199_5 tags199_6 = 25472822658393310383744000 := by decide +kernel
theorem valueTagged199_13 : bTagged13 host199 tags199_4 tags199_5 tags199_6 = 0 := by decide +kernel
theorem valueTagged199_14 : bTagged14 host199 tags199_4 tags199_5 tags199_6 = 1225222736133777649075200 := by decide +kernel
theorem valueTagged199_15 : bTagged15 host199 tags199_4 tags199_5 tags199_6 = 26727821902985107172083200 := by decide +kernel
theorem valueTagged199_16 : bTagged16 host199 tags199_4 tags199_5 tags199_6 = 0 := by decide +kernel
theorem valueTagged199_17 : bTagged17 host199 tags199_4 tags199_5 tags199_6 = -1602346156721529358909440 := by decide +kernel
theorem valueTagged199_18 : bTagged18 host199 tags199_4 tags199_5 tags199_6 = 14679500575273637988787200 := by decide +kernel
theorem valueTagged199_19 : bTagged19 host199 tags199_4 tags199_5 tags199_6 = 0 := by decide +kernel
end Erdos23Certificate103R1H8Core
