import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags220_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (13, [1, 3, 7, 0]),
  (11, [0, 1, 4, 5]),
  (13, [0, 1, 6, 4]),
  (3, [0, 1, 4, 7]),
  (13, [0, 1, 6, 5]),
  (3, [0, 1, 5, 7]),
  (3, [1, 0, 6, 7]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (13, [2, 3, 7, 0]),
  (11, [0, 2, 4, 5]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (3, [0, 4, 5, 3]),
  (1, [0, 4, 3, 6]),
  (12, [0, 3, 7, 4]),
  (1, [0, 5, 3, 6]),
  (12, [0, 3, 7, 5]),
  (1, [3, 7, 0, 6]),
  (3, [0, 4, 5, 6]),
  (3, [0, 4, 5, 7]),
  (1, [0, 4, 6, 7]),
  (1, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (13, [1, 3, 2, 6]),
  (11, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (1, [1, 6, 2, 4]),
  (0, [1, 2, 4, 7]),
  (1, [1, 6, 2, 5]),
  (0, [1, 2, 5, 7]),
  (1, [1, 6, 2, 7]),
  (1, [1, 3, 4, 5]),
  (3, [1, 3, 6, 4]),
  (3, [3, 1, 7, 4]),
  (3, [1, 3, 6, 5]),
  (3, [3, 1, 7, 5]),
  (13, [1, 3, 7, 6]),
  (1, [1, 6, 4, 5]),
  (0, [1, 4, 5, 7]),
  (1, [1, 6, 4, 7]),
  (1, [1, 6, 5, 7]),
  (1, [2, 3, 4, 5]),
  (1, [2, 3, 4, 6]),
  (3, [3, 2, 7, 4]),
  (1, [2, 3, 5, 6]),
  (3, [3, 2, 7, 5]),
  (3, [3, 2, 7, 6]),
  (0, [2, 4, 5, 6]),
  (0, [2, 4, 5, 7]),
  (0, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (1, [3, 7, 4, 5]),
  (1, [3, 7, 4, 6]),
  (1, [3, 7, 5, 6]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK220_4 : checkFootprintTags host220 4 tags220_4 = true := by decide +kernel
theorem tagLabelsOK220_4 : checkTagLabels models4 tags220_4 = true := by decide +kernel

def tags220_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [1, 2, 0, 3, 6]),
  (94, [3, 0, 1, 2, 7]),
  (75, [0, 1, 2, 4, 5]),
  (77, [0, 1, 6, 2, 4]),
  (11, [0, 1, 2, 4, 7]),
  (77, [0, 1, 6, 2, 5]),
  (11, [0, 1, 2, 5, 7]),
  (13, [0, 1, 6, 2, 7]),
  (77, [0, 1, 3, 4, 5]),
  (77, [1, 0, 4, 3, 6]),
  (86, [0, 3, 1, 7, 4]),
  (77, [1, 0, 5, 3, 6]),
  (86, [0, 3, 1, 7, 5]),
  (77, [1, 3, 7, 0, 6]),
  (77, [0, 1, 6, 4, 5]),
  (11, [0, 1, 4, 5, 7]),
  (13, [0, 1, 6, 4, 7]),
  (13, [0, 1, 6, 5, 7]),
  (77, [0, 2, 3, 4, 5]),
  (13, [0, 2, 3, 4, 6]),
  (86, [0, 3, 2, 7, 4]),
  (13, [0, 2, 3, 5, 6]),
  (86, [0, 3, 2, 7, 5]),
  (13, [2, 3, 7, 0, 6]),
  (11, [0, 2, 4, 5, 6]),
  (11, [0, 2, 4, 5, 7]),
  (3, [0, 2, 4, 6, 7]),
  (3, [0, 2, 5, 6, 7]),
  (3, [0, 4, 5, 3, 6]),
  (76, [0, 3, 7, 4, 5]),
  (12, [0, 3, 7, 4, 6]),
  (12, [0, 3, 7, 5, 6]),
  (3, [0, 4, 5, 6, 7]),
  (3, [3, 1, 2, 4, 5]),
  (13, [1, 3, 2, 6, 4]),
  (11, [3, 1, 2, 7, 4]),
  (13, [1, 3, 2, 6, 5]),
  (11, [3, 1, 2, 7, 5]),
  (77, [3, 1, 6, 2, 7]),
  (1, [1, 6, 2, 4, 5]),
  (0, [1, 2, 4, 5, 7]),
  (1, [1, 6, 2, 4, 7]),
  (1, [1, 6, 2, 5, 7]),
  (3, [1, 3, 6, 4, 5]),
  (3, [3, 1, 7, 4, 5]),
  (13, [1, 3, 7, 6, 4]),
  (13, [1, 3, 7, 6, 5]),
  (1, [1, 6, 4, 5, 7]),
  (1, [2, 3, 4, 5, 6]),
  (3, [3, 2, 7, 4, 5]),
  (3, [3, 2, 7, 4, 6]),
  (3, [3, 2, 7, 5, 6]),
  (0, [2, 4, 5, 6, 7]),
  (1, [3, 7, 4, 5, 6])
]
theorem tagsOK220_5 : checkFootprintTags host220 5 tags220_5 = true := by decide +kernel
theorem tagLabelsOK220_5 : checkTagLabels models5 tags220_5 = true := by decide +kernel

def tags220_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (1197, [0, 1, 3, 2, 6, 4]),
  (1182, [0, 3, 1, 2, 7, 4]),
  (1197, [0, 1, 3, 2, 6, 5]),
  (1182, [0, 3, 1, 2, 7, 5]),
  (1197, [1, 3, 2, 0, 7, 6]),
  (1101, [0, 1, 6, 2, 4, 5]),
  (75, [0, 1, 2, 4, 5, 7]),
  (77, [0, 1, 6, 2, 4, 7]),
  (77, [0, 1, 6, 2, 5, 7]),
  (1109, [0, 1, 3, 6, 4, 5]),
  (1110, [0, 3, 1, 7, 4, 5]),
  (1187, [1, 0, 3, 7, 4, 6]),
  (1187, [1, 0, 3, 7, 5, 6]),
  (77, [0, 1, 6, 4, 5, 7]),
  (77, [0, 2, 3, 4, 5, 6]),
  (1110, [0, 3, 2, 7, 4, 5]),
  (86, [0, 3, 2, 7, 4, 6]),
  (86, [0, 3, 2, 7, 5, 6]),
  (11, [0, 2, 4, 5, 6, 7]),
  (76, [0, 3, 7, 4, 5, 6]),
  (13, [1, 3, 2, 6, 4, 5]),
  (11, [3, 1, 2, 7, 4, 5]),
  (77, [3, 1, 6, 2, 7, 4]),
  (77, [3, 1, 6, 2, 7, 5]),
  (1, [1, 6, 2, 4, 5, 7]),
  (13, [1, 3, 7, 6, 4, 5]),
  (3, [3, 2, 7, 4, 5, 6])
]
theorem tagsOK220_6 : checkFootprintTags host220 6 tags220_6 = true := by decide +kernel
theorem tagLabelsOK220_6 : checkTagLabels models6 tags220_6 = true := by decide +kernel

theorem valueTagged220_0 : bTagged0 host220 tags220_4 tags220_5 tags220_6 = -2990961113817600000000000 := by decide +kernel
theorem valueTagged220_1 : bTagged1 host220 tags220_4 tags220_5 tags220_6 = -92410085376000000000000 := by decide +kernel
theorem valueTagged220_2 : bTagged2 host220 tags220_4 tags220_5 tags220_6 = -86431197600000000000000 := by decide +kernel
theorem valueTagged220_3 : bTagged3 host220 tags220_4 tags220_5 tags220_6 = 0 := by decide +kernel
theorem valueTagged220_4 : bTagged4 host220 tags220_4 tags220_5 tags220_6 = 0 := by decide +kernel
theorem valueTagged220_5 : bTagged5 host220 tags220_4 tags220_5 tags220_6 = 663658005402552197155200 := by decide +kernel
theorem valueTagged220_6 : bTagged6 host220 tags220_4 tags220_5 tags220_6 = -2850269092674961921084800 := by decide +kernel
theorem valueTagged220_7 : bTagged7 host220 tags220_4 tags220_5 tags220_6 = 2854526738580531621302400 := by decide +kernel
theorem valueTagged220_8 : bTagged8 host220 tags220_4 tags220_5 tags220_6 = -2373927632960173077427200 := by decide +kernel
theorem valueTagged220_9 : bTagged9 host220 tags220_4 tags220_5 tags220_6 = 4812423451346667719980800 := by decide +kernel
theorem valueTagged220_10 : bTagged10 host220 tags220_4 tags220_5 tags220_6 = 0 := by decide +kernel
theorem valueTagged220_11 : bTagged11 host220 tags220_4 tags220_5 tags220_6 = -952731184898868045696000 := by decide +kernel
theorem valueTagged220_12 : bTagged12 host220 tags220_4 tags220_5 tags220_6 = 0 := by decide +kernel
theorem valueTagged220_13 : bTagged13 host220 tags220_4 tags220_5 tags220_6 = 0 := by decide +kernel
theorem valueTagged220_14 : bTagged14 host220 tags220_4 tags220_5 tags220_6 = -396486331357856294450400 := by decide +kernel
theorem valueTagged220_15 : bTagged15 host220 tags220_4 tags220_5 tags220_6 = 0 := by decide +kernel
theorem valueTagged220_16 : bTagged16 host220 tags220_4 tags220_5 tags220_6 = 2868457148759303224531200 := by decide +kernel
theorem valueTagged220_17 : bTagged17 host220 tags220_4 tags220_5 tags220_6 = -847919545970923604020800 := by decide +kernel
theorem valueTagged220_18 : bTagged18 host220 tags220_4 tags220_5 tags220_6 = -198450192974333688740160 := by decide +kernel
theorem valueTagged220_19 : bTagged19 host220 tags220_4 tags220_5 tags220_6 = -467712064995137734637760 := by decide +kernel
end Erdos23Certificate103R1H8Core
