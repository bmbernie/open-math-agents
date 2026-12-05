import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags291_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (13, [0, 2, 6, 1]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (13, [1, 3, 7, 0]),
  (30, [0, 5, 1, 4]),
  (13, [0, 4, 6, 1]),
  (3, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (13, [2, 3, 7, 0]),
  (13, [0, 4, 5, 2]),
  (30, [0, 6, 2, 4]),
  (3, [0, 2, 4, 7]),
  (3, [2, 0, 6, 5]),
  (1, [0, 2, 5, 7]),
  (3, [2, 0, 6, 7]),
  (3, [4, 0, 5, 3]),
  (3, [4, 0, 6, 3]),
  (12, [0, 3, 7, 4]),
  (0, [0, 3, 5, 6]),
  (1, [3, 7, 0, 5]),
  (1, [3, 7, 0, 6]),
  (11, [4, 0, 5, 6]),
  (3, [4, 0, 5, 7]),
  (3, [4, 0, 6, 7]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (13, [2, 3, 1, 6]),
  (11, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (3, [6, 2, 4, 1]),
  (0, [1, 2, 4, 7]),
  (12, [1, 2, 6, 5]),
  (1, [1, 5, 2, 7]),
  (1, [2, 6, 1, 7]),
  (13, [1, 5, 4, 3]),
  (12, [1, 4, 6, 3]),
  (3, [3, 1, 7, 4]),
  (3, [1, 3, 5, 6]),
  (13, [1, 3, 7, 5]),
  (3, [3, 1, 7, 6]),
  (13, [4, 5, 1, 6]),
  (3, [5, 1, 4, 7]),
  (1, [4, 6, 1, 7]),
  (1, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (13, [2, 6, 4, 3]),
  (3, [3, 2, 7, 4]),
  (3, [2, 3, 6, 5]),
  (3, [3, 2, 7, 5]),
  (13, [2, 3, 7, 6]),
  (13, [4, 6, 2, 5]),
  (1, [4, 5, 2, 7]),
  (3, [6, 2, 4, 7]),
  (1, [2, 6, 5, 7]),
  (3, [4, 5, 6, 3]),
  (12, [3, 4, 5, 7]),
  (12, [3, 4, 6, 7]),
  (1, [3, 7, 5, 6]),
  (3, [4, 5, 6, 7])
]
theorem tagsOK291_4 : checkFootprintTags host291 4 tags291_4 = true := by decide +kernel
theorem tagLabelsOK291_4 : checkTagLabels models4 tags291_4 = true := by decide +kernel

def tags291_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [2, 1, 0, 3, 6]),
  (94, [3, 0, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (94, [0, 6, 2, 4, 1]),
  (11, [0, 1, 2, 4, 7]),
  (86, [1, 2, 0, 6, 5]),
  (13, [0, 1, 5, 2, 7]),
  (13, [0, 2, 6, 1, 7]),
  (94, [1, 4, 0, 5, 3]),
  (86, [1, 4, 0, 6, 3]),
  (86, [0, 3, 1, 7, 4]),
  (11, [1, 0, 3, 5, 6]),
  (77, [1, 3, 7, 0, 5]),
  (13, [1, 3, 7, 0, 6]),
  (94, [4, 1, 0, 5, 6]),
  (30, [0, 5, 1, 4, 7]),
  (13, [0, 4, 6, 1, 7]),
  (3, [1, 0, 5, 6, 7]),
  (86, [2, 4, 0, 5, 3]),
  (94, [2, 4, 0, 6, 3]),
  (86, [0, 3, 2, 7, 4]),
  (11, [2, 0, 3, 6, 5]),
  (13, [2, 3, 7, 0, 5]),
  (77, [2, 3, 7, 0, 6]),
  (94, [4, 2, 0, 6, 5]),
  (13, [0, 4, 5, 2, 7]),
  (30, [0, 6, 2, 4, 7]),
  (3, [2, 0, 6, 5, 7]),
  (11, [4, 0, 5, 6, 3]),
  (76, [4, 3, 7, 0, 5]),
  (76, [4, 3, 7, 0, 6]),
  (1, [3, 7, 0, 5, 6]),
  (11, [4, 0, 5, 6, 7]),
  (86, [3, 5, 1, 4, 2]),
  (86, [3, 6, 2, 4, 1]),
  (11, [3, 1, 2, 7, 4]),
  (86, [1, 2, 3, 6, 5]),
  (77, [3, 1, 5, 2, 7]),
  (77, [3, 2, 6, 1, 7]),
  (86, [5, 6, 4, 2, 1]),
  (3, [5, 1, 4, 2, 7]),
  (3, [6, 2, 4, 1, 7]),
  (12, [1, 2, 6, 5, 7]),
  (86, [1, 4, 5, 6, 3]),
  (86, [3, 5, 1, 4, 7]),
  (76, [3, 4, 6, 1, 7]),
  (13, [1, 3, 7, 5, 6]),
  (13, [4, 5, 1, 6, 7]),
  (86, [2, 4, 6, 5, 3]),
  (76, [3, 4, 5, 2, 7]),
  (86, [3, 6, 2, 4, 7]),
  (13, [2, 3, 7, 6, 5]),
  (13, [4, 6, 2, 5, 7]),
  (76, [4, 3, 7, 5, 6])
]
theorem tagsOK291_5 : checkFootprintTags host291 5 tags291_5 = true := by decide +kernel
theorem tagLabelsOK291_5 : checkTagLabels models5 tags291_5 = true := by decide +kernel

def tags291_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (3448, [0, 3, 6, 2, 4, 1]),
  (1182, [0, 3, 1, 2, 7, 4]),
  (1182, [1, 2, 0, 3, 6, 5]),
  (1197, [1, 3, 2, 0, 7, 5]),
  (1197, [2, 3, 1, 0, 7, 6]),
  (3448, [0, 5, 6, 4, 2, 1]),
  (94, [0, 5, 1, 4, 2, 7]),
  (94, [0, 6, 2, 4, 1, 7]),
  (86, [1, 2, 0, 6, 5, 7]),
  (1182, [1, 4, 0, 5, 6, 3]),
  (3298, [1, 4, 3, 7, 0, 5]),
  (1196, [3, 4, 0, 1, 6, 7]),
  (77, [1, 3, 7, 0, 5, 6]),
  (94, [4, 1, 0, 5, 6, 7]),
  (1182, [2, 4, 0, 6, 5, 3]),
  (1196, [3, 4, 0, 2, 5, 7]),
  (3298, [2, 4, 3, 7, 0, 6]),
  (77, [2, 3, 7, 0, 6, 5]),
  (94, [4, 2, 0, 6, 5, 7]),
  (1100, [4, 3, 7, 0, 5, 6]),
  (3440, [1, 2, 4, 6, 5, 3]),
  (1110, [3, 5, 1, 4, 2, 7]),
  (1110, [3, 6, 2, 4, 1, 7]),
  (1187, [3, 1, 2, 6, 5, 7]),
  (86, [5, 6, 4, 2, 1, 7]),
  (1196, [3, 4, 5, 1, 6, 7]),
  (1196, [3, 4, 6, 2, 5, 7])
]
theorem tagsOK291_6 : checkFootprintTags host291 6 tags291_6 = true := by decide +kernel
theorem tagLabelsOK291_6 : checkTagLabels models6 tags291_6 = true := by decide +kernel

theorem valueTagged291_0 : bTagged0 host291 tags291_4 tags291_5 tags291_6 = 2565940636800000000000000 := by decide +kernel
theorem valueTagged291_1 : bTagged1 host291 tags291_4 tags291_5 tags291_6 = 0 := by decide +kernel
theorem valueTagged291_2 : bTagged2 host291 tags291_4 tags291_5 tags291_6 = -337049042016000000000000 := by decide +kernel
theorem valueTagged291_3 : bTagged3 host291 tags291_4 tags291_5 tags291_6 = 0 := by decide +kernel
theorem valueTagged291_4 : bTagged4 host291 tags291_4 tags291_5 tags291_6 = 0 := by decide +kernel
theorem valueTagged291_5 : bTagged5 host291 tags291_4 tags291_5 tags291_6 = 0 := by decide +kernel
theorem valueTagged291_6 : bTagged6 host291 tags291_4 tags291_5 tags291_6 = -1719437896005909366297600 := by decide +kernel
theorem valueTagged291_7 : bTagged7 host291 tags291_4 tags291_5 tags291_6 = -7414499035641610597910400 := by decide +kernel
theorem valueTagged291_8 : bTagged8 host291 tags291_4 tags291_5 tags291_6 = 0 := by decide +kernel
theorem valueTagged291_9 : bTagged9 host291 tags291_4 tags291_5 tags291_6 = 2908427836381434192700800 := by decide +kernel
theorem valueTagged291_10 : bTagged10 host291 tags291_4 tags291_5 tags291_6 = 21235047869855666174572800 := by decide +kernel
theorem valueTagged291_11 : bTagged11 host291 tags291_4 tags291_5 tags291_6 = -2578623053598297480441600 := by decide +kernel
theorem valueTagged291_12 : bTagged12 host291 tags291_4 tags291_5 tags291_6 = 4471985875601964500697600 := by decide +kernel
theorem valueTagged291_13 : bTagged13 host291 tags291_4 tags291_5 tags291_6 = -10196549564363189755632000 := by decide +kernel
theorem valueTagged291_14 : bTagged14 host291 tags291_4 tags291_5 tags291_6 = -4952648927755159972588800 := by decide +kernel
theorem valueTagged291_15 : bTagged15 host291 tags291_4 tags291_5 tags291_6 = -478614193369981121145600 := by decide +kernel
theorem valueTagged291_16 : bTagged16 host291 tags291_4 tags291_5 tags291_6 = -2439554623949294286451200 := by decide +kernel
theorem valueTagged291_17 : bTagged17 host291 tags291_4 tags291_5 tags291_6 = -253466486649615341956800 := by decide +kernel
theorem valueTagged291_18 : bTagged18 host291 tags291_4 tags291_5 tags291_6 = -284854004795288564294400 := by decide +kernel
theorem valueTagged291_19 : bTagged19 host291 tags291_4 tags291_5 tags291_6 = -584435811129505011856320 := by decide +kernel
end Erdos23Certificate103R1H8Core
