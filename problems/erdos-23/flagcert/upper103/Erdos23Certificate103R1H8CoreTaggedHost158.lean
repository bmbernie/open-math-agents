import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags158_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [1, 0, 6, 4]),
  (1, [0, 1, 4, 7]),
  (11, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (13, [1, 6, 7, 0]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (1, [0, 2, 3, 6]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [2, 0, 5, 6]),
  (3, [2, 0, 5, 7]),
  (12, [0, 6, 7, 2]),
  (1, [3, 4, 0, 5]),
  (1, [3, 4, 0, 6]),
  (1, [3, 4, 0, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (1, [6, 7, 0, 3]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (1, [6, 7, 0, 4]),
  (1, [6, 7, 0, 5]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (3, [1, 3, 6, 2]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (12, [1, 2, 4, 6]),
  (1, [2, 4, 1, 7]),
  (13, [1, 5, 2, 6]),
  (3, [5, 1, 2, 7]),
  (3, [6, 1, 7, 2]),
  (13, [1, 3, 4, 5]),
  (13, [1, 3, 4, 6]),
  (3, [3, 1, 4, 7]),
  (11, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (13, [1, 6, 7, 3]),
  (3, [1, 5, 6, 4]),
  (1, [1, 5, 4, 7]),
  (3, [6, 1, 7, 4]),
  (13, [1, 6, 7, 5]),
  (13, [2, 4, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (1, [2, 5, 3, 6]),
  (1, [2, 5, 3, 7]),
  (1, [6, 7, 2, 3]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (12, [2, 6, 7, 4]),
  (12, [2, 6, 7, 5]),
  (1, [3, 4, 5, 6]),
  (1, [3, 4, 5, 7]),
  (12, [3, 6, 7, 4]),
  (1, [6, 7, 3, 5]),
  (1, [6, 7, 4, 5])
]
theorem tagsOK158_4 : checkFootprintTags host158 4 tags158_4 = true := by decide +kernel
theorem tagLabelsOK158_4 : checkTagLabels models4 tags158_4 = true := by decide +kernel

def tags158_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (77, [1, 0, 2, 3, 6]),
  (13, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (86, [1, 2, 0, 4, 6]),
  (13, [0, 2, 4, 1, 7]),
  (94, [1, 2, 0, 5, 6]),
  (30, [0, 5, 1, 2, 7]),
  (86, [0, 6, 1, 7, 2]),
  (77, [1, 3, 4, 0, 5]),
  (77, [1, 3, 4, 0, 6]),
  (13, [1, 3, 4, 0, 7]),
  (75, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (77, [1, 6, 7, 0, 3]),
  (11, [1, 0, 5, 6, 4]),
  (3, [1, 0, 5, 4, 7]),
  (13, [1, 6, 7, 0, 4]),
  (77, [1, 6, 7, 0, 5]),
  (77, [2, 4, 3, 0, 5]),
  (13, [2, 4, 3, 0, 6]),
  (13, [2, 4, 3, 0, 7]),
  (3, [2, 0, 5, 3, 6]),
  (3, [2, 0, 5, 3, 7]),
  (12, [0, 6, 7, 2, 3]),
  (11, [2, 0, 4, 5, 6]),
  (11, [2, 0, 4, 5, 7]),
  (76, [2, 6, 7, 0, 4]),
  (76, [2, 6, 7, 0, 5]),
  (1, [3, 4, 0, 5, 6]),
  (1, [3, 4, 0, 5, 7]),
  (12, [3, 6, 7, 4, 0]),
  (1, [6, 7, 0, 3, 5]),
  (1, [6, 7, 0, 4, 5]),
  (236, [1, 2, 4, 3, 5]),
  (86, [1, 4, 3, 2, 6]),
  (13, [3, 4, 2, 1, 7]),
  (77, [1, 5, 2, 3, 6]),
  (13, [1, 5, 2, 3, 7]),
  (13, [1, 6, 7, 3, 2]),
  (86, [1, 2, 5, 4, 6]),
  (13, [2, 5, 1, 4, 7]),
  (76, [6, 2, 4, 1, 7]),
  (86, [5, 6, 1, 7, 2]),
  (77, [1, 3, 4, 5, 6]),
  (13, [1, 3, 4, 5, 7]),
  (86, [3, 6, 1, 7, 4]),
  (77, [1, 6, 7, 3, 5]),
  (13, [1, 6, 7, 5, 4]),
  (13, [2, 4, 3, 5, 6]),
  (13, [2, 4, 3, 5, 7]),
  (76, [4, 6, 7, 2, 3]),
  (12, [2, 6, 7, 5, 3]),
  (76, [2, 6, 7, 4, 5]),
  (12, [3, 6, 7, 4, 5])
]
theorem tagsOK158_5 : checkFootprintTags host158 5 tags158_5 = true := by decide +kernel
theorem tagLabelsOK158_5 : checkTagLabels models5 tags158_5 = true := by decide +kernel

def tags158_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [1, 2, 4, 3, 0, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (1118, [1, 2, 0, 5, 3, 6]),
  (94, [1, 2, 0, 5, 3, 7]),
  (1187, [1, 0, 6, 7, 2, 3]),
  (1182, [1, 2, 0, 5, 4, 6]),
  (94, [2, 1, 0, 5, 4, 7]),
  (1196, [2, 6, 1, 0, 7, 4]),
  (3298, [1, 2, 6, 7, 0, 5]),
  (1101, [1, 3, 4, 0, 5, 6]),
  (77, [1, 3, 4, 0, 5, 7]),
  (1187, [1, 3, 6, 7, 4, 0]),
  (1101, [1, 6, 7, 0, 3, 5]),
  (77, [1, 6, 7, 0, 5, 4]),
  (77, [2, 4, 3, 0, 5, 6]),
  (77, [2, 4, 3, 0, 5, 7]),
  (1185, [2, 4, 6, 7, 3, 0]),
  (76, [2, 6, 7, 0, 5, 3]),
  (1100, [2, 6, 7, 0, 4, 5]),
  (12, [3, 6, 7, 4, 0, 5]),
  (1260, [1, 2, 4, 3, 5, 6]),
  (236, [1, 2, 4, 3, 5, 7]),
  (1196, [4, 6, 1, 3, 7, 2]),
  (1187, [1, 5, 6, 7, 2, 3]),
  (1196, [2, 6, 1, 5, 7, 4]),
  (1187, [1, 3, 6, 7, 4, 5]),
  (1185, [2, 4, 6, 7, 3, 5])
]
theorem tagsOK158_6 : checkFootprintTags host158 6 tags158_6 = true := by decide +kernel
theorem tagLabelsOK158_6 : checkTagLabels models6 tags158_6 = true := by decide +kernel

theorem valueTagged158_0 : bTagged0 host158 tags158_4 tags158_5 tags158_6 = -1295598937075200000000000 := by decide +kernel
theorem valueTagged158_1 : bTagged1 host158 tags158_4 tags158_5 tags158_6 = 0 := by decide +kernel
theorem valueTagged158_2 : bTagged2 host158 tags158_4 tags158_5 tags158_6 = -390746642592000000000000 := by decide +kernel
theorem valueTagged158_3 : bTagged3 host158 tags158_4 tags158_5 tags158_6 = 0 := by decide +kernel
theorem valueTagged158_4 : bTagged4 host158 tags158_4 tags158_5 tags158_6 = 0 := by decide +kernel
theorem valueTagged158_5 : bTagged5 host158 tags158_4 tags158_5 tags158_6 = 0 := by decide +kernel
theorem valueTagged158_6 : bTagged6 host158 tags158_4 tags158_5 tags158_6 = -22404401929453847794675200 := by decide +kernel
theorem valueTagged158_7 : bTagged7 host158 tags158_4 tags158_5 tags158_6 = 3609210950173939909881600 := by decide +kernel
theorem valueTagged158_8 : bTagged8 host158 tags158_4 tags158_5 tags158_6 = 284906240056309521196800 := by decide +kernel
theorem valueTagged158_9 : bTagged9 host158 tags158_4 tags158_5 tags158_6 = -13799650164541765580476800 := by decide +kernel
theorem valueTagged158_10 : bTagged10 host158 tags158_4 tags158_5 tags158_6 = 2604199301567081523993600 := by decide +kernel
theorem valueTagged158_11 : bTagged11 host158 tags158_4 tags158_5 tags158_6 = 248509920216042615594240 := by decide +kernel
theorem valueTagged158_12 : bTagged12 host158 tags158_4 tags158_5 tags158_6 = 52055245346391349084800 := by decide +kernel
theorem valueTagged158_13 : bTagged13 host158 tags158_4 tags158_5 tags158_6 = 15232943379595851346492800 := by decide +kernel
theorem valueTagged158_14 : bTagged14 host158 tags158_4 tags158_5 tags158_6 = 0 := by decide +kernel
theorem valueTagged158_15 : bTagged15 host158 tags158_4 tags158_5 tags158_6 = 17271832133544339606940800 := by decide +kernel
theorem valueTagged158_16 : bTagged16 host158 tags158_4 tags158_5 tags158_6 = 0 := by decide +kernel
theorem valueTagged158_17 : bTagged17 host158 tags158_4 tags158_5 tags158_6 = -871242305813591341111680 := by decide +kernel
theorem valueTagged158_18 : bTagged18 host158 tags158_4 tags158_5 tags158_6 = 265338200342203880781600 := by decide +kernel
theorem valueTagged158_19 : bTagged19 host158 tags158_4 tags158_5 tags158_6 = -865581747440962855630080 := by decide +kernel
end Erdos23Certificate103R1H8Core
