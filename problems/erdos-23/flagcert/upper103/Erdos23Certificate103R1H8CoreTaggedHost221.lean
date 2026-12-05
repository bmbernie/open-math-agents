import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags221_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [0, 1, 4, 5]),
  (13, [0, 1, 6, 4]),
  (13, [0, 4, 7, 1]),
  (13, [0, 1, 6, 5]),
  (3, [0, 1, 5, 7]),
  (3, [1, 0, 6, 7]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (11, [0, 2, 4, 5]),
  (3, [0, 2, 4, 6]),
  (13, [0, 4, 7, 2]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (3, [0, 4, 5, 3]),
  (1, [0, 4, 3, 6]),
  (3, [4, 0, 7, 3]),
  (1, [0, 5, 3, 6]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (3, [0, 4, 5, 6]),
  (13, [0, 4, 7, 5]),
  (3, [4, 0, 7, 6]),
  (1, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (13, [1, 3, 2, 6]),
  (3, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (1, [1, 6, 2, 4]),
  (1, [4, 7, 1, 2]),
  (1, [1, 6, 2, 5]),
  (0, [1, 2, 5, 7]),
  (1, [1, 6, 2, 7]),
  (1, [1, 3, 4, 5]),
  (3, [1, 3, 6, 4]),
  (12, [1, 4, 7, 3]),
  (3, [1, 3, 6, 5]),
  (1, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (1, [1, 6, 4, 5]),
  (1, [4, 7, 1, 5]),
  (12, [1, 4, 7, 6]),
  (1, [1, 6, 5, 7]),
  (1, [2, 3, 4, 5]),
  (1, [2, 3, 4, 6]),
  (12, [2, 4, 7, 3]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (0, [2, 4, 5, 6]),
  (1, [4, 7, 2, 5]),
  (1, [4, 7, 2, 6]),
  (0, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (1, [4, 7, 3, 5]),
  (1, [4, 7, 3, 6]),
  (0, [3, 5, 6, 7]),
  (1, [4, 7, 5, 6])
]
theorem tagsOK221_4 : checkFootprintTags host221 4 tags221_4 = true := by decide +kernel
theorem tagLabelsOK221_4 : checkTagLabels models4 tags221_4 = true := by decide +kernel

def tags221_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [1, 2, 0, 3, 6]),
  (30, [0, 3, 1, 2, 7]),
  (75, [0, 1, 2, 4, 5]),
  (77, [0, 1, 6, 2, 4]),
  (77, [0, 4, 7, 1, 2]),
  (77, [0, 1, 6, 2, 5]),
  (11, [0, 1, 2, 5, 7]),
  (13, [0, 1, 6, 2, 7]),
  (77, [0, 1, 3, 4, 5]),
  (77, [1, 0, 4, 3, 6]),
  (86, [1, 4, 0, 7, 3]),
  (77, [1, 0, 5, 3, 6]),
  (13, [0, 1, 3, 5, 7]),
  (11, [1, 0, 3, 6, 7]),
  (77, [0, 1, 6, 4, 5]),
  (77, [0, 4, 7, 1, 5]),
  (86, [1, 4, 0, 7, 6]),
  (13, [0, 1, 6, 5, 7]),
  (77, [0, 2, 3, 4, 5]),
  (13, [0, 2, 3, 4, 6]),
  (86, [2, 4, 0, 7, 3]),
  (13, [0, 2, 3, 5, 6]),
  (13, [0, 2, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (11, [0, 2, 4, 5, 6]),
  (77, [0, 4, 7, 2, 5]),
  (13, [0, 4, 7, 2, 6]),
  (3, [0, 2, 5, 6, 7]),
  (3, [0, 4, 5, 3, 6]),
  (13, [0, 4, 7, 5, 3]),
  (3, [4, 0, 7, 3, 6]),
  (1, [0, 5, 3, 6, 7]),
  (13, [0, 4, 7, 5, 6]),
  (3, [3, 1, 2, 4, 5]),
  (13, [1, 3, 2, 6, 4]),
  (76, [3, 4, 7, 1, 2]),
  (13, [1, 3, 2, 6, 5]),
  (3, [3, 1, 2, 5, 7]),
  (13, [1, 3, 2, 6, 7]),
  (1, [1, 6, 2, 4, 5]),
  (1, [4, 7, 1, 2, 5]),
  (12, [1, 4, 7, 6, 2]),
  (1, [1, 6, 2, 5, 7]),
  (3, [1, 3, 6, 4, 5]),
  (12, [1, 4, 7, 3, 5]),
  (76, [1, 4, 7, 3, 6]),
  (3, [1, 3, 6, 5, 7]),
  (12, [1, 4, 7, 6, 5]),
  (1, [2, 3, 4, 5, 6]),
  (12, [2, 4, 7, 3, 5]),
  (12, [2, 4, 7, 3, 6]),
  (1, [2, 3, 5, 6, 7]),
  (1, [4, 7, 2, 5, 6]),
  (1, [4, 7, 3, 5, 6])
]
theorem tagsOK221_5 : checkFootprintTags host221 5 tags221_5 = true := by decide +kernel
theorem tagLabelsOK221_5 : checkTagLabels models5 tags221_5 = true := by decide +kernel

def tags221_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (1197, [0, 1, 3, 2, 6, 4]),
  (3298, [0, 3, 4, 7, 1, 2]),
  (1197, [0, 1, 3, 2, 6, 5]),
  (94, [0, 3, 1, 2, 5, 7]),
  (94, [1, 2, 0, 3, 6, 7]),
  (1101, [0, 1, 6, 2, 4, 5]),
  (1101, [0, 4, 7, 1, 2, 5]),
  (1187, [0, 1, 4, 7, 6, 2]),
  (77, [0, 1, 6, 2, 5, 7]),
  (1109, [0, 1, 3, 6, 4, 5]),
  (1187, [0, 1, 4, 7, 3, 5]),
  (1110, [1, 4, 0, 7, 3, 6]),
  (77, [1, 0, 5, 3, 6, 7]),
  (1187, [0, 1, 4, 7, 6, 5]),
  (77, [0, 2, 3, 4, 5, 6]),
  (1187, [0, 2, 4, 7, 3, 5]),
  (86, [2, 4, 0, 7, 3, 6]),
  (13, [0, 2, 3, 5, 6, 7]),
  (77, [0, 4, 7, 2, 5, 6]),
  (13, [0, 4, 7, 5, 3, 6]),
  (13, [1, 3, 2, 6, 4, 5]),
  (76, [3, 4, 7, 1, 2, 5]),
  (1185, [1, 3, 4, 7, 2, 6]),
  (13, [1, 3, 2, 6, 5, 7]),
  (12, [1, 4, 7, 6, 2, 5]),
  (76, [1, 4, 7, 3, 6, 5]),
  (12, [2, 4, 7, 3, 5, 6])
]
theorem tagsOK221_6 : checkFootprintTags host221 6 tags221_6 = true := by decide +kernel
theorem tagLabelsOK221_6 : checkTagLabels models6 tags221_6 = true := by decide +kernel

theorem valueTagged221_0 : bTagged0 host221 tags221_4 tags221_5 tags221_6 = -1619606766873600000000000 := by decide +kernel
theorem valueTagged221_1 : bTagged1 host221 tags221_4 tags221_5 tags221_6 = 0 := by decide +kernel
theorem valueTagged221_2 : bTagged2 host221 tags221_4 tags221_5 tags221_6 = 799611719232000000000000 := by decide +kernel
theorem valueTagged221_3 : bTagged3 host221 tags221_4 tags221_5 tags221_6 = 0 := by decide +kernel
theorem valueTagged221_4 : bTagged4 host221 tags221_4 tags221_5 tags221_6 = 0 := by decide +kernel
theorem valueTagged221_5 : bTagged5 host221 tags221_4 tags221_5 tags221_6 = 0 := by decide +kernel
theorem valueTagged221_6 : bTagged6 host221 tags221_4 tags221_5 tags221_6 = -11059084308297626823139200 := by decide +kernel
theorem valueTagged221_7 : bTagged7 host221 tags221_4 tags221_5 tags221_6 = 2392104160420814142777600 := by decide +kernel
theorem valueTagged221_8 : bTagged8 host221 tags221_4 tags221_5 tags221_6 = -2016169557498764065094400 := by decide +kernel
theorem valueTagged221_9 : bTagged9 host221 tags221_4 tags221_5 tags221_6 = 14694181777949446093896000 := by decide +kernel
theorem valueTagged221_10 : bTagged10 host221 tags221_4 tags221_5 tags221_6 = 0 := by decide +kernel
theorem valueTagged221_11 : bTagged11 host221 tags221_4 tags221_5 tags221_6 = 9549952369091630289561600 := by decide +kernel
theorem valueTagged221_12 : bTagged12 host221 tags221_4 tags221_5 tags221_6 = -1666834619363686534953600 := by decide +kernel
theorem valueTagged221_13 : bTagged13 host221 tags221_4 tags221_5 tags221_6 = 0 := by decide +kernel
theorem valueTagged221_14 : bTagged14 host221 tags221_4 tags221_5 tags221_6 = 0 := by decide +kernel
theorem valueTagged221_15 : bTagged15 host221 tags221_4 tags221_5 tags221_6 = -9456410255645450470089600 := by decide +kernel
theorem valueTagged221_16 : bTagged16 host221 tags221_4 tags221_5 tags221_6 = -41242433360594289177600 := by decide +kernel
theorem valueTagged221_17 : bTagged17 host221 tags221_4 tags221_5 tags221_6 = -880968380562190535084160 := by decide +kernel
theorem valueTagged221_18 : bTagged18 host221 tags221_4 tags221_5 tags221_6 = 346538716803396133423200 := by decide +kernel
theorem valueTagged221_19 : bTagged19 host221 tags221_4 tags221_5 tags221_6 = -1100313222861998661235200 := by decide +kernel
end Erdos23Certificate103R1H8Core
