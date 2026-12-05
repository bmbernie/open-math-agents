import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags280_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (30, [0, 6, 1, 2]),
  (11, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (30, [0, 3, 1, 7]),
  (30, [0, 5, 1, 4]),
  (13, [0, 1, 6, 4]),
  (11, [0, 1, 4, 7]),
  (11, [1, 0, 5, 6]),
  (13, [0, 1, 5, 7]),
  (13, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (30, [0, 3, 2, 7]),
  (13, [0, 4, 5, 2]),
  (13, [0, 2, 6, 4]),
  (11, [0, 2, 4, 7]),
  (3, [2, 0, 6, 5]),
  (3, [0, 2, 7, 5]),
  (13, [0, 2, 6, 7]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (13, [0, 7, 3, 4]),
  (0, [0, 3, 5, 6]),
  (3, [7, 0, 3, 5]),
  (3, [7, 0, 3, 6]),
  (3, [4, 0, 5, 6]),
  (13, [0, 4, 5, 7]),
  (3, [0, 4, 7, 6]),
  (1, [0, 7, 5, 6]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (30, [1, 2, 3, 6]),
  (11, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (3, [6, 1, 2, 4]),
  (0, [1, 2, 4, 7]),
  (13, [1, 6, 2, 5]),
  (1, [1, 5, 2, 7]),
  (3, [6, 1, 2, 7]),
  (13, [1, 5, 4, 3]),
  (3, [1, 3, 6, 4]),
  (3, [3, 1, 7, 4]),
  (11, [1, 3, 5, 6]),
  (13, [1, 3, 7, 5]),
  (13, [1, 3, 7, 6]),
  (13, [1, 5, 4, 6]),
  (3, [5, 1, 4, 7]),
  (1, [1, 6, 4, 7]),
  (3, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (3, [2, 3, 6, 4]),
  (3, [3, 2, 7, 4]),
  (3, [2, 3, 6, 5]),
  (3, [3, 2, 7, 5]),
  (13, [2, 3, 7, 6]),
  (12, [2, 4, 5, 6]),
  (1, [4, 5, 2, 7]),
  (1, [2, 6, 4, 7]),
  (1, [2, 6, 5, 7]),
  (1, [4, 5, 3, 6]),
  (12, [3, 4, 5, 7]),
  (1, [3, 7, 4, 6]),
  (1, [3, 7, 5, 6]),
  (1, [4, 5, 6, 7])
]
theorem tagsOK280_4 : checkFootprintTags host280 4 tags280_4 = true := by decide +kernel
theorem tagLabelsOK280_4 : checkTagLabels models4 tags280_4 = true := by decide +kernel

def tags280_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (222, [1, 2, 0, 3, 6]),
  (222, [0, 3, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (94, [0, 6, 1, 2, 4]),
  (75, [0, 1, 2, 4, 7]),
  (94, [1, 2, 0, 6, 5]),
  (77, [0, 1, 5, 2, 7]),
  (94, [0, 6, 1, 2, 7]),
  (94, [1, 4, 0, 5, 3]),
  (77, [1, 0, 4, 3, 6]),
  (94, [0, 3, 1, 7, 4]),
  (75, [1, 0, 3, 5, 6]),
  (94, [1, 7, 0, 3, 5]),
  (94, [1, 7, 0, 3, 6]),
  (94, [1, 4, 0, 5, 6]),
  (94, [0, 5, 1, 4, 7]),
  (77, [0, 1, 6, 4, 7]),
  (77, [1, 0, 7, 5, 6]),
  (86, [2, 4, 0, 5, 3]),
  (77, [2, 0, 4, 3, 6]),
  (94, [0, 3, 2, 7, 4]),
  (11, [2, 0, 3, 6, 5]),
  (30, [0, 3, 2, 7, 5]),
  (94, [2, 7, 0, 3, 6]),
  (86, [2, 4, 0, 5, 6]),
  (77, [0, 4, 5, 2, 7]),
  (77, [0, 2, 6, 4, 7]),
  (13, [0, 2, 6, 7, 5]),
  (3, [4, 0, 5, 3, 6]),
  (86, [4, 7, 0, 3, 5]),
  (13, [0, 7, 3, 4, 6]),
  (3, [7, 0, 3, 5, 6]),
  (13, [0, 4, 5, 7, 6]),
  (86, [3, 5, 1, 4, 2]),
  (30, [1, 2, 3, 6, 4]),
  (11, [3, 1, 2, 7, 4]),
  (94, [1, 2, 3, 6, 5]),
  (77, [3, 1, 5, 2, 7]),
  (94, [3, 6, 1, 2, 7]),
  (86, [5, 6, 1, 2, 4]),
  (3, [5, 1, 4, 2, 7]),
  (3, [6, 1, 2, 4, 7]),
  (13, [1, 6, 2, 5, 7]),
  (77, [1, 5, 4, 3, 6]),
  (86, [3, 5, 1, 4, 7]),
  (13, [1, 3, 7, 6, 4]),
  (77, [1, 3, 7, 5, 6]),
  (13, [1, 5, 4, 6, 7]),
  (76, [2, 4, 5, 3, 6]),
  (76, [3, 4, 5, 2, 7]),
  (13, [2, 3, 7, 6, 4]),
  (13, [2, 3, 7, 6, 5]),
  (12, [2, 4, 5, 6, 7]),
  (12, [3, 4, 5, 7, 6])
]
theorem tagsOK280_5 : checkFootprintTags host280 5 tags280_5 = true := by decide +kernel
theorem tagLabelsOK280_5 : checkTagLabels models5 tags280_5 = true := by decide +kernel

def tags280_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (3302, [1, 2, 0, 4, 3, 6]),
  (1246, [0, 3, 1, 2, 7, 4]),
  (1246, [1, 2, 0, 3, 6, 5]),
  (3302, [0, 3, 1, 5, 2, 7]),
  (3576, [0, 3, 6, 1, 2, 7]),
  (3448, [0, 5, 6, 1, 2, 4]),
  (1118, [0, 5, 1, 4, 2, 7]),
  (1118, [0, 6, 1, 2, 4, 7]),
  (1197, [0, 1, 6, 2, 5, 7]),
  (1118, [1, 4, 0, 5, 3, 6]),
  (3448, [0, 3, 5, 1, 4, 7]),
  (1197, [0, 1, 3, 7, 6, 4]),
  (1118, [1, 7, 0, 3, 5, 6]),
  (1197, [0, 1, 5, 4, 6, 7]),
  (1110, [2, 4, 0, 5, 3, 6]),
  (3298, [0, 3, 4, 5, 2, 7]),
  (1197, [0, 2, 3, 7, 6, 4]),
  (94, [2, 7, 0, 3, 6, 5]),
  (1187, [0, 2, 4, 5, 6, 7]),
  (86, [4, 7, 0, 3, 5, 6]),
  (3298, [1, 2, 5, 4, 3, 6]),
  (1110, [3, 5, 1, 4, 2, 7]),
  (94, [3, 6, 1, 2, 7, 4]),
  (1197, [1, 3, 2, 6, 7, 5]),
  (86, [5, 6, 1, 2, 4, 7]),
  (1187, [1, 3, 5, 4, 7, 6]),
  (1185, [2, 3, 4, 5, 7, 6])
]
theorem tagsOK280_6 : checkFootprintTags host280 6 tags280_6 = true := by decide +kernel
theorem tagLabelsOK280_6 : checkTagLabels models6 tags280_6 = true := by decide +kernel

theorem valueTagged280_0 : bTagged0 host280 tags280_4 tags280_5 tags280_6 = 6115043353881600000000000 := by decide +kernel
theorem valueTagged280_1 : bTagged1 host280 tags280_4 tags280_5 tags280_6 = 0 := by decide +kernel
theorem valueTagged280_2 : bTagged2 host280 tags280_4 tags280_5 tags280_6 = 608345601792000000000000 := by decide +kernel
theorem valueTagged280_3 : bTagged3 host280 tags280_4 tags280_5 tags280_6 = 235139504621338160045760 := by decide +kernel
theorem valueTagged280_4 : bTagged4 host280 tags280_4 tags280_5 tags280_6 = 0 := by decide +kernel
theorem valueTagged280_5 : bTagged5 host280 tags280_4 tags280_5 tags280_6 = 0 := by decide +kernel
theorem valueTagged280_6 : bTagged6 host280 tags280_4 tags280_5 tags280_6 = 0 := by decide +kernel
theorem valueTagged280_7 : bTagged7 host280 tags280_4 tags280_5 tags280_6 = -4013154389940895509408000 := by decide +kernel
theorem valueTagged280_8 : bTagged8 host280 tags280_4 tags280_5 tags280_6 = 2089669092643322732448000 := by decide +kernel
theorem valueTagged280_9 : bTagged9 host280 tags280_4 tags280_5 tags280_6 = 5672085132137860675612800 := by decide +kernel
theorem valueTagged280_10 : bTagged10 host280 tags280_4 tags280_5 tags280_6 = 1554541180416000000000000 := by decide +kernel
theorem valueTagged280_11 : bTagged11 host280 tags280_4 tags280_5 tags280_6 = -6320755815452226211507200 := by decide +kernel
theorem valueTagged280_12 : bTagged12 host280 tags280_4 tags280_5 tags280_6 = -9953450896746517738099200 := by decide +kernel
theorem valueTagged280_13 : bTagged13 host280 tags280_4 tags280_5 tags280_6 = 0 := by decide +kernel
theorem valueTagged280_14 : bTagged14 host280 tags280_4 tags280_5 tags280_6 = 6590100603951213755558400 := by decide +kernel
theorem valueTagged280_15 : bTagged15 host280 tags280_4 tags280_5 tags280_6 = 0 := by decide +kernel
theorem valueTagged280_16 : bTagged16 host280 tags280_4 tags280_5 tags280_6 = -1498542122846158434086400 := by decide +kernel
theorem valueTagged280_17 : bTagged17 host280 tags280_4 tags280_5 tags280_6 = -204183772051189425513600 := by decide +kernel
theorem valueTagged280_18 : bTagged18 host280 tags280_4 tags280_5 tags280_6 = -768746994637955420288640 := by decide +kernel
theorem valueTagged280_19 : bTagged19 host280 tags280_4 tags280_5 tags280_6 = -164303206317884209424640 := by decide +kernel
end Erdos23Certificate103R1H8Core
