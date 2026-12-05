import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags307_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (13, [0, 1, 4, 5]),
  (11, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (13, [0, 1, 6, 5]),
  (13, [0, 5, 7, 1]),
  (3, [1, 0, 6, 7]),
  (11, [2, 0, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [0, 2, 5, 6]),
  (13, [0, 5, 7, 2]),
  (1, [0, 2, 6, 7]),
  (1, [0, 5, 3, 4]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (1, [0, 5, 3, 6]),
  (3, [5, 0, 7, 3]),
  (0, [0, 3, 6, 7]),
  (1, [0, 5, 4, 6]),
  (3, [5, 0, 7, 4]),
  (0, [0, 4, 6, 7]),
  (3, [5, 0, 7, 6]),
  (30, [1, 2, 3, 4]),
  (3, [3, 1, 2, 5]),
  (13, [1, 3, 2, 6]),
  (3, [3, 1, 2, 7]),
  (3, [4, 1, 2, 5]),
  (13, [1, 4, 2, 6]),
  (3, [4, 1, 2, 7]),
  (1, [1, 6, 2, 5]),
  (1, [5, 7, 1, 2]),
  (1, [1, 6, 2, 7]),
  (3, [1, 3, 4, 5]),
  (11, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (3, [1, 3, 6, 5]),
  (12, [1, 5, 7, 3]),
  (3, [1, 3, 6, 7]),
  (3, [1, 4, 6, 5]),
  (12, [1, 5, 7, 4]),
  (3, [1, 4, 6, 7]),
  (12, [1, 5, 7, 6]),
  (3, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (12, [2, 5, 7, 3]),
  (1, [2, 3, 6, 7]),
  (1, [2, 4, 5, 6]),
  (12, [2, 5, 7, 4]),
  (1, [2, 4, 6, 7]),
  (1, [5, 7, 2, 6]),
  (0, [3, 4, 5, 6]),
  (1, [5, 7, 3, 4]),
  (0, [3, 4, 6, 7]),
  (1, [5, 7, 3, 6]),
  (1, [5, 7, 4, 6])
]
theorem tagsOK307_4 : checkFootprintTags host307 4 tags307_4 = true := by decide +kernel
theorem tagLabelsOK307_4 : checkTagLabels models4 tags307_4 = true := by decide +kernel

def tags307_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [1, 2, 0, 3, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [0, 4, 1, 2, 5]),
  (94, [1, 2, 0, 4, 6]),
  (30, [0, 4, 1, 2, 7]),
  (77, [0, 1, 6, 2, 5]),
  (77, [0, 5, 7, 1, 2]),
  (13, [0, 1, 6, 2, 7]),
  (77, [1, 0, 5, 3, 4]),
  (75, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (77, [1, 0, 5, 3, 6]),
  (86, [1, 5, 0, 7, 3]),
  (11, [1, 0, 3, 6, 7]),
  (77, [1, 0, 5, 4, 6]),
  (86, [1, 5, 0, 7, 4]),
  (11, [1, 0, 4, 6, 7]),
  (86, [1, 5, 0, 7, 6]),
  (77, [2, 0, 5, 3, 4]),
  (11, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (13, [0, 2, 3, 5, 6]),
  (86, [2, 5, 0, 7, 3]),
  (3, [2, 0, 3, 6, 7]),
  (13, [0, 2, 4, 5, 6]),
  (86, [2, 5, 0, 7, 4]),
  (3, [2, 0, 4, 6, 7]),
  (13, [0, 5, 7, 2, 6]),
  (1, [0, 5, 3, 4, 6]),
  (3, [5, 0, 7, 3, 4]),
  (0, [0, 3, 4, 6, 7]),
  (3, [5, 0, 7, 3, 6]),
  (3, [5, 0, 7, 4, 6]),
  (30, [1, 2, 3, 4, 5]),
  (94, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (13, [1, 3, 2, 6, 5]),
  (76, [3, 5, 7, 1, 2]),
  (13, [1, 3, 2, 6, 7]),
  (13, [1, 4, 2, 6, 5]),
  (76, [4, 5, 7, 1, 2]),
  (13, [1, 4, 2, 6, 7]),
  (12, [1, 5, 7, 6, 2]),
  (11, [1, 3, 4, 6, 5]),
  (76, [1, 5, 7, 3, 4]),
  (11, [1, 3, 4, 6, 7]),
  (76, [1, 5, 7, 3, 6]),
  (76, [1, 5, 7, 4, 6]),
  (3, [2, 3, 4, 5, 6]),
  (76, [2, 5, 7, 3, 4]),
  (3, [2, 3, 4, 6, 7]),
  (12, [2, 5, 7, 3, 6]),
  (12, [2, 5, 7, 4, 6]),
  (1, [5, 7, 3, 4, 6])
]
theorem tagsOK307_5 : checkFootprintTags host307 5 tags307_5 = true := by decide +kernel
theorem tagLabelsOK307_5 : checkTagLabels models5 tags307_5 = true := by decide +kernel

def tags307_6 : List (RootTag 8) := [
  (3302, [1, 2, 0, 5, 3, 4]),
  (1246, [1, 2, 0, 3, 4, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (1197, [0, 1, 3, 2, 6, 5]),
  (3298, [0, 3, 5, 7, 1, 2]),
  (94, [1, 2, 0, 3, 6, 7]),
  (1197, [0, 1, 4, 2, 6, 5]),
  (3298, [0, 4, 5, 7, 1, 2]),
  (94, [1, 2, 0, 4, 6, 7]),
  (1187, [0, 1, 5, 7, 6, 2]),
  (1101, [1, 0, 5, 3, 4, 6]),
  (1110, [1, 5, 0, 7, 3, 4]),
  (75, [1, 0, 3, 4, 6, 7]),
  (1110, [1, 5, 0, 7, 3, 6]),
  (1110, [1, 5, 0, 7, 4, 6]),
  (77, [2, 0, 5, 3, 4, 6]),
  (1110, [2, 5, 0, 7, 3, 4]),
  (11, [2, 0, 3, 4, 6, 7]),
  (86, [2, 5, 0, 7, 3, 6]),
  (86, [2, 5, 0, 7, 4, 6]),
  (3, [5, 0, 7, 3, 4, 6]),
  (94, [1, 2, 3, 4, 6, 5]),
  (3296, [1, 2, 5, 7, 3, 4]),
  (94, [1, 2, 3, 4, 6, 7]),
  (1185, [1, 3, 5, 7, 2, 6]),
  (1185, [1, 4, 5, 7, 2, 6]),
  (1100, [1, 5, 7, 3, 4, 6]),
  (76, [2, 5, 7, 3, 4, 6])
]
theorem tagsOK307_6 : checkFootprintTags host307 6 tags307_6 = true := by decide +kernel
theorem tagLabelsOK307_6 : checkTagLabels models6 tags307_6 = true := by decide +kernel

theorem valueTagged307_0 : bTagged0 host307 tags307_4 tags307_5 tags307_6 = 872075266560000000000000 := by decide +kernel
theorem valueTagged307_1 : bTagged1 host307 tags307_4 tags307_5 tags307_6 = 283830976512000000000000 := by decide +kernel
theorem valueTagged307_2 : bTagged2 host307 tags307_4 tags307_5 tags307_6 = 44860597824000000000000 := by decide +kernel
theorem valueTagged307_3 : bTagged3 host307 tags307_4 tags307_5 tags307_6 = 467524291789172091342240 := by decide +kernel
theorem valueTagged307_4 : bTagged4 host307 tags307_4 tags307_5 tags307_6 = 0 := by decide +kernel
theorem valueTagged307_5 : bTagged5 host307 tags307_4 tags307_5 tags307_6 = -1413298622174084500310400 := by decide +kernel
theorem valueTagged307_6 : bTagged6 host307 tags307_4 tags307_5 tags307_6 = -7547758977692656261468800 := by decide +kernel
theorem valueTagged307_7 : bTagged7 host307 tags307_4 tags307_5 tags307_6 = -1806503556830842710921600 := by decide +kernel
theorem valueTagged307_8 : bTagged8 host307 tags307_4 tags307_5 tags307_6 = 0 := by decide +kernel
theorem valueTagged307_9 : bTagged9 host307 tags307_4 tags307_5 tags307_6 = 12770673564441262569264000 := by decide +kernel
theorem valueTagged307_10 : bTagged10 host307 tags307_4 tags307_5 tags307_6 = -2999194568354309374310400 := by decide +kernel
theorem valueTagged307_11 : bTagged11 host307 tags307_4 tags307_5 tags307_6 = -3468424640668767668793600 := by decide +kernel
theorem valueTagged307_12 : bTagged12 host307 tags307_4 tags307_5 tags307_6 = -3006077085290487338294400 := by decide +kernel
theorem valueTagged307_13 : bTagged13 host307 tags307_4 tags307_5 tags307_6 = 0 := by decide +kernel
theorem valueTagged307_14 : bTagged14 host307 tags307_4 tags307_5 tags307_6 = 0 := by decide +kernel
theorem valueTagged307_15 : bTagged15 host307 tags307_4 tags307_5 tags307_6 = -776864972783891727043200 := by decide +kernel
theorem valueTagged307_16 : bTagged16 host307 tags307_4 tags307_5 tags307_6 = 4779269357396178520339200 := by decide +kernel
theorem valueTagged307_17 : bTagged17 host307 tags307_4 tags307_5 tags307_6 = -163794667587182656150080 := by decide +kernel
theorem valueTagged307_18 : bTagged18 host307 tags307_4 tags307_5 tags307_6 = 1452230676435277623568800 := by decide +kernel
theorem valueTagged307_19 : bTagged19 host307 tags307_4 tags307_5 tags307_6 = 453095407960955389075200 := by decide +kernel
end Erdos23Certificate103R1H8Core
