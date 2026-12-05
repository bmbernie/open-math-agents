import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags324_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (13, [0, 1, 5, 2]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (3, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (13, [1, 5, 6, 0]),
  (3, [1, 0, 5, 7]),
  (12, [0, 6, 7, 1]),
  (11, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (12, [0, 5, 6, 2]),
  (1, [0, 2, 5, 7]),
  (12, [0, 6, 7, 2]),
  (0, [0, 3, 4, 5]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (1, [5, 6, 0, 3]),
  (0, [0, 3, 5, 7]),
  (1, [6, 7, 0, 3]),
  (1, [5, 6, 0, 4]),
  (0, [0, 4, 5, 7]),
  (1, [6, 7, 0, 4]),
  (3, [6, 5, 7, 0]),
  (30, [1, 2, 3, 4]),
  (13, [1, 3, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (13, [1, 4, 2, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (3, [5, 1, 6, 2]),
  (1, [1, 5, 2, 7]),
  (1, [6, 7, 1, 2]),
  (11, [1, 3, 4, 5]),
  (3, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (13, [1, 5, 6, 3]),
  (3, [1, 3, 5, 7]),
  (12, [1, 6, 7, 3]),
  (13, [1, 5, 6, 4]),
  (3, [1, 4, 5, 7]),
  (12, [1, 6, 7, 4]),
  (13, [5, 6, 7, 1]),
  (3, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (12, [2, 5, 6, 3]),
  (1, [2, 3, 5, 7]),
  (12, [2, 6, 7, 3]),
  (12, [2, 5, 6, 4]),
  (1, [2, 4, 5, 7]),
  (12, [2, 6, 7, 4]),
  (3, [6, 5, 7, 2]),
  (1, [5, 6, 3, 4]),
  (0, [3, 4, 5, 7]),
  (1, [6, 7, 3, 4]),
  (3, [6, 5, 7, 3]),
  (3, [6, 5, 7, 4])
]
theorem tagsOK324_4 : checkFootprintTags host324 4 tags324_4 = true := by decide +kernel
theorem tagLabelsOK324_4 : checkTagLabels models4 tags324_4 = true := by decide +kernel

def tags324_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [1, 2, 0, 3, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [1, 2, 0, 4, 5]),
  (30, [0, 4, 1, 2, 6]),
  (30, [0, 4, 1, 2, 7]),
  (86, [0, 5, 1, 6, 2]),
  (13, [0, 1, 5, 2, 7]),
  (76, [0, 6, 7, 1, 2]),
  (75, [1, 0, 3, 4, 5]),
  (11, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (77, [1, 5, 6, 0, 3]),
  (11, [1, 0, 3, 5, 7]),
  (76, [1, 6, 7, 0, 3]),
  (77, [1, 5, 6, 0, 4]),
  (11, [1, 0, 4, 5, 7]),
  (76, [1, 6, 7, 0, 4]),
  (86, [1, 6, 5, 7, 0]),
  (11, [2, 0, 3, 4, 5]),
  (11, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (76, [2, 5, 6, 0, 3]),
  (3, [2, 0, 3, 5, 7]),
  (76, [2, 6, 7, 0, 3]),
  (76, [2, 5, 6, 0, 4]),
  (3, [2, 0, 4, 5, 7]),
  (76, [2, 6, 7, 0, 4]),
  (76, [6, 0, 2, 5, 7]),
  (1, [5, 6, 0, 3, 4]),
  (0, [0, 3, 4, 5, 7]),
  (1, [6, 7, 0, 3, 4]),
  (3, [6, 5, 7, 0, 3]),
  (3, [6, 5, 7, 0, 4]),
  (94, [1, 2, 3, 4, 5]),
  (30, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (86, [3, 5, 1, 6, 2]),
  (13, [1, 3, 2, 5, 7]),
  (76, [3, 6, 7, 1, 2]),
  (86, [4, 5, 1, 6, 2]),
  (13, [1, 4, 2, 5, 7]),
  (76, [4, 6, 7, 1, 2]),
  (13, [5, 6, 7, 1, 2]),
  (77, [1, 5, 6, 3, 4]),
  (11, [1, 3, 4, 5, 7]),
  (76, [1, 6, 7, 3, 4]),
  (86, [1, 6, 5, 7, 3]),
  (86, [1, 6, 5, 7, 4]),
  (76, [2, 5, 6, 3, 4]),
  (3, [2, 3, 4, 5, 7]),
  (76, [2, 6, 7, 3, 4]),
  (76, [6, 2, 3, 5, 7]),
  (76, [6, 2, 4, 5, 7]),
  (3, [6, 5, 7, 3, 4])
]
theorem tagsOK324_5 : checkFootprintTags host324 5 tags324_5 = true := by decide +kernel
theorem tagLabelsOK324_5 : checkTagLabels models5 tags324_5 = true := by decide +kernel

def tags324_6 : List (RootTag 8) := [
  (1246, [1, 2, 0, 3, 4, 5]),
  (222, [1, 2, 0, 3, 4, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (3298, [1, 2, 5, 6, 0, 3]),
  (94, [1, 2, 0, 3, 5, 7]),
  (3296, [0, 3, 6, 7, 1, 2]),
  (3298, [1, 2, 5, 6, 0, 4]),
  (94, [1, 2, 0, 4, 5, 7]),
  (3296, [0, 4, 6, 7, 1, 2]),
  (1196, [0, 6, 5, 1, 7, 2]),
  (1101, [1, 5, 6, 0, 3, 4]),
  (75, [1, 0, 3, 4, 5, 7]),
  (1100, [1, 6, 7, 0, 3, 4]),
  (1110, [1, 6, 5, 7, 0, 3]),
  (1110, [1, 6, 5, 7, 0, 4]),
  (1100, [2, 5, 6, 0, 3, 4]),
  (11, [2, 0, 3, 4, 5, 7]),
  (1100, [2, 6, 7, 0, 3, 4]),
  (1108, [2, 6, 5, 7, 0, 3]),
  (1108, [2, 6, 5, 7, 0, 4]),
  (3, [6, 5, 7, 0, 3, 4]),
  (3298, [1, 2, 5, 6, 3, 4]),
  (94, [1, 2, 3, 4, 5, 7]),
  (3296, [1, 2, 6, 7, 3, 4]),
  (1196, [3, 6, 5, 1, 7, 2]),
  (1196, [4, 6, 5, 1, 7, 2]),
  (1110, [1, 6, 5, 7, 3, 4]),
  (1108, [2, 6, 5, 7, 3, 4])
]
theorem tagsOK324_6 : checkFootprintTags host324 6 tags324_6 = true := by decide +kernel
theorem tagLabelsOK324_6 : checkTagLabels models6 tags324_6 = true := by decide +kernel

theorem valueTagged324_0 : bTagged0 host324 tags324_4 tags324_5 tags324_6 = -1353668641574400000000000 := by decide +kernel
theorem valueTagged324_1 : bTagged1 host324 tags324_4 tags324_5 tags324_6 = 283830976512000000000000 := by decide +kernel
theorem valueTagged324_2 : bTagged2 host324 tags324_4 tags324_5 tags324_6 = -504531855648000000000000 := by decide +kernel
theorem valueTagged324_3 : bTagged3 host324 tags324_4 tags324_5 tags324_6 = -687747759466194035093280 := by decide +kernel
theorem valueTagged324_4 : bTagged4 host324 tags324_4 tags324_5 tags324_6 = 0 := by decide +kernel
theorem valueTagged324_5 : bTagged5 host324 tags324_4 tags324_5 tags324_6 = -1707282194251171153564800 := by decide +kernel
theorem valueTagged324_6 : bTagged6 host324 tags324_4 tags324_5 tags324_6 = 0 := by decide +kernel
theorem valueTagged324_7 : bTagged7 host324 tags324_4 tags324_5 tags324_6 = -5375932798988204871408000 := by decide +kernel
theorem valueTagged324_8 : bTagged8 host324 tags324_4 tags324_5 tags324_6 = -22904322790650843843604800 := by decide +kernel
theorem valueTagged324_9 : bTagged9 host324 tags324_4 tags324_5 tags324_6 = 0 := by decide +kernel
theorem valueTagged324_10 : bTagged10 host324 tags324_4 tags324_5 tags324_6 = 24206857806378469336185600 := by decide +kernel
theorem valueTagged324_11 : bTagged11 host324 tags324_4 tags324_5 tags324_6 = 0 := by decide +kernel
theorem valueTagged324_12 : bTagged12 host324 tags324_4 tags324_5 tags324_6 = -16157476838980164827376000 := by decide +kernel
theorem valueTagged324_13 : bTagged13 host324 tags324_4 tags324_5 tags324_6 = 0 := by decide +kernel
theorem valueTagged324_14 : bTagged14 host324 tags324_4 tags324_5 tags324_6 = 0 := by decide +kernel
theorem valueTagged324_15 : bTagged15 host324 tags324_4 tags324_5 tags324_6 = -1316945738041331264553600 := by decide +kernel
theorem valueTagged324_16 : bTagged16 host324 tags324_4 tags324_5 tags324_6 = -3828745916873952563174400 := by decide +kernel
theorem valueTagged324_17 : bTagged17 host324 tags324_4 tags324_5 tags324_6 = -351618772850628961581120 := by decide +kernel
theorem valueTagged324_18 : bTagged18 host324 tags324_4 tags324_5 tags324_6 = 951619717416671765141760 := by decide +kernel
theorem valueTagged324_19 : bTagged19 host324 tags324_4 tags324_5 tags324_6 = -480092448487827346814400 := by decide +kernel
end Erdos23Certificate103R1H8Core
