import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags156_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (13, [1, 3, 7, 0]),
  (3, [1, 0, 5, 4]),
  (3, [1, 0, 6, 4]),
  (1, [0, 1, 4, 7]),
  (11, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [1, 0, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (1, [0, 2, 3, 6]),
  (12, [0, 3, 7, 2]),
  (11, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [2, 0, 5, 6]),
  (3, [2, 0, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (1, [3, 4, 0, 6]),
  (3, [3, 4, 7, 0]),
  (0, [0, 3, 5, 6]),
  (1, [3, 7, 0, 5]),
  (1, [3, 7, 0, 6]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (3, [1, 3, 6, 2]),
  (3, [3, 1, 7, 2]),
  (13, [2, 5, 1, 4]),
  (12, [1, 2, 4, 6]),
  (1, [2, 4, 1, 7]),
  (13, [1, 5, 2, 6]),
  (3, [5, 1, 2, 7]),
  (1, [1, 6, 2, 7]),
  (13, [1, 3, 4, 5]),
  (13, [1, 3, 4, 6]),
  (11, [3, 1, 4, 7]),
  (11, [1, 3, 5, 6]),
  (13, [1, 3, 7, 5]),
  (13, [1, 3, 7, 6]),
  (3, [1, 5, 6, 4]),
  (1, [1, 5, 4, 7]),
  (1, [1, 6, 4, 7]),
  (3, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (3, [4, 2, 3, 6]),
  (13, [3, 4, 2, 7]),
  (1, [2, 5, 3, 6]),
  (12, [2, 3, 7, 5]),
  (1, [3, 7, 2, 6]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [2, 5, 6, 7]),
  (1, [3, 4, 5, 6]),
  (3, [3, 4, 7, 5]),
  (3, [3, 4, 7, 6]),
  (1, [3, 7, 5, 6]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK156_4 : checkFootprintTags host156 4 tags156_4 = true := by decide +kernel
theorem tagLabelsOK156_4 : checkTagLabels models4 tags156_4 = true := by decide +kernel

def tags156_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (77, [1, 0, 2, 3, 6]),
  (86, [0, 3, 1, 7, 2]),
  (94, [2, 1, 0, 5, 4]),
  (86, [1, 2, 0, 4, 6]),
  (13, [0, 2, 4, 1, 7]),
  (94, [1, 2, 0, 5, 6]),
  (30, [0, 5, 1, 2, 7]),
  (13, [0, 1, 6, 2, 7]),
  (77, [1, 3, 4, 0, 5]),
  (77, [1, 3, 4, 0, 6]),
  (77, [3, 1, 0, 4, 7]),
  (75, [1, 0, 3, 5, 6]),
  (77, [1, 3, 7, 0, 5]),
  (77, [1, 3, 7, 0, 6]),
  (11, [1, 0, 5, 6, 4]),
  (3, [1, 0, 5, 4, 7]),
  (3, [1, 0, 6, 4, 7]),
  (11, [1, 0, 5, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (13, [2, 4, 3, 0, 6]),
  (86, [2, 3, 4, 7, 0]),
  (3, [2, 0, 5, 3, 6]),
  (76, [2, 3, 7, 0, 5]),
  (12, [0, 3, 7, 2, 6]),
  (11, [2, 0, 4, 5, 6]),
  (11, [2, 0, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (3, [2, 0, 5, 6, 7]),
  (1, [3, 4, 0, 5, 6]),
  (3, [3, 4, 7, 0, 5]),
  (3, [3, 4, 7, 0, 6]),
  (1, [3, 7, 0, 5, 6]),
  (0, [0, 4, 5, 6, 7]),
  (236, [1, 2, 4, 3, 5]),
  (86, [1, 4, 3, 2, 6]),
  (77, [3, 4, 2, 1, 7]),
  (77, [1, 5, 2, 3, 6]),
  (86, [3, 5, 1, 2, 7]),
  (13, [1, 3, 7, 6, 2]),
  (86, [1, 2, 5, 4, 6]),
  (13, [2, 5, 1, 4, 7]),
  (12, [1, 2, 4, 6, 7]),
  (13, [1, 5, 2, 6, 7]),
  (77, [1, 3, 4, 5, 6]),
  (77, [3, 1, 5, 4, 7]),
  (77, [3, 1, 6, 4, 7]),
  (77, [1, 3, 7, 5, 6]),
  (3, [1, 5, 6, 4, 7]),
  (13, [2, 4, 3, 5, 6]),
  (86, [2, 3, 4, 7, 5]),
  (13, [3, 4, 2, 7, 6]),
  (12, [2, 3, 7, 5, 6]),
  (3, [2, 4, 5, 6, 7]),
  (3, [3, 4, 7, 5, 6])
]
theorem tagsOK156_5 : checkFootprintTags host156 5 tags156_5 = true := by decide +kernel
theorem tagLabelsOK156_5 : checkTagLabels models5 tags156_5 = true := by decide +kernel

def tags156_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [1, 2, 4, 3, 0, 6]),
  (1260, [3, 0, 2, 4, 1, 7]),
  (1118, [1, 2, 0, 5, 3, 6]),
  (3298, [1, 2, 3, 7, 0, 5]),
  (1187, [1, 0, 3, 7, 2, 6]),
  (1182, [1, 2, 0, 5, 4, 6]),
  (94, [2, 1, 0, 5, 4, 7]),
  (86, [1, 2, 0, 4, 6, 7]),
  (94, [1, 2, 0, 5, 6, 7]),
  (1101, [1, 3, 4, 0, 5, 6]),
  (1109, [1, 3, 4, 7, 0, 5]),
  (1109, [1, 3, 4, 7, 0, 6]),
  (1101, [1, 3, 7, 0, 5, 6]),
  (11, [1, 0, 5, 6, 4, 7]),
  (77, [2, 4, 3, 0, 5, 6]),
  (1110, [2, 3, 4, 7, 0, 5]),
  (86, [2, 3, 4, 7, 0, 6]),
  (76, [2, 3, 7, 0, 5, 6]),
  (11, [2, 0, 4, 5, 6, 7]),
  (3, [3, 4, 7, 0, 5, 6]),
  (1260, [1, 2, 4, 3, 5, 6]),
  (1260, [3, 2, 5, 1, 4, 7]),
  (1187, [3, 1, 4, 2, 6, 7]),
  (1187, [1, 3, 5, 2, 7, 6]),
  (86, [1, 2, 5, 4, 6, 7]),
  (1109, [1, 3, 4, 7, 5, 6]),
  (86, [2, 3, 4, 7, 5, 6])
]
theorem tagsOK156_6 : checkFootprintTags host156 6 tags156_6 = true := by decide +kernel
theorem tagLabelsOK156_6 : checkTagLabels models6 tags156_6 = true := by decide +kernel

theorem valueTagged156_0 : bTagged0 host156 tags156_4 tags156_5 tags156_6 = -1443345865689600000000000 := by decide +kernel
theorem valueTagged156_1 : bTagged1 host156 tags156_4 tags156_5 tags156_6 = -90209845248000000000000 := by decide +kernel
theorem valueTagged156_2 : bTagged2 host156 tags156_4 tags156_5 tags156_6 = -15426286656000000000000 := by decide +kernel
theorem valueTagged156_3 : bTagged3 host156 tags156_4 tags156_5 tags156_6 = 0 := by decide +kernel
theorem valueTagged156_4 : bTagged4 host156 tags156_4 tags156_5 tags156_6 = 0 := by decide +kernel
theorem valueTagged156_5 : bTagged5 host156 tags156_4 tags156_5 tags156_6 = 2985264315419166815750400 := by decide +kernel
theorem valueTagged156_6 : bTagged6 host156 tags156_4 tags156_5 tags156_6 = -14902615255264674745968000 := by decide +kernel
theorem valueTagged156_7 : bTagged7 host156 tags156_4 tags156_5 tags156_6 = 3112637323438575442425600 := by decide +kernel
theorem valueTagged156_8 : bTagged8 host156 tags156_4 tags156_5 tags156_6 = 5722482769418420699025600 := by decide +kernel
theorem valueTagged156_9 : bTagged9 host156 tags156_4 tags156_5 tags156_6 = 1001843284696728307516800 := by decide +kernel
theorem valueTagged156_10 : bTagged10 host156 tags156_4 tags156_5 tags156_6 = 0 := by decide +kernel
theorem valueTagged156_11 : bTagged11 host156 tags156_4 tags156_5 tags156_6 = 4090589388713945395584000 := by decide +kernel
theorem valueTagged156_12 : bTagged12 host156 tags156_4 tags156_5 tags156_6 = -1853925926191304811609600 := by decide +kernel
theorem valueTagged156_13 : bTagged13 host156 tags156_4 tags156_5 tags156_6 = -1649933498221929565776000 := by decide +kernel
theorem valueTagged156_14 : bTagged14 host156 tags156_4 tags156_5 tags156_6 = 0 := by decide +kernel
theorem valueTagged156_15 : bTagged15 host156 tags156_4 tags156_5 tags156_6 = 0 := by decide +kernel
theorem valueTagged156_16 : bTagged16 host156 tags156_4 tags156_5 tags156_6 = 2076005944061617816742400 := by decide +kernel
theorem valueTagged156_17 : bTagged17 host156 tags156_4 tags156_5 tags156_6 = 1665379247601053224504320 := by decide +kernel
theorem valueTagged156_18 : bTagged18 host156 tags156_4 tags156_5 tags156_6 = 325138550834726724800160 := by decide +kernel
theorem valueTagged156_19 : bTagged19 host156 tags156_4 tags156_5 tags156_6 = -1082078979025145071010880 := by decide +kernel
end Erdos23Certificate103R1H8Core
