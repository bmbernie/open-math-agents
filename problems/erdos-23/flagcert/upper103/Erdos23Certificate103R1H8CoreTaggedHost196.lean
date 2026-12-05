import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags196_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (13, [0, 1, 7, 2]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (11, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (3, [1, 0, 7, 4]),
  (30, [0, 5, 1, 6]),
  (11, [1, 0, 5, 7]),
  (30, [0, 7, 1, 6]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (3, [0, 2, 6, 3]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (30, [0, 5, 2, 6]),
  (3, [2, 0, 5, 7]),
  (13, [0, 6, 7, 2]),
  (1, [3, 4, 0, 5]),
  (12, [0, 3, 4, 6]),
  (1, [3, 4, 0, 7]),
  (3, [6, 0, 5, 3]),
  (0, [0, 3, 5, 7]),
  (3, [6, 0, 7, 3]),
  (3, [6, 0, 5, 4]),
  (0, [0, 4, 5, 7]),
  (3, [6, 0, 7, 4]),
  (11, [6, 0, 5, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (1, [1, 3, 2, 6]),
  (3, [1, 3, 7, 2]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (12, [1, 2, 4, 7]),
  (11, [5, 1, 2, 6]),
  (13, [1, 5, 2, 7]),
  (3, [7, 1, 6, 2]),
  (13, [1, 3, 4, 5]),
  (3, [3, 1, 4, 6]),
  (13, [1, 3, 4, 7]),
  (13, [1, 5, 6, 3]),
  (11, [1, 3, 5, 7]),
  (13, [1, 7, 6, 3]),
  (3, [5, 1, 6, 4]),
  (3, [1, 5, 7, 4]),
  (3, [7, 1, 6, 4]),
  (30, [1, 6, 5, 7]),
  (13, [2, 4, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (3, [5, 2, 6, 3]),
  (1, [2, 5, 3, 7]),
  (1, [6, 7, 2, 3]),
  (13, [2, 5, 6, 4]),
  (3, [2, 4, 5, 7]),
  (12, [2, 6, 7, 4]),
  (13, [5, 6, 7, 2]),
  (12, [3, 5, 6, 4]),
  (1, [3, 4, 5, 7]),
  (12, [3, 6, 7, 4]),
  (3, [6, 5, 7, 3]),
  (3, [6, 5, 7, 4])
]
theorem tagsOK196_4 : checkFootprintTags host196 4 tags196_4 = true := by decide +kernel
theorem tagLabelsOK196_4 : checkTagLabels models4 tags196_4 = true := by decide +kernel

def tags196_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (77, [0, 1, 3, 2, 6]),
  (77, [1, 0, 2, 3, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (86, [1, 2, 0, 4, 7]),
  (222, [0, 5, 1, 2, 6]),
  (94, [1, 2, 0, 5, 7]),
  (94, [0, 7, 1, 6, 2]),
  (77, [1, 3, 4, 0, 5]),
  (86, [0, 3, 1, 4, 6]),
  (77, [1, 3, 4, 0, 7]),
  (94, [1, 6, 0, 5, 3]),
  (75, [1, 0, 3, 5, 7]),
  (94, [1, 6, 0, 7, 3]),
  (30, [0, 5, 1, 6, 4]),
  (11, [1, 0, 5, 7, 4]),
  (30, [0, 7, 1, 6, 4]),
  (222, [1, 6, 0, 5, 7]),
  (77, [2, 4, 3, 0, 5]),
  (86, [0, 4, 2, 3, 6]),
  (13, [2, 4, 3, 0, 7]),
  (30, [0, 5, 2, 6, 3]),
  (3, [2, 0, 5, 3, 7]),
  (13, [0, 6, 7, 2, 3]),
  (94, [2, 6, 0, 5, 4]),
  (11, [2, 0, 4, 5, 7]),
  (86, [2, 6, 0, 7, 4]),
  (94, [6, 2, 0, 5, 7]),
  (76, [6, 3, 4, 0, 5]),
  (1, [3, 4, 0, 5, 7]),
  (76, [6, 3, 4, 0, 7]),
  (11, [6, 0, 5, 7, 3]),
  (11, [6, 0, 5, 7, 4]),
  (236, [1, 2, 4, 3, 5]),
  (13, [3, 4, 2, 1, 6]),
  (86, [1, 4, 3, 2, 7]),
  (77, [5, 1, 3, 2, 6]),
  (77, [1, 5, 2, 3, 7]),
  (13, [1, 7, 6, 3, 2]),
  (77, [5, 2, 4, 1, 6]),
  (86, [1, 2, 5, 4, 7]),
  (76, [7, 2, 4, 1, 6]),
  (94, [5, 7, 1, 6, 2]),
  (86, [3, 5, 1, 6, 4]),
  (77, [1, 3, 4, 5, 7]),
  (86, [3, 7, 1, 6, 4]),
  (94, [1, 6, 5, 7, 3]),
  (30, [1, 6, 5, 7, 4]),
  (86, [4, 5, 2, 6, 3]),
  (13, [2, 4, 3, 5, 7]),
  (76, [4, 6, 7, 2, 3]),
  (13, [5, 6, 7, 2, 3]),
  (86, [2, 6, 5, 7, 4]),
  (76, [6, 3, 4, 5, 7])
]
theorem tagsOK196_5 : checkFootprintTags host196 5 tags196_5 = true := by decide +kernel
theorem tagLabelsOK196_5 : checkTagLabels models5 tags196_5 = true := by decide +kernel

def tags196_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [0, 3, 4, 2, 1, 6]),
  (1260, [1, 2, 4, 3, 0, 7]),
  (3302, [0, 5, 1, 3, 2, 6]),
  (1118, [1, 2, 0, 5, 3, 7]),
  (1197, [0, 1, 7, 6, 3, 2]),
  (3302, [0, 5, 2, 4, 1, 6]),
  (1182, [1, 2, 0, 5, 4, 7]),
  (3298, [0, 7, 2, 4, 1, 6]),
  (3576, [0, 5, 7, 1, 6, 2]),
  (3298, [1, 6, 3, 4, 0, 5]),
  (1101, [1, 3, 4, 0, 5, 7]),
  (3298, [1, 6, 3, 4, 0, 7]),
  (1246, [1, 6, 0, 5, 7, 3]),
  (222, [1, 6, 0, 5, 7, 4]),
  (3298, [2, 6, 4, 3, 0, 5]),
  (77, [2, 4, 3, 0, 5, 7]),
  (1196, [4, 6, 0, 2, 7, 3]),
  (94, [6, 2, 0, 5, 7, 3]),
  (1182, [2, 6, 0, 5, 7, 4]),
  (1100, [6, 3, 4, 0, 5, 7]),
  (1260, [5, 3, 4, 2, 1, 6]),
  (1260, [1, 2, 4, 3, 5, 7]),
  (1196, [4, 7, 1, 3, 6, 2]),
  (1197, [1, 5, 6, 7, 2, 3]),
  (3298, [5, 7, 2, 4, 1, 6]),
  (3298, [1, 6, 3, 4, 5, 7]),
  (1196, [4, 6, 5, 2, 7, 3])
]
theorem tagsOK196_6 : checkFootprintTags host196 6 tags196_6 = true := by decide +kernel
theorem tagLabelsOK196_6 : checkTagLabels models6 tags196_6 = true := by decide +kernel

theorem valueTagged196_0 : bTagged0 host196 tags196_4 tags196_5 tags196_6 = 847030706150400000000000 := by decide +kernel
theorem valueTagged196_1 : bTagged1 host196 tags196_4 tags196_5 tags196_6 = 0 := by decide +kernel
theorem valueTagged196_2 : bTagged2 host196 tags196_4 tags196_5 tags196_6 = -834432369888000000000000 := by decide +kernel
theorem valueTagged196_3 : bTagged3 host196 tags196_4 tags196_5 tags196_6 = -923575041842391603211200 := by decide +kernel
theorem valueTagged196_4 : bTagged4 host196 tags196_4 tags196_5 tags196_6 = 0 := by decide +kernel
theorem valueTagged196_5 : bTagged5 host196 tags196_4 tags196_5 tags196_6 = 0 := by decide +kernel
theorem valueTagged196_6 : bTagged6 host196 tags196_4 tags196_5 tags196_6 = 4739138411460210265910400 := by decide +kernel
theorem valueTagged196_7 : bTagged7 host196 tags196_4 tags196_5 tags196_6 = -3552762124419592407984000 := by decide +kernel
theorem valueTagged196_8 : bTagged8 host196 tags196_4 tags196_5 tags196_6 = 318467675984188213094400 := by decide +kernel
theorem valueTagged196_9 : bTagged9 host196 tags196_4 tags196_5 tags196_6 = -1552128346731172081852800 := by decide +kernel
theorem valueTagged196_10 : bTagged10 host196 tags196_4 tags196_5 tags196_6 = 5222687513003556992726400 := by decide +kernel
theorem valueTagged196_11 : bTagged11 host196 tags196_4 tags196_5 tags196_6 = -3207696158979257837126400 := by decide +kernel
theorem valueTagged196_12 : bTagged12 host196 tags196_4 tags196_5 tags196_6 = -436497973521517588521600 := by decide +kernel
theorem valueTagged196_13 : bTagged13 host196 tags196_4 tags196_5 tags196_6 = -3963843551877600720960000 := by decide +kernel
theorem valueTagged196_14 : bTagged14 host196 tags196_4 tags196_5 tags196_6 = 3747788821258218089366400 := by decide +kernel
theorem valueTagged196_15 : bTagged15 host196 tags196_4 tags196_5 tags196_6 = -1401392124581760457833600 := by decide +kernel
theorem valueTagged196_16 : bTagged16 host196 tags196_4 tags196_5 tags196_6 = 0 := by decide +kernel
theorem valueTagged196_17 : bTagged17 host196 tags196_4 tags196_5 tags196_6 = -61178523540057802430400 := by decide +kernel
theorem valueTagged196_18 : bTagged18 host196 tags196_4 tags196_5 tags196_6 = 86878881055829933239680 := by decide +kernel
theorem valueTagged196_19 : bTagged19 host196 tags196_4 tags196_5 tags196_6 = 913317958629972997025280 := by decide +kernel
end Erdos23Certificate103R1H8Core
