import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags319_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (13, [0, 1, 5, 2]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (11, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (11, [1, 0, 5, 6]),
  (13, [1, 5, 7, 0]),
  (3, [1, 0, 6, 7]),
  (11, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (1, [0, 2, 5, 6]),
  (12, [0, 5, 7, 2]),
  (1, [0, 2, 6, 7]),
  (0, [0, 3, 4, 5]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (0, [0, 3, 5, 6]),
  (1, [5, 7, 0, 3]),
  (0, [0, 3, 6, 7]),
  (0, [0, 4, 5, 6]),
  (1, [5, 7, 0, 4]),
  (0, [0, 4, 6, 7]),
  (1, [5, 7, 0, 6]),
  (30, [1, 2, 3, 4]),
  (13, [1, 3, 2, 5]),
  (13, [1, 3, 2, 6]),
  (3, [3, 1, 2, 7]),
  (13, [1, 4, 2, 5]),
  (13, [1, 4, 2, 6]),
  (3, [4, 1, 2, 7]),
  (3, [1, 5, 6, 2]),
  (3, [5, 1, 7, 2]),
  (1, [1, 6, 2, 7]),
  (11, [1, 3, 4, 5]),
  (11, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (11, [1, 3, 5, 6]),
  (13, [1, 5, 7, 3]),
  (3, [1, 3, 6, 7]),
  (11, [1, 4, 5, 6]),
  (13, [1, 5, 7, 4]),
  (3, [1, 4, 6, 7]),
  (13, [1, 5, 7, 6]),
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
theorem tagsOK319_4 : checkFootprintTags host319 4 tags319_4 = true := by decide +kernel
theorem tagLabelsOK319_4 : checkTagLabels models4 tags319_4 = true := by decide +kernel

def tags319_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [1, 2, 0, 3, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [1, 2, 0, 4, 5]),
  (94, [1, 2, 0, 4, 6]),
  (30, [0, 4, 1, 2, 7]),
  (77, [1, 0, 2, 5, 6]),
  (86, [0, 5, 1, 7, 2]),
  (13, [0, 1, 6, 2, 7]),
  (75, [1, 0, 3, 4, 5]),
  (75, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (75, [1, 0, 3, 5, 6]),
  (77, [1, 5, 7, 0, 3]),
  (11, [1, 0, 3, 6, 7]),
  (75, [1, 0, 4, 5, 6]),
  (77, [1, 5, 7, 0, 4]),
  (11, [1, 0, 4, 6, 7]),
  (77, [1, 5, 7, 0, 6]),
  (11, [2, 0, 3, 4, 5]),
  (11, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (3, [2, 0, 3, 5, 6]),
  (76, [2, 5, 7, 0, 3]),
  (3, [2, 0, 3, 6, 7]),
  (3, [2, 0, 4, 5, 6]),
  (76, [2, 5, 7, 0, 4]),
  (3, [2, 0, 4, 6, 7]),
  (12, [0, 5, 7, 2, 6]),
  (0, [0, 3, 4, 5, 6]),
  (1, [5, 7, 0, 3, 4]),
  (0, [0, 3, 4, 6, 7]),
  (1, [5, 7, 0, 3, 6]),
  (1, [5, 7, 0, 4, 6]),
  (94, [1, 2, 3, 4, 5]),
  (94, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (77, [1, 3, 2, 5, 6]),
  (86, [3, 5, 1, 7, 2]),
  (13, [1, 3, 2, 6, 7]),
  (77, [1, 4, 2, 5, 6]),
  (86, [4, 5, 1, 7, 2]),
  (13, [1, 4, 2, 6, 7]),
  (13, [1, 5, 7, 6, 2]),
  (75, [1, 3, 4, 5, 6]),
  (77, [1, 5, 7, 3, 4]),
  (11, [1, 3, 4, 6, 7]),
  (77, [1, 5, 7, 3, 6]),
  (77, [1, 5, 7, 4, 6]),
  (3, [2, 3, 4, 5, 6]),
  (76, [2, 5, 7, 3, 4]),
  (3, [2, 3, 4, 6, 7]),
  (12, [2, 5, 7, 3, 6]),
  (12, [2, 5, 7, 4, 6]),
  (1, [5, 7, 3, 4, 6])
]
theorem tagsOK319_5 : checkFootprintTags host319 5 tags319_5 = true := by decide +kernel
theorem tagLabelsOK319_5 : checkTagLabels models5 tags319_5 = true := by decide +kernel

def tags319_6 : List (RootTag 8) := [
  (1246, [1, 2, 0, 3, 4, 5]),
  (1246, [1, 2, 0, 3, 4, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (1118, [1, 2, 0, 3, 5, 6]),
  (3298, [1, 2, 5, 7, 0, 3]),
  (94, [1, 2, 0, 3, 6, 7]),
  (1118, [1, 2, 0, 4, 5, 6]),
  (3298, [1, 2, 5, 7, 0, 4]),
  (94, [1, 2, 0, 4, 6, 7]),
  (1187, [1, 0, 5, 7, 2, 6]),
  (1099, [1, 0, 3, 4, 5, 6]),
  (1101, [1, 5, 7, 0, 3, 4]),
  (75, [1, 0, 3, 4, 6, 7]),
  (1101, [1, 5, 7, 0, 3, 6]),
  (1101, [1, 5, 7, 0, 4, 6]),
  (11, [2, 0, 3, 4, 5, 6]),
  (1100, [2, 5, 7, 0, 3, 4]),
  (11, [2, 0, 3, 4, 6, 7]),
  (76, [2, 5, 7, 0, 3, 6]),
  (76, [2, 5, 7, 0, 4, 6]),
  (1, [5, 7, 0, 3, 4, 6]),
  (1118, [1, 2, 3, 4, 5, 6]),
  (3298, [1, 2, 5, 7, 3, 4]),
  (94, [1, 2, 3, 4, 6, 7]),
  (1187, [1, 3, 5, 7, 2, 6]),
  (1187, [1, 4, 5, 7, 2, 6]),
  (1101, [1, 5, 7, 3, 4, 6]),
  (76, [2, 5, 7, 3, 4, 6])
]
theorem tagsOK319_6 : checkFootprintTags host319 6 tags319_6 = true := by decide +kernel
theorem tagLabelsOK319_6 : checkTagLabels models6 tags319_6 = true := by decide +kernel

theorem valueTagged319_0 : bTagged0 host319 tags319_4 tags319_5 tags319_6 = 5540417249932800000000000 := by decide +kernel
theorem valueTagged319_1 : bTagged1 host319 tags319_4 tags319_5 tags319_6 = 193621131264000000000000 := by decide +kernel
theorem valueTagged319_2 : bTagged2 host319 tags319_4 tags319_5 tags319_6 = 524495063232000000000000 := by decide +kernel
theorem valueTagged319_3 : bTagged3 host319 tags319_4 tags319_5 tags319_6 = 422348312182496660577120 := by decide +kernel
theorem valueTagged319_4 : bTagged4 host319 tags319_4 tags319_5 tags319_6 = 0 := by decide +kernel
theorem valueTagged319_5 : bTagged5 host319 tags319_4 tags319_5 tags319_6 = -2224022615633556655776000 := by decide +kernel
theorem valueTagged319_6 : bTagged6 host319 tags319_4 tags319_5 tags319_6 = -17463400570590986035843200 := by decide +kernel
theorem valueTagged319_7 : bTagged7 host319 tags319_4 tags319_5 tags319_6 = -1087059854428650794217600 := by decide +kernel
theorem valueTagged319_8 : bTagged8 host319 tags319_4 tags319_5 tags319_6 = 1206144583860533187974400 := by decide +kernel
theorem valueTagged319_9 : bTagged9 host319 tags319_4 tags319_5 tags319_6 = 20625653654050122280857600 := by decide +kernel
theorem valueTagged319_10 : bTagged10 host319 tags319_4 tags319_5 tags319_6 = -1753763565070206890726400 := by decide +kernel
theorem valueTagged319_11 : bTagged11 host319 tags319_4 tags319_5 tags319_6 = 0 := by decide +kernel
theorem valueTagged319_12 : bTagged12 host319 tags319_4 tags319_5 tags319_6 = -3794415643148833005004800 := by decide +kernel
theorem valueTagged319_13 : bTagged13 host319 tags319_4 tags319_5 tags319_6 = 0 := by decide +kernel
theorem valueTagged319_14 : bTagged14 host319 tags319_4 tags319_5 tags319_6 = -437553612833183513265600 := by decide +kernel
theorem valueTagged319_15 : bTagged15 host319 tags319_4 tags319_5 tags319_6 = 115303121853509762553600 := by decide +kernel
theorem valueTagged319_16 : bTagged16 host319 tags319_4 tags319_5 tags319_6 = -641282983027200000000000 := by decide +kernel
theorem valueTagged319_17 : bTagged17 host319 tags319_4 tags319_5 tags319_6 = 665036313439424160812160 := by decide +kernel
theorem valueTagged319_18 : bTagged18 host319 tags319_4 tags319_5 tags319_6 = -742210238530143556233120 := by decide +kernel
theorem valueTagged319_19 : bTagged19 host319 tags319_4 tags319_5 tags319_6 = -1207562769090840252181440 := by decide +kernel
end Erdos23Certificate103R1H8Core
