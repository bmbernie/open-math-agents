import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags346_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (11, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (30, [0, 3, 1, 6]),
  (13, [0, 1, 3, 7]),
  (11, [1, 0, 4, 5]),
  (13, [0, 1, 4, 6]),
  (30, [0, 4, 1, 7]),
  (13, [0, 1, 5, 6]),
  (13, [0, 1, 5, 7]),
  (11, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (11, [2, 0, 3, 5]),
  (30, [0, 3, 2, 6]),
  (13, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (30, [0, 4, 2, 7]),
  (13, [0, 2, 5, 6]),
  (13, [0, 2, 5, 7]),
  (11, [0, 2, 6, 7]),
  (0, [0, 3, 4, 5]),
  (3, [6, 0, 3, 4]),
  (3, [7, 0, 4, 3]),
  (3, [6, 0, 3, 5]),
  (1, [0, 7, 3, 5]),
  (13, [0, 6, 3, 7]),
  (1, [0, 6, 4, 5]),
  (3, [7, 0, 4, 5]),
  (13, [0, 7, 4, 6]),
  (3, [0, 6, 7, 5]),
  (30, [1, 2, 3, 4]),
  (30, [1, 2, 3, 5]),
  (11, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (30, [1, 2, 4, 5]),
  (3, [4, 1, 2, 6]),
  (11, [4, 1, 2, 7]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (11, [1, 3, 4, 5]),
  (13, [1, 3, 6, 4]),
  (13, [1, 4, 7, 3]),
  (13, [1, 3, 6, 5]),
  (3, [1, 3, 5, 7]),
  (3, [3, 1, 6, 7]),
  (3, [1, 4, 5, 6]),
  (13, [1, 4, 7, 5]),
  (3, [4, 1, 7, 6]),
  (1, [1, 5, 6, 7]),
  (11, [2, 3, 4, 5]),
  (13, [2, 3, 6, 4]),
  (13, [2, 4, 7, 3]),
  (13, [2, 3, 6, 5]),
  (3, [2, 3, 5, 7]),
  (3, [3, 2, 6, 7]),
  (3, [2, 4, 5, 6]),
  (13, [2, 4, 7, 5]),
  (3, [4, 2, 7, 6]),
  (1, [2, 5, 6, 7]),
  (1, [3, 6, 4, 5]),
  (1, [4, 7, 3, 5]),
  (12, [3, 4, 7, 6]),
  (1, [3, 6, 5, 7]),
  (1, [4, 7, 5, 6])
]
theorem tagsOK346_4 : checkFootprintTags host346 4 tags346_4 = true := by decide +kernel
theorem tagLabelsOK346_4 : checkTagLabels models4 tags346_4 = true := by decide +kernel

def tags346_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (222, [0, 3, 1, 2, 6]),
  (94, [0, 3, 1, 2, 7]),
  (222, [1, 2, 0, 4, 5]),
  (94, [0, 4, 1, 2, 6]),
  (222, [0, 4, 1, 2, 7]),
  (94, [0, 5, 1, 2, 6]),
  (94, [0, 5, 1, 2, 7]),
  (75, [0, 1, 2, 6, 7]),
  (75, [1, 0, 3, 4, 5]),
  (94, [1, 6, 0, 3, 4]),
  (94, [1, 7, 0, 4, 3]),
  (94, [1, 6, 0, 3, 5]),
  (77, [1, 0, 7, 3, 5]),
  (94, [0, 3, 1, 6, 7]),
  (77, [1, 0, 6, 4, 5]),
  (94, [1, 7, 0, 4, 5]),
  (94, [0, 4, 1, 7, 6]),
  (77, [0, 1, 5, 6, 7]),
  (75, [2, 0, 3, 4, 5]),
  (94, [2, 6, 0, 3, 4]),
  (94, [2, 7, 0, 4, 3]),
  (94, [2, 6, 0, 3, 5]),
  (77, [2, 0, 7, 3, 5]),
  (94, [0, 3, 2, 6, 7]),
  (77, [2, 0, 6, 4, 5]),
  (94, [2, 7, 0, 4, 5]),
  (94, [0, 4, 2, 7, 6]),
  (77, [0, 2, 5, 6, 7]),
  (3, [6, 0, 3, 4, 5]),
  (3, [7, 0, 4, 3, 5]),
  (86, [6, 7, 0, 4, 3]),
  (13, [0, 6, 3, 7, 5]),
  (13, [0, 7, 4, 6, 5]),
  (222, [1, 2, 3, 4, 5]),
  (94, [3, 4, 1, 2, 6]),
  (94, [4, 3, 1, 2, 7]),
  (94, [3, 5, 1, 2, 6]),
  (30, [1, 2, 3, 5, 7]),
  (11, [3, 1, 2, 6, 7]),
  (30, [1, 2, 4, 5, 6]),
  (94, [4, 5, 1, 2, 7]),
  (11, [4, 1, 2, 7, 6]),
  (3, [5, 1, 2, 6, 7]),
  (77, [1, 3, 6, 4, 5]),
  (77, [1, 4, 7, 3, 5]),
  (86, [3, 4, 1, 7, 6]),
  (13, [1, 3, 6, 5, 7]),
  (13, [1, 4, 7, 5, 6]),
  (77, [2, 3, 6, 4, 5]),
  (77, [2, 4, 7, 3, 5]),
  (86, [3, 4, 2, 7, 6]),
  (13, [2, 3, 6, 5, 7]),
  (13, [2, 4, 7, 5, 6]),
  (12, [3, 4, 7, 6, 5])
]
theorem tagsOK346_5 : checkFootprintTags host346 5 tags346_5 = true := by decide +kernel
theorem tagLabelsOK346_5 : checkTagLabels models5 tags346_5 = true := by decide +kernel

def tags346_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (3576, [0, 3, 4, 1, 2, 6]),
  (3576, [0, 4, 3, 1, 2, 7]),
  (3576, [0, 3, 5, 1, 2, 6]),
  (3302, [1, 2, 0, 7, 3, 5]),
  (1246, [0, 3, 1, 2, 6, 7]),
  (3302, [1, 2, 0, 6, 4, 5]),
  (3576, [0, 4, 5, 1, 2, 7]),
  (1246, [0, 4, 1, 2, 7, 6]),
  (1118, [0, 5, 1, 2, 6, 7]),
  (1118, [1, 6, 0, 3, 4, 5]),
  (1118, [1, 7, 0, 4, 3, 5]),
  (3448, [0, 3, 4, 1, 7, 6]),
  (1197, [0, 1, 3, 6, 5, 7]),
  (1197, [0, 1, 4, 7, 5, 6]),
  (1118, [2, 6, 0, 3, 4, 5]),
  (1118, [2, 7, 0, 4, 3, 5]),
  (3448, [0, 3, 4, 2, 7, 6]),
  (1197, [0, 2, 3, 6, 5, 7]),
  (1197, [0, 2, 4, 7, 5, 6]),
  (86, [6, 7, 0, 4, 3, 5]),
  (3302, [1, 2, 3, 6, 4, 5]),
  (3302, [1, 2, 4, 7, 3, 5]),
  (1182, [3, 4, 1, 2, 7, 6]),
  (94, [3, 5, 1, 2, 6, 7]),
  (94, [4, 5, 1, 2, 7, 6]),
  (1187, [1, 3, 4, 7, 6, 5]),
  (1187, [2, 3, 4, 7, 6, 5])
]
theorem tagsOK346_6 : checkFootprintTags host346 6 tags346_6 = true := by decide +kernel
theorem tagLabelsOK346_6 : checkTagLabels models6 tags346_6 = true := by decide +kernel

theorem valueTagged346_0 : bTagged0 host346 tags346_4 tags346_5 tags346_6 = 7121573780889600000000000 := by decide +kernel
theorem valueTagged346_1 : bTagged1 host346 tags346_4 tags346_5 tags346_6 = 0 := by decide +kernel
theorem valueTagged346_2 : bTagged2 host346 tags346_4 tags346_5 tags346_6 = 1398143989440000000000000 := by decide +kernel
theorem valueTagged346_3 : bTagged3 host346 tags346_4 tags346_5 tags346_6 = 87071471765251321326240 := by decide +kernel
theorem valueTagged346_4 : bTagged4 host346 tags346_4 tags346_5 tags346_6 = 0 := by decide +kernel
theorem valueTagged346_5 : bTagged5 host346 tags346_4 tags346_5 tags346_6 = 0 := by decide +kernel
theorem valueTagged346_6 : bTagged6 host346 tags346_4 tags346_5 tags346_6 = 0 := by decide +kernel
theorem valueTagged346_7 : bTagged7 host346 tags346_4 tags346_5 tags346_6 = 12527166173768644795200000 := by decide +kernel
theorem valueTagged346_8 : bTagged8 host346 tags346_4 tags346_5 tags346_6 = 1232872742035938278016000 := by decide +kernel
theorem valueTagged346_9 : bTagged9 host346 tags346_4 tags346_5 tags346_6 = 2629678208373637051622400 := by decide +kernel
theorem valueTagged346_10 : bTagged10 host346 tags346_4 tags346_5 tags346_6 = 1236254169024000000000000 := by decide +kernel
theorem valueTagged346_11 : bTagged11 host346 tags346_4 tags346_5 tags346_6 = -12863379556789503381388800 := by decide +kernel
theorem valueTagged346_12 : bTagged12 host346 tags346_4 tags346_5 tags346_6 = -8914711026005346724934400 := by decide +kernel
theorem valueTagged346_13 : bTagged13 host346 tags346_4 tags346_5 tags346_6 = 280665670752000000000000 := by decide +kernel
theorem valueTagged346_14 : bTagged14 host346 tags346_4 tags346_5 tags346_6 = -6812347787881657196544000 := by decide +kernel
theorem valueTagged346_15 : bTagged15 host346 tags346_4 tags346_5 tags346_6 = 0 := by decide +kernel
theorem valueTagged346_16 : bTagged16 host346 tags346_4 tags346_5 tags346_6 = 0 := by decide +kernel
theorem valueTagged346_17 : bTagged17 host346 tags346_4 tags346_5 tags346_6 = -948589299411143290483200 := by decide +kernel
theorem valueTagged346_18 : bTagged18 host346 tags346_4 tags346_5 tags346_6 = 2088552980751847967846880 := by decide +kernel
theorem valueTagged346_19 : bTagged19 host346 tags346_4 tags346_5 tags346_6 = 878820294507245320074240 := by decide +kernel
end Erdos23Certificate103R1H8Core
