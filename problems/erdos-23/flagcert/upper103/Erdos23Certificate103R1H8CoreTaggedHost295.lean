import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags295_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (13, [0, 1, 7, 2]),
  (11, [1, 0, 3, 4]),
  (3, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (11, [1, 0, 3, 7]),
  (3, [1, 0, 4, 5]),
  (3, [1, 0, 4, 6]),
  (11, [1, 0, 4, 7]),
  (12, [0, 5, 6, 1]),
  (3, [1, 0, 7, 5]),
  (3, [1, 0, 7, 6]),
  (11, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (12, [0, 5, 6, 2]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (0, [0, 3, 4, 5]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (1, [5, 6, 0, 3]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (1, [5, 6, 0, 4]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (1, [5, 6, 0, 7]),
  (30, [1, 2, 3, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (13, [1, 3, 2, 7]),
  (3, [4, 1, 2, 5]),
  (3, [4, 1, 2, 6]),
  (13, [1, 4, 2, 7]),
  (1, [5, 6, 1, 2]),
  (1, [1, 7, 2, 5]),
  (1, [1, 7, 2, 6]),
  (3, [1, 3, 4, 5]),
  (3, [1, 3, 4, 6]),
  (11, [1, 3, 4, 7]),
  (12, [1, 5, 6, 3]),
  (3, [1, 3, 7, 5]),
  (3, [1, 3, 7, 6]),
  (12, [1, 5, 6, 4]),
  (3, [1, 4, 7, 5]),
  (3, [1, 4, 7, 6]),
  (12, [1, 5, 6, 7]),
  (3, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (12, [2, 5, 6, 3]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (12, [2, 5, 6, 4]),
  (1, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [5, 6, 2, 7]),
  (1, [5, 6, 3, 4]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (1, [5, 6, 3, 7]),
  (1, [5, 6, 4, 7])
]
theorem tagsOK295_4 : checkFootprintTags host295 4 tags295_4 = true := by decide +kernel
theorem tagLabelsOK295_4 : checkTagLabels models4 tags295_4 = true := by decide +kernel

def tags295_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (30, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (94, [1, 2, 0, 3, 7]),
  (30, [0, 4, 1, 2, 5]),
  (30, [0, 4, 1, 2, 6]),
  (94, [1, 2, 0, 4, 7]),
  (76, [0, 5, 6, 1, 2]),
  (13, [0, 1, 7, 2, 5]),
  (13, [0, 1, 7, 2, 6]),
  (11, [1, 0, 3, 4, 5]),
  (11, [1, 0, 3, 4, 6]),
  (75, [1, 0, 3, 4, 7]),
  (76, [1, 5, 6, 0, 3]),
  (11, [1, 0, 3, 7, 5]),
  (11, [1, 0, 3, 7, 6]),
  (76, [1, 5, 6, 0, 4]),
  (11, [1, 0, 4, 7, 5]),
  (11, [1, 0, 4, 7, 6]),
  (76, [1, 5, 6, 0, 7]),
  (11, [2, 0, 3, 4, 5]),
  (11, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (76, [2, 5, 6, 0, 3]),
  (3, [2, 0, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (76, [2, 5, 6, 0, 4]),
  (3, [2, 0, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (12, [0, 5, 6, 2, 7]),
  (1, [5, 6, 0, 3, 4]),
  (0, [0, 3, 4, 5, 7]),
  (0, [0, 3, 4, 6, 7]),
  (1, [5, 6, 0, 3, 7]),
  (1, [5, 6, 0, 4, 7]),
  (30, [1, 2, 3, 4, 5]),
  (30, [1, 2, 3, 4, 6]),
  (94, [1, 2, 3, 4, 7]),
  (76, [3, 5, 6, 1, 2]),
  (13, [1, 3, 2, 7, 5]),
  (13, [1, 3, 2, 7, 6]),
  (76, [4, 5, 6, 1, 2]),
  (13, [1, 4, 2, 7, 5]),
  (13, [1, 4, 2, 7, 6]),
  (12, [1, 5, 6, 7, 2]),
  (76, [1, 5, 6, 3, 4]),
  (11, [1, 3, 4, 7, 5]),
  (11, [1, 3, 4, 7, 6]),
  (76, [1, 5, 6, 3, 7]),
  (76, [1, 5, 6, 4, 7]),
  (76, [2, 5, 6, 3, 4]),
  (3, [2, 3, 4, 5, 7]),
  (3, [2, 3, 4, 6, 7]),
  (12, [2, 5, 6, 3, 7]),
  (12, [2, 5, 6, 4, 7]),
  (1, [5, 6, 3, 4, 7])
]
theorem tagsOK295_5 : checkFootprintTags host295 5 tags295_5 = true := by decide +kernel
theorem tagLabelsOK295_5 : checkTagLabels models5 tags295_5 = true := by decide +kernel

def tags295_6 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4, 5]),
  (222, [1, 2, 0, 3, 4, 6]),
  (1246, [1, 2, 0, 3, 4, 7]),
  (3296, [0, 3, 5, 6, 1, 2]),
  (94, [1, 2, 0, 3, 7, 5]),
  (94, [1, 2, 0, 3, 7, 6]),
  (3296, [0, 4, 5, 6, 1, 2]),
  (94, [1, 2, 0, 4, 7, 5]),
  (94, [1, 2, 0, 4, 7, 6]),
  (1185, [0, 1, 5, 6, 7, 2]),
  (1100, [1, 5, 6, 0, 3, 4]),
  (75, [1, 0, 3, 4, 7, 5]),
  (75, [1, 0, 3, 4, 7, 6]),
  (1100, [1, 5, 6, 0, 3, 7]),
  (1100, [1, 5, 6, 0, 4, 7]),
  (1100, [2, 5, 6, 0, 3, 4]),
  (11, [2, 0, 3, 4, 5, 7]),
  (11, [2, 0, 3, 4, 6, 7]),
  (76, [2, 5, 6, 0, 3, 7]),
  (76, [2, 5, 6, 0, 4, 7]),
  (1, [5, 6, 0, 3, 4, 7]),
  (3296, [1, 2, 5, 6, 3, 4]),
  (94, [1, 2, 3, 4, 7, 5]),
  (94, [1, 2, 3, 4, 7, 6]),
  (1185, [1, 3, 5, 6, 2, 7]),
  (1185, [1, 4, 5, 6, 2, 7]),
  (1100, [1, 5, 6, 3, 4, 7]),
  (76, [2, 5, 6, 3, 4, 7])
]
theorem tagsOK295_6 : checkFootprintTags host295 6 tags295_6 = true := by decide +kernel
theorem tagLabelsOK295_6 : checkTagLabels models6 tags295_6 = true := by decide +kernel

theorem valueTagged295_0 : bTagged0 host295 tags295_4 tags295_5 tags295_6 = -1601899852032000000000000 := by decide +kernel
theorem valueTagged295_1 : bTagged1 host295 tags295_4 tags295_5 tags295_6 = 655671558144000000000000 := by decide +kernel
theorem valueTagged295_2 : bTagged2 host295 tags295_4 tags295_5 tags295_6 = 112077607968000000000000 := by decide +kernel
theorem valueTagged295_3 : bTagged3 host295 tags295_4 tags295_5 tags295_6 = 612843748693805964906720 := by decide +kernel
theorem valueTagged295_4 : bTagged4 host295 tags295_4 tags295_5 tags295_6 = 0 := by decide +kernel
theorem valueTagged295_5 : bTagged5 host295 tags295_4 tags295_5 tags295_6 = -2824599195782094887654400 := by decide +kernel
theorem valueTagged295_6 : bTagged6 host295 tags295_4 tags295_5 tags295_6 = -29792381250802235885913600 := by decide +kernel
theorem valueTagged295_7 : bTagged7 host295 tags295_4 tags295_5 tags295_6 = -3705324055531465098470400 := by decide +kernel
theorem valueTagged295_8 : bTagged8 host295 tags295_4 tags295_5 tags295_6 = 0 := by decide +kernel
theorem valueTagged295_9 : bTagged9 host295 tags295_4 tags295_5 tags295_6 = 24675707303304668845113600 := by decide +kernel
theorem valueTagged295_10 : bTagged10 host295 tags295_4 tags295_5 tags295_6 = -5467423432075731791136000 := by decide +kernel
theorem valueTagged295_11 : bTagged11 host295 tags295_4 tags295_5 tags295_6 = 0 := by decide +kernel
theorem valueTagged295_12 : bTagged12 host295 tags295_4 tags295_5 tags295_6 = -8475411764340259677619200 := by decide +kernel
theorem valueTagged295_13 : bTagged13 host295 tags295_4 tags295_5 tags295_6 = 0 := by decide +kernel
theorem valueTagged295_14 : bTagged14 host295 tags295_4 tags295_5 tags295_6 = 454213969774080416769600 := by decide +kernel
theorem valueTagged295_15 : bTagged15 host295 tags295_4 tags295_5 tags295_6 = -2762456944512912221779200 := by decide +kernel
theorem valueTagged295_16 : bTagged16 host295 tags295_4 tags295_5 tags295_6 = 0 := by decide +kernel
theorem valueTagged295_17 : bTagged17 host295 tags295_4 tags295_5 tags295_6 = 0 := by decide +kernel
theorem valueTagged295_18 : bTagged18 host295 tags295_4 tags295_5 tags295_6 = -128794142530553971708800 := by decide +kernel
theorem valueTagged295_19 : bTagged19 host295 tags295_4 tags295_5 tags295_6 = -359512719262719235200960 := by decide +kernel
end Erdos23Certificate103R1H8Core
