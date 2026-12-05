import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags131_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (13, [0, 1, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [0, 1, 5, 4]),
  (1, [0, 1, 4, 6]),
  (1, [0, 1, 4, 7]),
  (13, [0, 5, 6, 1]),
  (13, [0, 5, 7, 1]),
  (1, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (1, [0, 2, 3, 6]),
  (1, [0, 2, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 5, 6, 2]),
  (13, [0, 5, 7, 2]),
  (1, [0, 2, 6, 7]),
  (12, [0, 3, 4, 5]),
  (1, [3, 4, 0, 6]),
  (1, [3, 4, 0, 7]),
  (3, [5, 0, 6, 3]),
  (3, [5, 0, 7, 3]),
  (0, [0, 3, 6, 7]),
  (3, [5, 0, 6, 4]),
  (3, [5, 0, 7, 4]),
  (0, [0, 4, 6, 7]),
  (11, [5, 0, 6, 7]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (1, [1, 3, 2, 6]),
  (1, [1, 3, 2, 7]),
  (1, [2, 4, 1, 5]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (1, [5, 6, 1, 2]),
  (1, [5, 7, 1, 2]),
  (0, [1, 2, 6, 7]),
  (3, [3, 1, 4, 5]),
  (3, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (12, [1, 5, 6, 3]),
  (12, [1, 5, 7, 3]),
  (1, [1, 3, 6, 7]),
  (1, [5, 6, 1, 4]),
  (1, [5, 7, 1, 4]),
  (0, [1, 4, 6, 7]),
  (3, [5, 6, 7, 1]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (1, [5, 6, 2, 3]),
  (1, [5, 7, 2, 3]),
  (0, [2, 3, 6, 7]),
  (12, [2, 5, 6, 4]),
  (12, [2, 5, 7, 4]),
  (1, [2, 4, 6, 7]),
  (3, [5, 6, 7, 2]),
  (12, [3, 5, 6, 4]),
  (12, [3, 5, 7, 4]),
  (1, [3, 4, 6, 7]),
  (3, [5, 6, 7, 3]),
  (3, [5, 6, 7, 4])
]
theorem tagsOK131_4 : checkFootprintTags host131 4 tags131_4 = true := by decide +kernel
theorem tagLabelsOK131_4 : checkTagLabels models4 tags131_4 = true := by decide +kernel

def tags131_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (13, [0, 1, 3, 2, 6]),
  (13, [0, 1, 3, 2, 7]),
  (77, [0, 2, 4, 1, 5]),
  (13, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (77, [0, 5, 6, 1, 2]),
  (77, [0, 5, 7, 1, 2]),
  (3, [0, 1, 2, 6, 7]),
  (86, [0, 3, 1, 4, 5]),
  (13, [1, 3, 4, 0, 6]),
  (13, [1, 3, 4, 0, 7]),
  (86, [1, 5, 0, 6, 3]),
  (86, [1, 5, 0, 7, 3]),
  (3, [1, 0, 3, 6, 7]),
  (13, [0, 5, 6, 1, 4]),
  (13, [0, 5, 7, 1, 4]),
  (1, [0, 1, 4, 6, 7]),
  (77, [5, 0, 1, 6, 7]),
  (86, [0, 4, 2, 3, 5]),
  (13, [2, 4, 3, 0, 6]),
  (13, [2, 4, 3, 0, 7]),
  (13, [0, 5, 6, 2, 3]),
  (13, [0, 5, 7, 2, 3]),
  (1, [0, 2, 3, 6, 7]),
  (86, [2, 5, 0, 6, 4]),
  (86, [2, 5, 0, 7, 4]),
  (3, [2, 0, 4, 6, 7]),
  (77, [5, 0, 2, 6, 7]),
  (76, [5, 3, 4, 0, 6]),
  (76, [5, 3, 4, 0, 7]),
  (1, [3, 4, 0, 6, 7]),
  (11, [5, 0, 6, 7, 3]),
  (11, [5, 0, 6, 7, 4]),
  (13, [3, 4, 2, 1, 5]),
  (13, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (12, [1, 5, 6, 3, 2]),
  (12, [1, 5, 7, 3, 2]),
  (1, [1, 3, 2, 6, 7]),
  (12, [2, 5, 6, 4, 1]),
  (12, [2, 5, 7, 4, 1]),
  (1, [2, 4, 1, 6, 7]),
  (3, [5, 6, 7, 1, 2]),
  (76, [3, 5, 6, 1, 4]),
  (76, [3, 5, 7, 1, 4]),
  (3, [3, 1, 4, 6, 7]),
  (76, [5, 1, 3, 6, 7]),
  (3, [5, 6, 7, 1, 4]),
  (76, [4, 5, 6, 2, 3]),
  (76, [4, 5, 7, 2, 3]),
  (3, [4, 2, 3, 6, 7]),
  (3, [5, 6, 7, 2, 3]),
  (76, [5, 2, 4, 6, 7]),
  (76, [5, 3, 4, 6, 7])
]
theorem tagsOK131_5 : checkFootprintTags host131 5 tags131_5 = true := by decide +kernel
theorem tagLabelsOK131_5 : checkTagLabels models5 tags131_5 = true := by decide +kernel

def tags131_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (236, [0, 3, 4, 2, 1, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (1187, [0, 1, 5, 6, 3, 2]),
  (1187, [0, 1, 5, 7, 3, 2]),
  (13, [0, 1, 3, 2, 6, 7]),
  (1187, [0, 2, 5, 6, 4, 1]),
  (1187, [0, 2, 5, 7, 4, 1]),
  (13, [0, 2, 4, 1, 6, 7]),
  (1109, [0, 5, 6, 7, 1, 2]),
  (1196, [3, 5, 0, 1, 6, 4]),
  (1196, [3, 5, 0, 1, 7, 4]),
  (13, [1, 3, 4, 0, 6, 7]),
  (1110, [5, 1, 0, 3, 6, 7]),
  (77, [5, 0, 1, 6, 7, 4]),
  (1196, [4, 5, 0, 2, 6, 3]),
  (1196, [4, 5, 0, 2, 7, 3]),
  (13, [2, 4, 3, 0, 6, 7]),
  (77, [5, 0, 2, 6, 7, 3]),
  (1110, [5, 2, 0, 4, 6, 7]),
  (1100, [5, 3, 4, 0, 6, 7]),
  (1185, [3, 4, 5, 6, 2, 1]),
  (1185, [3, 4, 5, 7, 2, 1]),
  (13, [3, 4, 2, 1, 6, 7]),
  (76, [5, 1, 3, 6, 7, 2]),
  (76, [5, 2, 4, 6, 7, 1]),
  (1108, [3, 5, 6, 7, 1, 4]),
  (1108, [4, 5, 6, 7, 2, 3])
]
theorem tagsOK131_6 : checkFootprintTags host131 6 tags131_6 = true := by decide +kernel
theorem tagLabelsOK131_6 : checkTagLabels models6 tags131_6 = true := by decide +kernel

theorem valueTagged131_0 : bTagged0 host131 tags131_4 tags131_5 tags131_6 = -9527469987686400000000000 := by decide +kernel
theorem valueTagged131_1 : bTagged1 host131 tags131_4 tags131_5 tags131_6 = 0 := by decide +kernel
theorem valueTagged131_2 : bTagged2 host131 tags131_4 tags131_5 tags131_6 = -386983590144000000000000 := by decide +kernel
theorem valueTagged131_3 : bTagged3 host131 tags131_4 tags131_5 tags131_6 = 0 := by decide +kernel
theorem valueTagged131_4 : bTagged4 host131 tags131_4 tags131_5 tags131_6 = 0 := by decide +kernel
theorem valueTagged131_5 : bTagged5 host131 tags131_4 tags131_5 tags131_6 = 0 := by decide +kernel
theorem valueTagged131_6 : bTagged6 host131 tags131_4 tags131_5 tags131_6 = -26381073659913411861484800 := by decide +kernel
theorem valueTagged131_7 : bTagged7 host131 tags131_4 tags131_5 tags131_6 = 0 := by decide +kernel
theorem valueTagged131_8 : bTagged8 host131 tags131_4 tags131_5 tags131_6 = 53504080563542796855964800 := by decide +kernel
theorem valueTagged131_9 : bTagged9 host131 tags131_4 tags131_5 tags131_6 = -19334471096713435499692800 := by decide +kernel
theorem valueTagged131_10 : bTagged10 host131 tags131_4 tags131_5 tags131_6 = -11138948550393705317606400 := by decide +kernel
theorem valueTagged131_11 : bTagged11 host131 tags131_4 tags131_5 tags131_6 = 9791250271152775001729280 := by decide +kernel
theorem valueTagged131_12 : bTagged12 host131 tags131_4 tags131_5 tags131_6 = 0 := by decide +kernel
theorem valueTagged131_13 : bTagged13 host131 tags131_4 tags131_5 tags131_6 = 0 := by decide +kernel
theorem valueTagged131_14 : bTagged14 host131 tags131_4 tags131_5 tags131_6 = 0 := by decide +kernel
theorem valueTagged131_15 : bTagged15 host131 tags131_4 tags131_5 tags131_6 = 342741870689208177139200 := by decide +kernel
theorem valueTagged131_16 : bTagged16 host131 tags131_4 tags131_5 tags131_6 = 3204516168177248180966400 := by decide +kernel
theorem valueTagged131_17 : bTagged17 host131 tags131_4 tags131_5 tags131_6 = 1258808394525947565797760 := by decide +kernel
theorem valueTagged131_18 : bTagged18 host131 tags131_4 tags131_5 tags131_6 = -159202261025080472715840 := by decide +kernel
theorem valueTagged131_19 : bTagged19 host131 tags131_4 tags131_5 tags131_6 = -1231512533037649816654080 := by decide +kernel
end Erdos23Certificate103R1H8Core
