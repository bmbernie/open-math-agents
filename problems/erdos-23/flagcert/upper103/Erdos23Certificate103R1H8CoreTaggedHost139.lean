import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags139_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (11, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (13, [0, 1, 3, 7]),
  (3, [0, 1, 5, 4]),
  (3, [1, 0, 6, 4]),
  (13, [0, 7, 4, 1]),
  (30, [0, 6, 1, 5]),
  (11, [0, 1, 5, 7]),
  (13, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (1, [0, 2, 3, 6]),
  (3, [0, 2, 7, 3]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (30, [0, 4, 2, 7]),
  (13, [0, 5, 6, 2]),
  (11, [0, 2, 5, 7]),
  (3, [0, 2, 7, 6]),
  (12, [0, 3, 4, 5]),
  (1, [3, 4, 0, 6]),
  (13, [4, 7, 0, 3]),
  (3, [5, 0, 6, 3]),
  (3, [0, 5, 7, 3]),
  (1, [0, 7, 3, 6]),
  (3, [5, 0, 6, 4]),
  (13, [0, 7, 4, 5]),
  (3, [7, 0, 4, 6]),
  (13, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (3, [1, 3, 6, 2]),
  (1, [1, 3, 2, 7]),
  (1, [2, 4, 1, 5]),
  (12, [1, 2, 4, 6]),
  (3, [4, 2, 7, 1]),
  (3, [6, 1, 5, 2]),
  (0, [1, 2, 5, 7]),
  (1, [1, 6, 2, 7]),
  (3, [3, 1, 4, 5]),
  (13, [1, 3, 4, 6]),
  (13, [3, 4, 7, 1]),
  (13, [1, 6, 5, 3]),
  (1, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (3, [6, 1, 5, 4]),
  (1, [4, 7, 1, 5]),
  (12, [1, 4, 7, 6]),
  (3, [6, 1, 5, 7]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (11, [4, 2, 3, 7]),
  (1, [5, 6, 2, 3]),
  (0, [2, 3, 5, 7]),
  (0, [2, 3, 6, 7]),
  (12, [2, 5, 6, 4]),
  (3, [4, 2, 7, 5]),
  (3, [4, 2, 7, 6]),
  (1, [5, 6, 2, 7]),
  (12, [3, 5, 6, 4]),
  (3, [4, 3, 7, 5]),
  (3, [4, 3, 7, 6]),
  (1, [5, 6, 3, 7]),
  (12, [4, 5, 6, 7])
]
theorem tagsOK139_4 : checkFootprintTags host139 4 tags139_4 = true := by decide +kernel
theorem tagLabelsOK139_4 : checkTagLabels models4 tags139_4 = true := by decide +kernel

def tags139_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (77, [1, 0, 2, 3, 6]),
  (77, [0, 1, 3, 2, 7]),
  (77, [0, 2, 4, 1, 5]),
  (86, [1, 2, 0, 4, 6]),
  (94, [0, 4, 2, 7, 1]),
  (94, [0, 6, 1, 5, 2]),
  (75, [0, 1, 2, 5, 7]),
  (77, [0, 1, 6, 2, 7]),
  (86, [0, 3, 1, 4, 5]),
  (77, [1, 3, 4, 0, 6]),
  (236, [0, 3, 4, 7, 1]),
  (94, [1, 5, 0, 6, 3]),
  (77, [0, 1, 3, 5, 7]),
  (77, [1, 0, 7, 3, 6]),
  (30, [0, 6, 1, 5, 4]),
  (77, [0, 7, 4, 1, 5]),
  (86, [1, 7, 0, 4, 6]),
  (94, [0, 6, 1, 5, 7]),
  (86, [0, 4, 2, 3, 5]),
  (13, [2, 4, 3, 0, 6]),
  (94, [4, 0, 2, 7, 3]),
  (13, [0, 5, 6, 2, 3]),
  (11, [0, 2, 5, 7, 3]),
  (3, [0, 2, 7, 3, 6]),
  (86, [2, 5, 0, 6, 4]),
  (94, [0, 4, 2, 7, 5]),
  (30, [0, 4, 2, 7, 6]),
  (77, [0, 5, 6, 2, 7]),
  (76, [5, 3, 4, 0, 6]),
  (86, [0, 4, 7, 3, 5]),
  (13, [4, 7, 0, 3, 6]),
  (13, [0, 5, 6, 7, 3]),
  (86, [5, 7, 0, 4, 6]),
  (13, [3, 4, 2, 1, 5]),
  (86, [1, 4, 3, 2, 6]),
  (77, [4, 3, 1, 2, 7]),
  (13, [1, 6, 5, 3, 2]),
  (1, [1, 3, 2, 5, 7]),
  (3, [1, 3, 6, 2, 7]),
  (76, [6, 2, 4, 1, 5]),
  (3, [4, 2, 7, 1, 5]),
  (76, [4, 1, 6, 2, 7]),
  (3, [6, 1, 5, 2, 7]),
  (86, [3, 6, 1, 5, 4]),
  (13, [3, 4, 7, 1, 5]),
  (86, [1, 4, 3, 7, 6]),
  (13, [1, 6, 5, 3, 7]),
  (76, [6, 4, 7, 1, 5]),
  (76, [4, 5, 6, 2, 3]),
  (11, [4, 2, 3, 7, 5]),
  (11, [4, 2, 3, 7, 6]),
  (1, [5, 6, 2, 3, 7]),
  (76, [4, 5, 6, 2, 7]),
  (76, [4, 5, 6, 3, 7])
]
theorem tagsOK139_5 : checkFootprintTags host139 5 tags139_5 = true := by decide +kernel
theorem tagLabelsOK139_5 : checkTagLabels models5 tags139_5 = true := by decide +kernel

def tags139_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (1260, [1, 2, 4, 3, 0, 6]),
  (3308, [0, 4, 3, 1, 2, 7]),
  (1197, [0, 1, 6, 5, 3, 2]),
  (1101, [0, 1, 3, 2, 5, 7]),
  (1109, [0, 1, 3, 6, 2, 7]),
  (3298, [0, 6, 2, 4, 1, 5]),
  (1118, [0, 4, 2, 7, 1, 5]),
  (3298, [0, 4, 1, 6, 2, 7]),
  (1118, [0, 6, 1, 5, 2, 7]),
  (3298, [1, 5, 3, 4, 0, 6]),
  (1260, [0, 3, 4, 7, 1, 5]),
  (1260, [1, 4, 7, 0, 3, 6]),
  (1197, [0, 1, 6, 5, 3, 7]),
  (3298, [0, 6, 7, 4, 1, 5]),
  (1196, [4, 5, 0, 2, 6, 3]),
  (1182, [0, 4, 2, 7, 3, 5]),
  (94, [4, 0, 2, 7, 3, 6]),
  (77, [0, 5, 6, 2, 7, 3]),
  (3298, [0, 4, 5, 6, 2, 7]),
  (1196, [4, 5, 0, 7, 6, 3]),
  (1196, [4, 6, 1, 3, 5, 2]),
  (77, [4, 3, 1, 2, 7, 5]),
  (1110, [4, 1, 3, 6, 2, 7]),
  (13, [1, 6, 5, 3, 2, 7]),
  (1108, [4, 6, 1, 5, 2, 7]),
  (1196, [4, 6, 1, 3, 5, 7]),
  (1100, [4, 5, 6, 2, 3, 7])
]
theorem tagsOK139_6 : checkFootprintTags host139 6 tags139_6 = true := by decide +kernel
theorem tagLabelsOK139_6 : checkTagLabels models6 tags139_6 = true := by decide +kernel

theorem valueTagged139_0 : bTagged0 host139 tags139_4 tags139_5 tags139_6 = -612445836326400000000000 := by decide +kernel
theorem valueTagged139_1 : bTagged1 host139 tags139_4 tags139_5 tags139_6 = 0 := by decide +kernel
theorem valueTagged139_2 : bTagged2 host139 tags139_4 tags139_5 tags139_6 = -645119811168000000000000 := by decide +kernel
theorem valueTagged139_3 : bTagged3 host139 tags139_4 tags139_5 tags139_6 = 0 := by decide +kernel
theorem valueTagged139_4 : bTagged4 host139 tags139_4 tags139_5 tags139_6 = 0 := by decide +kernel
theorem valueTagged139_5 : bTagged5 host139 tags139_4 tags139_5 tags139_6 = 0 := by decide +kernel
theorem valueTagged139_6 : bTagged6 host139 tags139_4 tags139_5 tags139_6 = -7760180724745702623580800 := by decide +kernel
theorem valueTagged139_7 : bTagged7 host139 tags139_4 tags139_5 tags139_6 = -888470384526526002710400 := by decide +kernel
theorem valueTagged139_8 : bTagged8 host139 tags139_4 tags139_5 tags139_6 = -5412956743542394892116800 := by decide +kernel
theorem valueTagged139_9 : bTagged9 host139 tags139_4 tags139_5 tags139_6 = -395887296106737313142400 := by decide +kernel
theorem valueTagged139_10 : bTagged10 host139 tags139_4 tags139_5 tags139_6 = -7343685833295267506995200 := by decide +kernel
theorem valueTagged139_11 : bTagged11 host139 tags139_4 tags139_5 tags139_6 = 14073493571520508080921600 := by decide +kernel
theorem valueTagged139_12 : bTagged12 host139 tags139_4 tags139_5 tags139_6 = 2376977101979869476835200 := by decide +kernel
theorem valueTagged139_13 : bTagged13 host139 tags139_4 tags139_5 tags139_6 = 6391596951154070434224000 := by decide +kernel
theorem valueTagged139_14 : bTagged14 host139 tags139_4 tags139_5 tags139_6 = 0 := by decide +kernel
theorem valueTagged139_15 : bTagged15 host139 tags139_4 tags139_5 tags139_6 = 2616527698728781682275200 := by decide +kernel
theorem valueTagged139_16 : bTagged16 host139 tags139_4 tags139_5 tags139_6 = -1152466265216358061344000 := by decide +kernel
theorem valueTagged139_17 : bTagged17 host139 tags139_4 tags139_5 tags139_6 = -1141412301829689310054080 := by decide +kernel
theorem valueTagged139_18 : bTagged18 host139 tags139_4 tags139_5 tags139_6 = 837307682741394536996160 := by decide +kernel
theorem valueTagged139_19 : bTagged19 host139 tags139_4 tags139_5 tags139_6 = -1001481915600127803144000 := by decide +kernel
end Erdos23Certificate103R1H8Core
