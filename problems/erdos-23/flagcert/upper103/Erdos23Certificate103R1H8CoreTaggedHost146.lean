import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags146_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (11, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (13, [0, 1, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (3, [0, 1, 7, 4]),
  (13, [0, 1, 5, 6]),
  (13, [0, 1, 5, 7]),
  (11, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (3, [0, 2, 6, 3]),
  (3, [0, 2, 7, 3]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (13, [0, 2, 4, 7]),
  (13, [0, 2, 5, 6]),
  (13, [0, 2, 5, 7]),
  (11, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (12, [0, 3, 4, 6]),
  (12, [0, 3, 4, 7]),
  (1, [0, 6, 3, 5]),
  (1, [0, 7, 3, 5]),
  (3, [0, 6, 7, 3]),
  (1, [0, 6, 4, 5]),
  (1, [0, 7, 4, 5]),
  (3, [0, 6, 7, 4]),
  (3, [0, 6, 7, 5]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (1, [1, 3, 2, 6]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (13, [1, 3, 4, 5]),
  (3, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (1, [1, 5, 4, 6]),
  (1, [1, 5, 4, 7]),
  (0, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (1, [2, 5, 3, 6]),
  (1, [2, 5, 3, 7]),
  (0, [2, 3, 6, 7]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [2, 5, 6, 7]),
  (1, [3, 4, 5, 6]),
  (1, [3, 4, 5, 7]),
  (1, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK146_4 : checkFootprintTags host146 4 tags146_4 = true := by decide +kernel
theorem tagLabelsOK146_4 : checkTagLabels models4 tags146_4 = true := by decide +kernel

def tags146_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (77, [0, 1, 3, 2, 6]),
  (77, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (77, [0, 2, 4, 1, 7]),
  (94, [0, 5, 1, 2, 6]),
  (94, [0, 5, 1, 2, 7]),
  (75, [0, 1, 2, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (86, [0, 3, 1, 4, 6]),
  (86, [0, 3, 1, 4, 7]),
  (77, [1, 0, 6, 3, 5]),
  (77, [1, 0, 7, 3, 5]),
  (77, [0, 1, 3, 6, 7]),
  (13, [0, 1, 5, 6, 4]),
  (13, [0, 1, 5, 7, 4]),
  (11, [0, 1, 6, 7, 4]),
  (77, [0, 1, 5, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (86, [0, 4, 2, 3, 6]),
  (86, [0, 4, 2, 3, 7]),
  (13, [0, 2, 5, 6, 3]),
  (13, [0, 2, 5, 7, 3]),
  (11, [0, 2, 6, 7, 3]),
  (77, [2, 0, 6, 4, 5]),
  (77, [2, 0, 7, 4, 5]),
  (77, [0, 2, 4, 6, 7]),
  (77, [0, 2, 5, 6, 7]),
  (12, [0, 3, 4, 6, 5]),
  (12, [0, 3, 4, 7, 5]),
  (76, [0, 3, 4, 6, 7]),
  (3, [0, 6, 7, 3, 5]),
  (3, [0, 6, 7, 4, 5]),
  (236, [1, 2, 4, 3, 5]),
  (13, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (13, [1, 5, 2, 3, 6]),
  (13, [1, 5, 2, 3, 7]),
  (1, [1, 3, 2, 6, 7]),
  (13, [2, 5, 1, 4, 6]),
  (13, [2, 5, 1, 4, 7]),
  (1, [2, 4, 1, 6, 7]),
  (3, [5, 1, 2, 6, 7]),
  (13, [1, 3, 4, 5, 6]),
  (13, [1, 3, 4, 5, 7]),
  (3, [3, 1, 4, 6, 7]),
  (3, [1, 3, 5, 6, 7]),
  (1, [1, 5, 4, 6, 7]),
  (13, [2, 4, 3, 5, 6]),
  (13, [2, 4, 3, 5, 7]),
  (3, [4, 2, 3, 6, 7]),
  (1, [2, 5, 3, 6, 7]),
  (3, [2, 4, 5, 6, 7]),
  (1, [3, 4, 5, 6, 7])
]
theorem tagsOK146_5 : checkFootprintTags host146 5 tags146_5 = true := by decide +kernel
theorem tagLabelsOK146_5 : checkTagLabels models5 tags146_5 = true := by decide +kernel

def tags146_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [0, 3, 4, 2, 1, 6]),
  (1260, [0, 3, 4, 2, 1, 7]),
  (1197, [0, 1, 5, 2, 3, 6]),
  (1197, [0, 1, 5, 2, 3, 7]),
  (1101, [0, 1, 3, 2, 6, 7]),
  (1197, [0, 2, 5, 1, 4, 6]),
  (1197, [0, 2, 5, 1, 4, 7]),
  (1101, [0, 2, 4, 1, 6, 7]),
  (1118, [0, 5, 1, 2, 6, 7]),
  (1187, [1, 0, 3, 4, 6, 5]),
  (1187, [1, 0, 3, 4, 7, 5]),
  (1110, [0, 3, 1, 4, 6, 7]),
  (1109, [0, 1, 3, 5, 6, 7]),
  (77, [0, 1, 5, 6, 7, 4]),
  (1187, [2, 0, 4, 3, 6, 5]),
  (1187, [2, 0, 4, 3, 7, 5]),
  (1110, [0, 4, 2, 3, 6, 7]),
  (77, [0, 2, 5, 6, 7, 3]),
  (1109, [0, 2, 4, 5, 6, 7]),
  (76, [0, 3, 4, 6, 7, 5]),
  (236, [1, 2, 4, 3, 5, 6]),
  (236, [1, 2, 4, 3, 5, 7]),
  (13, [3, 4, 2, 1, 6, 7]),
  (13, [1, 5, 2, 3, 6, 7]),
  (13, [2, 5, 1, 4, 6, 7]),
  (13, [1, 3, 4, 5, 6, 7]),
  (13, [2, 4, 3, 5, 6, 7])
]
theorem tagsOK146_6 : checkFootprintTags host146 6 tags146_6 = true := by decide +kernel
theorem tagLabelsOK146_6 : checkTagLabels models6 tags146_6 = true := by decide +kernel

theorem valueTagged146_0 : bTagged0 host146 tags146_4 tags146_5 tags146_6 = -497256902784000000000000 := by decide +kernel
theorem valueTagged146_1 : bTagged1 host146 tags146_4 tags146_5 tags146_6 = 0 := by decide +kernel
theorem valueTagged146_2 : bTagged2 host146 tags146_4 tags146_5 tags146_6 = -424378835040000000000000 := by decide +kernel
theorem valueTagged146_3 : bTagged3 host146 tags146_4 tags146_5 tags146_6 = 0 := by decide +kernel
theorem valueTagged146_4 : bTagged4 host146 tags146_4 tags146_5 tags146_6 = 0 := by decide +kernel
theorem valueTagged146_5 : bTagged5 host146 tags146_4 tags146_5 tags146_6 = 0 := by decide +kernel
theorem valueTagged146_6 : bTagged6 host146 tags146_4 tags146_5 tags146_6 = -4589259116551557450912000 := by decide +kernel
theorem valueTagged146_7 : bTagged7 host146 tags146_4 tags146_5 tags146_6 = -562649399607212574624000 := by decide +kernel
theorem valueTagged146_8 : bTagged8 host146 tags146_4 tags146_5 tags146_6 = 14466728141614206190080000 := by decide +kernel
theorem valueTagged146_9 : bTagged9 host146 tags146_4 tags146_5 tags146_6 = 6118282099512179963020800 := by decide +kernel
theorem valueTagged146_10 : bTagged10 host146 tags146_4 tags146_5 tags146_6 = 0 := by decide +kernel
theorem valueTagged146_11 : bTagged11 host146 tags146_4 tags146_5 tags146_6 = -14314803877103032651403520 := by decide +kernel
theorem valueTagged146_12 : bTagged12 host146 tags146_4 tags146_5 tags146_6 = 0 := by decide +kernel
theorem valueTagged146_13 : bTagged13 host146 tags146_4 tags146_5 tags146_6 = 1029396336526462481280000 := by decide +kernel
theorem valueTagged146_14 : bTagged14 host146 tags146_4 tags146_5 tags146_6 = 0 := by decide +kernel
theorem valueTagged146_15 : bTagged15 host146 tags146_4 tags146_5 tags146_6 = 0 := by decide +kernel
theorem valueTagged146_16 : bTagged16 host146 tags146_4 tags146_5 tags146_6 = 3563929464281947041638400 := by decide +kernel
theorem valueTagged146_17 : bTagged17 host146 tags146_4 tags146_5 tags146_6 = -2048150606107787948655360 := by decide +kernel
theorem valueTagged146_18 : bTagged18 host146 tags146_4 tags146_5 tags146_6 = 491119687298837588785920 := by decide +kernel
theorem valueTagged146_19 : bTagged19 host146 tags146_4 tags146_5 tags146_6 = -3291137563411326967848960 := by decide +kernel
end Erdos23Certificate103R1H8Core
