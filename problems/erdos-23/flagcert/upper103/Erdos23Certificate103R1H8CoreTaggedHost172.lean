import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags172_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (11, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (30, [0, 3, 1, 6]),
  (13, [0, 1, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (3, [0, 1, 7, 4]),
  (13, [0, 1, 5, 6]),
  (13, [0, 1, 5, 7]),
  (11, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (13, [0, 6, 3, 2]),
  (3, [0, 2, 7, 3]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (13, [0, 2, 4, 7]),
  (13, [0, 2, 5, 6]),
  (13, [0, 2, 5, 7]),
  (11, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (13, [3, 6, 0, 4]),
  (12, [0, 3, 4, 7]),
  (3, [6, 0, 3, 5]),
  (1, [0, 7, 3, 5]),
  (13, [0, 6, 3, 7]),
  (1, [0, 6, 4, 5]),
  (1, [0, 7, 4, 5]),
  (3, [0, 6, 7, 4]),
  (3, [0, 6, 7, 5]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (3, [3, 1, 6, 2]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (13, [1, 3, 4, 5]),
  (11, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (13, [1, 3, 6, 5]),
  (3, [1, 3, 5, 7]),
  (3, [3, 1, 6, 7]),
  (1, [1, 5, 4, 6]),
  (1, [1, 5, 4, 7]),
  (0, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (13, [3, 4, 2, 6]),
  (3, [4, 2, 3, 7]),
  (12, [2, 3, 6, 5]),
  (1, [2, 5, 3, 7]),
  (1, [3, 6, 2, 7]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [2, 5, 6, 7]),
  (3, [3, 4, 6, 5]),
  (1, [3, 4, 5, 7]),
  (3, [3, 4, 6, 7]),
  (1, [3, 6, 5, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK172_4 : checkFootprintTags host172 4 tags172_4 = true := by decide +kernel
theorem tagLabelsOK172_4 : checkTagLabels models4 tags172_4 = true := by decide +kernel

def tags172_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (94, [0, 3, 1, 6, 2]),
  (77, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (77, [0, 2, 4, 1, 7]),
  (94, [0, 5, 1, 2, 6]),
  (94, [0, 5, 1, 2, 7]),
  (75, [0, 1, 2, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (94, [3, 0, 1, 6, 4]),
  (86, [0, 3, 1, 4, 7]),
  (94, [1, 6, 0, 3, 5]),
  (77, [1, 0, 7, 3, 5]),
  (94, [0, 3, 1, 6, 7]),
  (13, [0, 1, 5, 6, 4]),
  (13, [0, 1, 5, 7, 4]),
  (11, [0, 1, 6, 7, 4]),
  (77, [0, 1, 5, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (236, [0, 3, 4, 2, 6]),
  (86, [0, 4, 2, 3, 7]),
  (86, [2, 6, 0, 3, 5]),
  (13, [0, 2, 5, 7, 3]),
  (77, [0, 6, 3, 2, 7]),
  (77, [2, 0, 6, 4, 5]),
  (77, [2, 0, 7, 4, 5]),
  (77, [0, 2, 4, 6, 7]),
  (77, [0, 2, 5, 6, 7]),
  (13, [3, 6, 0, 4, 5]),
  (12, [0, 3, 4, 7, 5]),
  (86, [0, 3, 6, 4, 7]),
  (13, [0, 6, 3, 7, 5]),
  (3, [0, 6, 7, 4, 5]),
  (236, [1, 2, 4, 3, 5]),
  (77, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (86, [3, 5, 1, 2, 6]),
  (13, [1, 5, 2, 3, 7]),
  (3, [3, 1, 6, 2, 7]),
  (13, [2, 5, 1, 4, 6]),
  (13, [2, 5, 1, 4, 7]),
  (1, [2, 4, 1, 6, 7]),
  (3, [5, 1, 2, 6, 7]),
  (77, [3, 1, 5, 4, 6]),
  (13, [1, 3, 4, 5, 7]),
  (11, [3, 1, 4, 6, 7]),
  (13, [1, 3, 6, 5, 7]),
  (1, [1, 5, 4, 6, 7]),
  (86, [2, 3, 4, 6, 5]),
  (13, [2, 4, 3, 5, 7]),
  (13, [3, 4, 2, 6, 7]),
  (12, [2, 3, 6, 5, 7]),
  (3, [2, 4, 5, 6, 7]),
  (3, [3, 4, 6, 5, 7])
]
theorem tagsOK172_5 : checkFootprintTags host172 5 tags172_5 = true := by decide +kernel
theorem tagLabelsOK172_5 : checkTagLabels models5 tags172_5 = true := by decide +kernel

def tags172_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [0, 3, 4, 2, 1, 6]),
  (1260, [0, 3, 4, 2, 1, 7]),
  (3448, [0, 3, 5, 1, 2, 6]),
  (1197, [0, 1, 5, 2, 3, 7]),
  (1118, [0, 3, 1, 6, 2, 7]),
  (1197, [0, 2, 5, 1, 4, 6]),
  (1197, [0, 2, 5, 1, 4, 7]),
  (1101, [0, 2, 4, 1, 6, 7]),
  (1118, [0, 5, 1, 2, 6, 7]),
  (1197, [1, 3, 6, 0, 4, 5]),
  (1187, [1, 0, 3, 4, 7, 5]),
  (1182, [0, 3, 1, 6, 4, 7]),
  (1197, [0, 1, 3, 6, 5, 7]),
  (77, [0, 1, 5, 6, 7, 4]),
  (1260, [2, 3, 6, 0, 4, 5]),
  (1187, [2, 0, 4, 3, 7, 5]),
  (1260, [0, 3, 4, 2, 6, 7]),
  (1187, [0, 2, 6, 3, 5, 7]),
  (1109, [0, 2, 4, 5, 6, 7]),
  (86, [0, 3, 6, 4, 7, 5]),
  (1260, [3, 2, 5, 1, 4, 6]),
  (236, [1, 2, 4, 3, 5, 7]),
  (77, [3, 4, 2, 1, 6, 7]),
  (86, [3, 5, 1, 2, 6, 7]),
  (13, [2, 5, 1, 4, 6, 7]),
  (77, [3, 1, 5, 4, 6, 7]),
  (86, [2, 3, 4, 6, 5, 7])
]
theorem tagsOK172_6 : checkFootprintTags host172 6 tags172_6 = true := by decide +kernel
theorem tagLabelsOK172_6 : checkTagLabels models6 tags172_6 = true := by decide +kernel

theorem valueTagged172_0 : bTagged0 host172 tags172_4 tags172_5 tags172_6 = 1885664455372800000000000 := by decide +kernel
theorem valueTagged172_1 : bTagged1 host172 tags172_4 tags172_5 tags172_6 = 0 := by decide +kernel
theorem valueTagged172_2 : bTagged2 host172 tags172_4 tags172_5 tags172_6 = -66280119840000000000000 := by decide +kernel
theorem valueTagged172_3 : bTagged3 host172 tags172_4 tags172_5 tags172_6 = 0 := by decide +kernel
theorem valueTagged172_4 : bTagged4 host172 tags172_4 tags172_5 tags172_6 = 0 := by decide +kernel
theorem valueTagged172_5 : bTagged5 host172 tags172_4 tags172_5 tags172_6 = 0 := by decide +kernel
theorem valueTagged172_6 : bTagged6 host172 tags172_4 tags172_5 tags172_6 = -4020922497649161004473600 := by decide +kernel
theorem valueTagged172_7 : bTagged7 host172 tags172_4 tags172_5 tags172_6 = -1778064456324910820284800 := by decide +kernel
theorem valueTagged172_8 : bTagged8 host172 tags172_4 tags172_5 tags172_6 = -607577325297599889979200 := by decide +kernel
theorem valueTagged172_9 : bTagged9 host172 tags172_4 tags172_5 tags172_6 = 2433055766926943981923200 := by decide +kernel
theorem valueTagged172_10 : bTagged10 host172 tags172_4 tags172_5 tags172_6 = 0 := by decide +kernel
theorem valueTagged172_11 : bTagged11 host172 tags172_4 tags172_5 tags172_6 = 6485737262875611675240960 := by decide +kernel
theorem valueTagged172_12 : bTagged12 host172 tags172_4 tags172_5 tags172_6 = 0 := by decide +kernel
theorem valueTagged172_13 : bTagged13 host172 tags172_4 tags172_5 tags172_6 = -399734200374972251184000 := by decide +kernel
theorem valueTagged172_14 : bTagged14 host172 tags172_4 tags172_5 tags172_6 = -1515609421857729149731200 := by decide +kernel
theorem valueTagged172_15 : bTagged15 host172 tags172_4 tags172_5 tags172_6 = 0 := by decide +kernel
theorem valueTagged172_16 : bTagged16 host172 tags172_4 tags172_5 tags172_6 = 0 := by decide +kernel
theorem valueTagged172_17 : bTagged17 host172 tags172_4 tags172_5 tags172_6 = -1112977198899307404417600 := by decide +kernel
theorem valueTagged172_18 : bTagged18 host172 tags172_4 tags172_5 tags172_6 = 24383801810778709406400 := by decide +kernel
theorem valueTagged172_19 : bTagged19 host172 tags172_4 tags172_5 tags172_6 = -1385873044006923186765120 := by decide +kernel
end Erdos23Certificate103R1H8Core
