import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags174_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (13, [0, 2, 7, 1]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (30, [0, 3, 1, 6]),
  (13, [1, 3, 7, 0]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (1, [0, 1, 4, 7]),
  (13, [0, 1, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (13, [0, 6, 3, 2]),
  (13, [2, 7, 3, 0]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (11, [2, 0, 4, 7]),
  (13, [0, 2, 5, 6]),
  (11, [2, 0, 5, 7]),
  (13, [0, 2, 7, 6]),
  (1, [3, 4, 0, 5]),
  (13, [3, 6, 0, 4]),
  (3, [3, 4, 7, 0]),
  (3, [6, 0, 3, 5]),
  (1, [3, 7, 0, 5]),
  (13, [3, 6, 0, 7]),
  (1, [0, 6, 4, 5]),
  (0, [0, 4, 5, 7]),
  (1, [0, 6, 4, 7]),
  (1, [0, 6, 5, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (3, [3, 1, 6, 2]),
  (13, [3, 7, 2, 1]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (3, [2, 4, 7, 1]),
  (3, [5, 1, 2, 6]),
  (13, [2, 5, 1, 7]),
  (1, [2, 7, 1, 6]),
  (13, [1, 3, 4, 5]),
  (11, [3, 1, 4, 6]),
  (11, [3, 1, 4, 7]),
  (13, [1, 3, 6, 5]),
  (13, [1, 3, 7, 5]),
  (11, [3, 1, 6, 7]),
  (1, [1, 5, 4, 6]),
  (1, [1, 5, 4, 7]),
  (0, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (13, [3, 4, 2, 6]),
  (30, [2, 3, 4, 7]),
  (12, [2, 3, 6, 5]),
  (13, [2, 7, 3, 5]),
  (13, [3, 7, 2, 6]),
  (3, [2, 4, 5, 6]),
  (11, [2, 4, 5, 7]),
  (3, [2, 4, 7, 6]),
  (3, [2, 5, 7, 6]),
  (3, [3, 4, 6, 5]),
  (3, [3, 4, 7, 5]),
  (11, [3, 4, 6, 7]),
  (3, [3, 6, 7, 5]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK174_4 : checkFootprintTags host174 4 tags174_4 = true := by decide +kernel
theorem tagLabelsOK174_4 : checkTagLabels models4 tags174_4 = true := by decide +kernel

def tags174_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (94, [0, 3, 1, 6, 2]),
  (236, [0, 3, 7, 2, 1]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (77, [2, 0, 1, 4, 7]),
  (94, [0, 5, 1, 2, 6]),
  (94, [2, 1, 0, 5, 7]),
  (77, [0, 2, 7, 1, 6]),
  (77, [1, 3, 4, 0, 5]),
  (94, [3, 0, 1, 6, 4]),
  (77, [3, 1, 0, 4, 7]),
  (94, [1, 6, 0, 3, 5]),
  (77, [1, 3, 7, 0, 5]),
  (94, [3, 0, 1, 6, 7]),
  (13, [0, 1, 5, 6, 4]),
  (3, [1, 0, 5, 4, 7]),
  (3, [0, 1, 6, 4, 7]),
  (13, [0, 1, 5, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (236, [0, 3, 4, 2, 6]),
  (94, [2, 3, 4, 7, 0]),
  (86, [2, 6, 0, 3, 5]),
  (77, [2, 7, 3, 0, 5]),
  (236, [0, 3, 7, 2, 6]),
  (77, [2, 0, 6, 4, 5]),
  (75, [2, 0, 4, 5, 7]),
  (77, [2, 0, 6, 4, 7]),
  (77, [2, 0, 6, 5, 7]),
  (13, [3, 6, 0, 4, 5]),
  (3, [3, 4, 7, 0, 5]),
  (77, [3, 6, 0, 4, 7]),
  (13, [3, 6, 0, 7, 5]),
  (1, [0, 6, 4, 5, 7]),
  (236, [1, 2, 4, 3, 5]),
  (77, [3, 4, 2, 1, 6]),
  (94, [3, 2, 4, 7, 1]),
  (86, [3, 5, 1, 2, 6]),
  (236, [1, 2, 7, 3, 5]),
  (77, [3, 7, 2, 1, 6]),
  (13, [2, 5, 1, 4, 6]),
  (77, [2, 5, 1, 4, 7]),
  (3, [2, 4, 7, 1, 6]),
  (13, [2, 5, 1, 7, 6]),
  (77, [3, 1, 5, 4, 6]),
  (77, [3, 1, 5, 4, 7]),
  (75, [3, 1, 4, 6, 7]),
  (77, [3, 1, 5, 6, 7]),
  (1, [1, 5, 4, 6, 7]),
  (86, [2, 3, 4, 6, 5]),
  (94, [2, 3, 4, 7, 5]),
  (94, [3, 2, 4, 7, 6]),
  (86, [2, 3, 7, 6, 5]),
  (11, [2, 4, 5, 7, 6]),
  (11, [3, 4, 6, 7, 5])
]
theorem tagsOK174_5 : checkFootprintTags host174 5 tags174_5 = true := by decide +kernel
theorem tagLabelsOK174_5 : checkTagLabels models5 tags174_5 = true := by decide +kernel

def tags174_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [0, 3, 4, 2, 1, 6]),
  (3308, [2, 3, 1, 0, 4, 7]),
  (3448, [0, 3, 5, 1, 2, 6]),
  (3308, [1, 2, 7, 3, 0, 5]),
  (3308, [0, 3, 7, 2, 1, 6]),
  (1197, [0, 2, 5, 1, 4, 6]),
  (1118, [2, 1, 0, 5, 4, 7]),
  (1109, [0, 2, 4, 7, 1, 6]),
  (1197, [0, 2, 5, 1, 7, 6]),
  (1197, [1, 3, 6, 0, 4, 5]),
  (1109, [1, 3, 4, 7, 0, 5]),
  (1118, [3, 0, 1, 6, 4, 7]),
  (1197, [1, 3, 6, 0, 7, 5]),
  (13, [0, 1, 5, 6, 4, 7]),
  (1260, [2, 3, 6, 0, 4, 5]),
  (1118, [2, 3, 4, 7, 0, 5]),
  (3308, [2, 3, 6, 0, 4, 7]),
  (1260, [2, 3, 6, 0, 7, 5]),
  (1101, [2, 0, 6, 4, 5, 7]),
  (77, [3, 6, 0, 4, 7, 5]),
  (1260, [3, 2, 5, 1, 4, 6]),
  (3308, [2, 3, 1, 5, 4, 7]),
  (1118, [3, 2, 4, 7, 1, 6]),
  (1260, [3, 2, 5, 1, 7, 6]),
  (77, [2, 5, 1, 4, 7, 6]),
  (1101, [3, 1, 5, 4, 6, 7]),
  (1182, [2, 3, 4, 7, 6, 5])
]
theorem tagsOK174_6 : checkFootprintTags host174 6 tags174_6 = true := by decide +kernel
theorem tagLabelsOK174_6 : checkTagLabels models6 tags174_6 = true := by decide +kernel

theorem valueTagged174_0 : bTagged0 host174 tags174_4 tags174_5 tags174_6 = 1885255653196800000000000 := by decide +kernel
theorem valueTagged174_1 : bTagged1 host174 tags174_4 tags174_5 tags174_6 = 0 := by decide +kernel
theorem valueTagged174_2 : bTagged2 host174 tags174_4 tags174_5 tags174_6 = -1086659188416000000000000 := by decide +kernel
theorem valueTagged174_3 : bTagged3 host174 tags174_4 tags174_5 tags174_6 = 0 := by decide +kernel
theorem valueTagged174_4 : bTagged4 host174 tags174_4 tags174_5 tags174_6 = 0 := by decide +kernel
theorem valueTagged174_5 : bTagged5 host174 tags174_4 tags174_5 tags174_6 = 0 := by decide +kernel
theorem valueTagged174_6 : bTagged6 host174 tags174_4 tags174_5 tags174_6 = -9001911734721375787065600 := by decide +kernel
theorem valueTagged174_7 : bTagged7 host174 tags174_4 tags174_5 tags174_6 = -1351037322123674318496000 := by decide +kernel
theorem valueTagged174_8 : bTagged8 host174 tags174_4 tags174_5 tags174_6 = 1244916266784534911174400 := by decide +kernel
theorem valueTagged174_9 : bTagged9 host174 tags174_4 tags174_5 tags174_6 = -1065929845924471523040000 := by decide +kernel
theorem valueTagged174_10 : bTagged10 host174 tags174_4 tags174_5 tags174_6 = 0 := by decide +kernel
theorem valueTagged174_11 : bTagged11 host174 tags174_4 tags174_5 tags174_6 = 10930764450147728779929600 := by decide +kernel
theorem valueTagged174_12 : bTagged12 host174 tags174_4 tags174_5 tags174_6 = 0 := by decide +kernel
theorem valueTagged174_13 : bTagged13 host174 tags174_4 tags174_5 tags174_6 = -828109739116427204332800 := by decide +kernel
theorem valueTagged174_14 : bTagged14 host174 tags174_4 tags174_5 tags174_6 = 2126287656957980645049600 := by decide +kernel
theorem valueTagged174_15 : bTagged15 host174 tags174_4 tags174_5 tags174_6 = 0 := by decide +kernel
theorem valueTagged174_16 : bTagged16 host174 tags174_4 tags174_5 tags174_6 = 0 := by decide +kernel
theorem valueTagged174_17 : bTagged17 host174 tags174_4 tags174_5 tags174_6 = -2771189162122494451322880 := by decide +kernel
theorem valueTagged174_18 : bTagged18 host174 tags174_4 tags174_5 tags174_6 = 1008419270182476243508800 := by decide +kernel
theorem valueTagged174_19 : bTagged19 host174 tags174_4 tags174_5 tags174_6 = -1148984517782586718080000 := by decide +kernel
end Erdos23Certificate103R1H8Core
