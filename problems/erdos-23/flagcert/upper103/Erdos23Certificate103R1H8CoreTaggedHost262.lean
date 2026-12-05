import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags262_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (11, [0, 1, 2, 6]),
  (11, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (13, [0, 1, 3, 7]),
  (30, [0, 5, 1, 4]),
  (11, [0, 1, 4, 6]),
  (11, [0, 1, 4, 7]),
  (13, [0, 1, 5, 6]),
  (13, [0, 1, 5, 7]),
  (11, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (13, [0, 2, 3, 6]),
  (13, [0, 2, 3, 7]),
  (13, [0, 4, 5, 2]),
  (11, [0, 2, 4, 6]),
  (11, [0, 2, 4, 7]),
  (3, [0, 2, 6, 5]),
  (3, [0, 2, 7, 5]),
  (11, [0, 2, 6, 7]),
  (3, [4, 0, 5, 3]),
  (3, [0, 4, 6, 3]),
  (3, [0, 4, 7, 3]),
  (1, [0, 6, 3, 5]),
  (1, [0, 7, 3, 5]),
  (3, [0, 6, 7, 3]),
  (13, [0, 4, 5, 6]),
  (13, [0, 4, 5, 7]),
  (11, [0, 4, 6, 7]),
  (3, [0, 6, 7, 5]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (1, [1, 5, 2, 6]),
  (1, [1, 5, 2, 7]),
  (0, [1, 2, 6, 7]),
  (13, [1, 5, 4, 3]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (3, [5, 1, 4, 6]),
  (3, [5, 1, 4, 7]),
  (0, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (1, [4, 5, 2, 6]),
  (1, [4, 5, 2, 7]),
  (0, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (1, [4, 5, 3, 6]),
  (1, [4, 5, 3, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (1, [4, 5, 6, 7])
]
theorem tagsOK262_4 : checkFootprintTags host262 4 tags262_4 = true := by decide +kernel
theorem tagLabelsOK262_4 : checkTagLabels models4 tags262_4 = true := by decide +kernel

def tags262_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [0, 3, 1, 2, 6]),
  (94, [0, 3, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (75, [0, 1, 2, 4, 6]),
  (75, [0, 1, 2, 4, 7]),
  (77, [0, 1, 5, 2, 6]),
  (77, [0, 1, 5, 2, 7]),
  (75, [0, 1, 2, 6, 7]),
  (94, [1, 4, 0, 5, 3]),
  (77, [0, 1, 3, 4, 6]),
  (77, [0, 1, 3, 4, 7]),
  (77, [1, 0, 6, 3, 5]),
  (77, [1, 0, 7, 3, 5]),
  (77, [0, 1, 3, 6, 7]),
  (94, [0, 5, 1, 4, 6]),
  (94, [0, 5, 1, 4, 7]),
  (75, [0, 1, 4, 6, 7]),
  (77, [0, 1, 5, 6, 7]),
  (86, [2, 4, 0, 5, 3]),
  (77, [0, 2, 3, 4, 6]),
  (77, [0, 2, 3, 4, 7]),
  (13, [0, 2, 3, 6, 5]),
  (13, [0, 2, 3, 7, 5]),
  (77, [0, 2, 3, 6, 7]),
  (77, [0, 4, 5, 2, 6]),
  (77, [0, 4, 5, 2, 7]),
  (75, [0, 2, 4, 6, 7]),
  (11, [0, 2, 6, 7, 5]),
  (13, [0, 4, 5, 6, 3]),
  (13, [0, 4, 5, 7, 3]),
  (11, [0, 4, 6, 7, 3]),
  (3, [0, 6, 7, 3, 5]),
  (77, [0, 4, 5, 6, 7]),
  (86, [3, 5, 1, 4, 2]),
  (3, [3, 1, 2, 4, 6]),
  (3, [3, 1, 2, 4, 7]),
  (13, [1, 3, 2, 5, 6]),
  (13, [1, 3, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (3, [5, 1, 4, 2, 6]),
  (3, [5, 1, 4, 2, 7]),
  (0, [1, 2, 4, 6, 7]),
  (1, [1, 5, 2, 6, 7]),
  (13, [1, 5, 4, 3, 6]),
  (13, [1, 5, 4, 3, 7]),
  (1, [1, 3, 4, 6, 7]),
  (3, [1, 3, 5, 6, 7]),
  (3, [5, 1, 4, 6, 7]),
  (12, [2, 4, 5, 3, 6]),
  (12, [2, 4, 5, 3, 7]),
  (1, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (1, [4, 5, 2, 6, 7]),
  (1, [4, 5, 3, 6, 7])
]
theorem tagsOK262_5 : checkFootprintTags host262 5 tags262_5 = true := by decide +kernel
theorem tagLabelsOK262_5 : checkTagLabels models5 tags262_5 = true := by decide +kernel

def tags262_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (1118, [0, 3, 1, 2, 4, 6]),
  (1118, [0, 3, 1, 2, 4, 7]),
  (1197, [0, 1, 3, 2, 5, 6]),
  (1197, [0, 1, 3, 2, 5, 7]),
  (1118, [0, 3, 1, 2, 6, 7]),
  (1118, [0, 5, 1, 4, 2, 6]),
  (1118, [0, 5, 1, 4, 2, 7]),
  (1099, [0, 1, 2, 4, 6, 7]),
  (1101, [0, 1, 5, 2, 6, 7]),
  (1197, [0, 1, 5, 4, 3, 6]),
  (1197, [0, 1, 5, 4, 3, 7]),
  (1101, [0, 1, 3, 4, 6, 7]),
  (1109, [0, 1, 3, 5, 6, 7]),
  (1118, [0, 5, 1, 4, 6, 7]),
  (1187, [0, 2, 4, 5, 3, 6]),
  (1187, [0, 2, 4, 5, 3, 7]),
  (1101, [0, 2, 3, 4, 6, 7]),
  (77, [0, 2, 3, 6, 7, 5]),
  (1101, [0, 4, 5, 2, 6, 7]),
  (77, [0, 4, 5, 6, 7, 3]),
  (86, [3, 5, 1, 4, 2, 6]),
  (86, [3, 5, 1, 4, 2, 7]),
  (3, [3, 1, 2, 4, 6, 7]),
  (13, [1, 3, 2, 5, 6, 7]),
  (3, [5, 1, 4, 2, 6, 7]),
  (13, [1, 5, 4, 3, 6, 7]),
  (12, [2, 4, 5, 3, 6, 7])
]
theorem tagsOK262_6 : checkFootprintTags host262 6 tags262_6 = true := by decide +kernel
theorem tagLabelsOK262_6 : checkTagLabels models6 tags262_6 = true := by decide +kernel

theorem valueTagged262_0 : bTagged0 host262 tags262_4 tags262_5 tags262_6 = 6094018196352000000000000 := by decide +kernel
theorem valueTagged262_1 : bTagged1 host262 tags262_4 tags262_5 tags262_6 = 283830976512000000000000 := by decide +kernel
theorem valueTagged262_2 : bTagged2 host262 tags262_4 tags262_5 tags262_6 = 1171242250848000000000000 := by decide +kernel
theorem valueTagged262_3 : bTagged3 host262 tags262_4 tags262_5 tags262_6 = 0 := by decide +kernel
theorem valueTagged262_4 : bTagged4 host262 tags262_4 tags262_5 tags262_6 = 0 := by decide +kernel
theorem valueTagged262_5 : bTagged5 host262 tags262_4 tags262_5 tags262_6 = -1274513738567477722675200 := by decide +kernel
theorem valueTagged262_6 : bTagged6 host262 tags262_4 tags262_5 tags262_6 = 8298744457760050467340800 := by decide +kernel
theorem valueTagged262_7 : bTagged7 host262 tags262_4 tags262_5 tags262_6 = -8990609449032826304256000 := by decide +kernel
theorem valueTagged262_8 : bTagged8 host262 tags262_4 tags262_5 tags262_6 = 35326606675370522054400 := by decide +kernel
theorem valueTagged262_9 : bTagged9 host262 tags262_4 tags262_5 tags262_6 = 2535368485221784809158400 := by decide +kernel
theorem valueTagged262_10 : bTagged10 host262 tags262_4 tags262_5 tags262_6 = 0 := by decide +kernel
theorem valueTagged262_11 : bTagged11 host262 tags262_4 tags262_5 tags262_6 = 84132166530804347404800 := by decide +kernel
theorem valueTagged262_12 : bTagged12 host262 tags262_4 tags262_5 tags262_6 = 0 := by decide +kernel
theorem valueTagged262_13 : bTagged13 host262 tags262_4 tags262_5 tags262_6 = 0 := by decide +kernel
theorem valueTagged262_14 : bTagged14 host262 tags262_4 tags262_5 tags262_6 = 301544760009955933555200 := by decide +kernel
theorem valueTagged262_15 : bTagged15 host262 tags262_4 tags262_5 tags262_6 = -5145450007806029163988800 := by decide +kernel
theorem valueTagged262_16 : bTagged16 host262 tags262_4 tags262_5 tags262_6 = -939987538444800000000000 := by decide +kernel
theorem valueTagged262_17 : bTagged17 host262 tags262_4 tags262_5 tags262_6 = 60605657137925476070400 := by decide +kernel
theorem valueTagged262_18 : bTagged18 host262 tags262_4 tags262_5 tags262_6 = -1419477478586805357737280 := by decide +kernel
theorem valueTagged262_19 : bTagged19 host262 tags262_4 tags262_5 tags262_6 = -1153003115158551754515840 := by decide +kernel
end Erdos23Certificate103R1H8Core
