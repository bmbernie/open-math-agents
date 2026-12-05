import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags317_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (13, [0, 1, 5, 2]),
  (13, [0, 1, 6, 2]),
  (13, [0, 1, 7, 2]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (11, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (11, [1, 0, 4, 6]),
  (11, [1, 0, 4, 7]),
  (11, [1, 0, 5, 6]),
  (11, [1, 0, 5, 7]),
  (11, [1, 0, 6, 7]),
  (11, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (0, [0, 3, 4, 5]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (30, [1, 2, 3, 4]),
  (13, [1, 3, 2, 5]),
  (13, [1, 3, 2, 6]),
  (13, [1, 3, 2, 7]),
  (13, [1, 4, 2, 5]),
  (13, [1, 4, 2, 6]),
  (13, [1, 4, 2, 7]),
  (3, [1, 5, 6, 2]),
  (3, [1, 5, 7, 2]),
  (3, [1, 6, 7, 2]),
  (11, [1, 3, 4, 5]),
  (11, [1, 3, 4, 6]),
  (11, [1, 3, 4, 7]),
  (11, [1, 3, 5, 6]),
  (11, [1, 3, 5, 7]),
  (11, [1, 3, 6, 7]),
  (11, [1, 4, 5, 6]),
  (11, [1, 4, 5, 7]),
  (11, [1, 4, 6, 7]),
  (11, [1, 5, 6, 7]),
  (3, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (1, [2, 4, 5, 6]),
  (1, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK317_4 : checkFootprintTags host317 4 tags317_4 = true := by decide +kernel
theorem tagLabelsOK317_4 : checkTagLabels models4 tags317_4 = true := by decide +kernel

def tags317_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [1, 2, 0, 3, 6]),
  (94, [1, 2, 0, 3, 7]),
  (94, [1, 2, 0, 4, 5]),
  (94, [1, 2, 0, 4, 6]),
  (94, [1, 2, 0, 4, 7]),
  (77, [1, 0, 2, 5, 6]),
  (77, [1, 0, 2, 5, 7]),
  (77, [1, 0, 2, 6, 7]),
  (75, [1, 0, 3, 4, 5]),
  (75, [1, 0, 3, 4, 6]),
  (75, [1, 0, 3, 4, 7]),
  (75, [1, 0, 3, 5, 6]),
  (75, [1, 0, 3, 5, 7]),
  (75, [1, 0, 3, 6, 7]),
  (75, [1, 0, 4, 5, 6]),
  (75, [1, 0, 4, 5, 7]),
  (75, [1, 0, 4, 6, 7]),
  (75, [1, 0, 5, 6, 7]),
  (11, [2, 0, 3, 4, 5]),
  (11, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (3, [2, 0, 3, 5, 6]),
  (3, [2, 0, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (3, [2, 0, 4, 5, 6]),
  (3, [2, 0, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6]),
  (0, [0, 3, 4, 5, 7]),
  (0, [0, 3, 4, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
  (94, [1, 2, 3, 4, 5]),
  (94, [1, 2, 3, 4, 6]),
  (94, [1, 2, 3, 4, 7]),
  (77, [1, 3, 2, 5, 6]),
  (77, [1, 3, 2, 5, 7]),
  (77, [1, 3, 2, 6, 7]),
  (77, [1, 4, 2, 5, 6]),
  (77, [1, 4, 2, 5, 7]),
  (77, [1, 4, 2, 6, 7]),
  (11, [1, 5, 6, 7, 2]),
  (75, [1, 3, 4, 5, 6]),
  (75, [1, 3, 4, 5, 7]),
  (75, [1, 3, 4, 6, 7]),
  (75, [1, 3, 5, 6, 7]),
  (75, [1, 4, 5, 6, 7]),
  (3, [2, 3, 4, 5, 6]),
  (3, [2, 3, 4, 5, 7]),
  (3, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (1, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK317_5 : checkFootprintTags host317 5 tags317_5 = true := by decide +kernel
theorem tagLabelsOK317_5 : checkTagLabels models5 tags317_5 = true := by decide +kernel

def tags317_6 : List (RootTag 8) := [
  (1246, [1, 2, 0, 3, 4, 5]),
  (1246, [1, 2, 0, 3, 4, 6]),
  (1246, [1, 2, 0, 3, 4, 7]),
  (1118, [1, 2, 0, 3, 5, 6]),
  (1118, [1, 2, 0, 3, 5, 7]),
  (1118, [1, 2, 0, 3, 6, 7]),
  (1118, [1, 2, 0, 4, 5, 6]),
  (1118, [1, 2, 0, 4, 5, 7]),
  (1118, [1, 2, 0, 4, 6, 7]),
  (1101, [1, 0, 2, 5, 6, 7]),
  (1099, [1, 0, 3, 4, 5, 6]),
  (1099, [1, 0, 3, 4, 5, 7]),
  (1099, [1, 0, 3, 4, 6, 7]),
  (1099, [1, 0, 3, 5, 6, 7]),
  (1099, [1, 0, 4, 5, 6, 7]),
  (11, [2, 0, 3, 4, 5, 6]),
  (11, [2, 0, 3, 4, 5, 7]),
  (11, [2, 0, 3, 4, 6, 7]),
  (3, [2, 0, 3, 5, 6, 7]),
  (3, [2, 0, 4, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6, 7]),
  (1118, [1, 2, 3, 4, 5, 6]),
  (1118, [1, 2, 3, 4, 5, 7]),
  (1118, [1, 2, 3, 4, 6, 7]),
  (1101, [1, 3, 2, 5, 6, 7]),
  (1101, [1, 4, 2, 5, 6, 7]),
  (1099, [1, 3, 4, 5, 6, 7]),
  (3, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK317_6 : checkFootprintTags host317 6 tags317_6 = true := by decide +kernel
theorem tagLabelsOK317_6 : checkTagLabels models6 tags317_6 = true := by decide +kernel

theorem valueTagged317_0 : bTagged0 host317 tags317_4 tags317_5 tags317_6 = 7297493251161600000000000 := by decide +kernel
theorem valueTagged317_2 : bTagged2 host317 tags317_4 tags317_5 tags317_6 = 1202450741280000000000000 := by decide +kernel
theorem valueTagged317_3 : bTagged3 host317 tags317_4 tags317_5 tags317_6 = 1581312894193732767091200 := by decide +kernel
theorem valueTagged317_5 : bTagged5 host317 tags317_4 tags317_5 tags317_6 = -10322184321324554923094400 := by decide +kernel
theorem valueTagged317_6 : bTagged6 host317 tags317_4 tags317_5 tags317_6 = 0 := by decide +kernel
theorem valueTagged317_7 : bTagged7 host317 tags317_4 tags317_5 tags317_6 = -2334367910890056621600000 := by decide +kernel
theorem valueTagged317_8 : bTagged8 host317 tags317_4 tags317_5 tags317_6 = 5174822124418233486643200 := by decide +kernel
theorem valueTagged317_9 : bTagged9 host317 tags317_4 tags317_5 tags317_6 = 0 := by decide +kernel
theorem valueTagged317_10 : bTagged10 host317 tags317_4 tags317_5 tags317_6 = 4293719744832000000000000 := by decide +kernel
theorem valueTagged317_11 : bTagged11 host317 tags317_4 tags317_5 tags317_6 = 0 := by decide +kernel
theorem valueTagged317_12 : bTagged12 host317 tags317_4 tags317_5 tags317_6 = 0 := by decide +kernel
theorem valueTagged317_13 : bTagged13 host317 tags317_4 tags317_5 tags317_6 = 0 := by decide +kernel
theorem valueTagged317_14 : bTagged14 host317 tags317_4 tags317_5 tags317_6 = 0 := by decide +kernel
theorem valueTagged317_15 : bTagged15 host317 tags317_4 tags317_5 tags317_6 = 0 := by decide +kernel
theorem valueTagged317_16 : bTagged16 host317 tags317_4 tags317_5 tags317_6 = -2049501721190400000000000 := by decide +kernel
theorem valueTagged317_17 : bTagged17 host317 tags317_4 tags317_5 tags317_6 = 3217465870984543591108800 := by decide +kernel
theorem valueTagged317_18 : bTagged18 host317 tags317_4 tags317_5 tags317_6 = -4013661347361590482209600 := by decide +kernel
theorem valueTagged317_19 : bTagged19 host317 tags317_4 tags317_5 tags317_6 = -1010351909474879626301760 := by decide +kernel
end Erdos23Certificate103R1H8Core
