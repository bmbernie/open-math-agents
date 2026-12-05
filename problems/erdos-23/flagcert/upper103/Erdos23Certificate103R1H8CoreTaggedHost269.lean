import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags269_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (13, [0, 2, 6, 1]),
  (13, [0, 2, 7, 1]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (30, [0, 5, 1, 4]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (11, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (13, [0, 2, 6, 4]),
  (13, [0, 2, 7, 4]),
  (3, [2, 0, 6, 5]),
  (3, [2, 0, 7, 5]),
  (11, [2, 0, 6, 7]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (1, [0, 4, 3, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (3, [4, 0, 5, 6]),
  (3, [4, 0, 5, 7]),
  (1, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (13, [2, 3, 1, 6]),
  (13, [2, 3, 1, 7]),
  (3, [5, 1, 4, 2]),
  (1, [2, 6, 1, 4]),
  (1, [2, 7, 1, 4]),
  (12, [1, 2, 6, 5]),
  (12, [1, 2, 7, 5]),
  (3, [2, 6, 7, 1]),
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
  (3, [2, 3, 6, 4]),
  (3, [2, 3, 7, 4]),
  (3, [2, 3, 6, 5]),
  (3, [2, 3, 7, 5]),
  (11, [2, 3, 6, 7]),
  (12, [2, 4, 5, 6]),
  (12, [2, 4, 5, 7]),
  (3, [2, 6, 7, 4]),
  (3, [2, 6, 7, 5]),
  (1, [4, 5, 3, 6]),
  (1, [4, 5, 3, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (1, [4, 5, 6, 7])
]
theorem tagsOK269_4 : checkFootprintTags host269 4 tags269_4 = true := by decide +kernel
theorem tagLabelsOK269_4 : checkTagLabels models4 tags269_4 = true := by decide +kernel

def tags269_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [2, 1, 0, 3, 6]),
  (94, [2, 1, 0, 3, 7]),
  (94, [0, 5, 1, 4, 2]),
  (77, [0, 2, 6, 1, 4]),
  (77, [0, 2, 7, 1, 4]),
  (86, [1, 2, 0, 6, 5]),
  (86, [1, 2, 0, 7, 5]),
  (77, [2, 0, 1, 6, 7]),
  (94, [1, 4, 0, 5, 3]),
  (13, [0, 1, 3, 4, 6]),
  (13, [0, 1, 3, 4, 7]),
  (11, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (30, [0, 5, 1, 4, 6]),
  (30, [0, 5, 1, 4, 7]),
  (3, [0, 1, 4, 6, 7]),
  (3, [1, 0, 5, 6, 7]),
  (86, [2, 4, 0, 5, 3]),
  (77, [2, 0, 4, 3, 6]),
  (77, [2, 0, 4, 3, 7]),
  (11, [2, 0, 3, 6, 5]),
  (11, [2, 0, 3, 7, 5]),
  (75, [2, 0, 3, 6, 7]),
  (86, [2, 4, 0, 5, 6]),
  (86, [2, 4, 0, 5, 7]),
  (77, [2, 0, 4, 6, 7]),
  (11, [2, 0, 6, 7, 5]),
  (3, [4, 0, 5, 3, 6]),
  (3, [4, 0, 5, 3, 7]),
  (1, [0, 4, 3, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (3, [4, 0, 5, 6, 7]),
  (86, [3, 5, 1, 4, 2]),
  (13, [2, 3, 1, 6, 4]),
  (13, [2, 3, 1, 7, 4]),
  (86, [1, 2, 3, 6, 5]),
  (86, [1, 2, 3, 7, 5]),
  (77, [2, 3, 1, 6, 7]),
  (76, [5, 2, 6, 1, 4]),
  (76, [5, 2, 7, 1, 4]),
  (3, [2, 6, 7, 1, 4]),
  (76, [2, 1, 5, 6, 7]),
  (13, [1, 5, 4, 3, 6]),
  (13, [1, 5, 4, 3, 7]),
  (1, [1, 3, 4, 6, 7]),
  (3, [1, 3, 5, 6, 7]),
  (3, [5, 1, 4, 6, 7]),
  (76, [2, 4, 5, 3, 6]),
  (76, [2, 4, 5, 3, 7]),
  (11, [2, 3, 6, 7, 4]),
  (11, [2, 3, 6, 7, 5]),
  (76, [2, 4, 5, 6, 7]),
  (1, [4, 5, 3, 6, 7])
]
theorem tagsOK269_5 : checkFootprintTags host269 5 tags269_5 = true := by decide +kernel
theorem tagLabelsOK269_5 : checkTagLabels models5 tags269_5 = true := by decide +kernel

def tags269_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (1197, [0, 2, 3, 1, 6, 4]),
  (1197, [0, 2, 3, 1, 7, 4]),
  (1182, [1, 2, 0, 3, 6, 5]),
  (1182, [1, 2, 0, 3, 7, 5]),
  (1118, [2, 1, 0, 3, 6, 7]),
  (3298, [0, 5, 2, 6, 1, 4]),
  (3298, [0, 5, 2, 7, 1, 4]),
  (1109, [0, 2, 6, 7, 1, 4]),
  (1110, [2, 1, 0, 5, 6, 7]),
  (94, [1, 4, 0, 5, 3, 6]),
  (94, [1, 4, 0, 5, 3, 7]),
  (13, [0, 1, 3, 4, 6, 7]),
  (11, [1, 0, 3, 5, 6, 7]),
  (30, [0, 5, 1, 4, 6, 7]),
  (1110, [2, 4, 0, 5, 3, 6]),
  (1110, [2, 4, 0, 5, 3, 7]),
  (1101, [2, 0, 4, 3, 6, 7]),
  (75, [2, 0, 3, 6, 7, 5]),
  (1110, [2, 4, 0, 5, 6, 7]),
  (3, [4, 0, 5, 3, 6, 7]),
  (1196, [2, 5, 1, 3, 4, 6]),
  (1196, [2, 5, 1, 3, 4, 7]),
  (77, [2, 3, 1, 6, 7, 4]),
  (1110, [2, 1, 3, 5, 6, 7]),
  (1108, [2, 5, 1, 4, 6, 7]),
  (13, [1, 5, 4, 3, 6, 7]),
  (1100, [2, 4, 5, 3, 6, 7])
]
theorem tagsOK269_6 : checkFootprintTags host269 6 tags269_6 = true := by decide +kernel
theorem tagLabelsOK269_6 : checkTagLabels models6 tags269_6 = true := by decide +kernel

theorem valueTagged269_0 : bTagged0 host269 tags269_4 tags269_5 tags269_6 = 1151642432217600000000000 := by decide +kernel
theorem valueTagged269_1 : bTagged1 host269 tags269_4 tags269_5 tags269_6 = 283830976512000000000000 := by decide +kernel
theorem valueTagged269_2 : bTagged2 host269 tags269_4 tags269_5 tags269_6 = -51013735968000000000000 := by decide +kernel
theorem valueTagged269_3 : bTagged3 host269 tags269_4 tags269_5 tags269_6 = 0 := by decide +kernel
theorem valueTagged269_4 : bTagged4 host269 tags269_4 tags269_5 tags269_6 = 0 := by decide +kernel
theorem valueTagged269_5 : bTagged5 host269 tags269_4 tags269_5 tags269_6 = -1255284261075879206774400 := by decide +kernel
theorem valueTagged269_6 : bTagged6 host269 tags269_4 tags269_5 tags269_6 = -845974571547104454355200 := by decide +kernel
theorem valueTagged269_7 : bTagged7 host269 tags269_4 tags269_5 tags269_6 = -1449455193651170782425600 := by decide +kernel
theorem valueTagged269_8 : bTagged8 host269 tags269_4 tags269_5 tags269_6 = -6523672412090939556355200 := by decide +kernel
theorem valueTagged269_9 : bTagged9 host269 tags269_4 tags269_5 tags269_6 = -575159366499234825427200 := by decide +kernel
theorem valueTagged269_10 : bTagged10 host269 tags269_4 tags269_5 tags269_6 = 4072452372058789346400000 := by decide +kernel
theorem valueTagged269_11 : bTagged11 host269 tags269_4 tags269_5 tags269_6 = -5174586706390227890380800 := by decide +kernel
theorem valueTagged269_12 : bTagged12 host269 tags269_4 tags269_5 tags269_6 = 1992567807911085991603200 := by decide +kernel
theorem valueTagged269_13 : bTagged13 host269 tags269_4 tags269_5 tags269_6 = 0 := by decide +kernel
theorem valueTagged269_14 : bTagged14 host269 tags269_4 tags269_5 tags269_6 = 1865926137622611657139200 := by decide +kernel
theorem valueTagged269_15 : bTagged15 host269 tags269_4 tags269_5 tags269_6 = 4709888324870675059209600 := by decide +kernel
theorem valueTagged269_16 : bTagged16 host269 tags269_4 tags269_5 tags269_6 = 1945811623929059540332800 := by decide +kernel
theorem valueTagged269_17 : bTagged17 host269 tags269_4 tags269_5 tags269_6 = -677400874935039497311680 := by decide +kernel
theorem valueTagged269_18 : bTagged18 host269 tags269_4 tags269_5 tags269_6 = 1463706890264325078539520 := by decide +kernel
theorem valueTagged269_19 : bTagged19 host269 tags269_4 tags269_5 tags269_6 = -991485042355764436184640 := by decide +kernel
end Erdos23Certificate103R1H8Core
