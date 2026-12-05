import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags151_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (1, [0, 1, 4, 7]),
  (13, [0, 1, 5, 6]),
  (13, [1, 5, 7, 0]),
  (13, [0, 6, 7, 1]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (3, [0, 2, 6, 3]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 2, 5, 6]),
  (13, [2, 5, 7, 0]),
  (13, [0, 6, 7, 2]),
  (1, [3, 4, 0, 5]),
  (12, [0, 3, 4, 6]),
  (1, [3, 4, 0, 7]),
  (1, [0, 6, 3, 5]),
  (1, [5, 7, 0, 3]),
  (3, [6, 0, 7, 3]),
  (1, [0, 6, 4, 5]),
  (1, [5, 7, 0, 4]),
  (3, [6, 0, 7, 4]),
  (13, [6, 7, 5, 0]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (1, [1, 3, 2, 6]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (3, [5, 1, 2, 6]),
  (11, [5, 1, 2, 7]),
  (1, [6, 7, 1, 2]),
  (13, [1, 3, 4, 5]),
  (3, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (3, [1, 3, 5, 6]),
  (13, [1, 5, 7, 3]),
  (12, [1, 6, 7, 3]),
  (1, [1, 5, 4, 6]),
  (3, [5, 1, 7, 4]),
  (1, [6, 7, 1, 4]),
  (13, [5, 7, 6, 1]),
  (13, [2, 4, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (1, [2, 5, 3, 6]),
  (3, [5, 2, 7, 3]),
  (1, [6, 7, 2, 3]),
  (3, [2, 4, 5, 6]),
  (13, [2, 5, 7, 4]),
  (12, [2, 6, 7, 4]),
  (13, [5, 7, 6, 2]),
  (1, [3, 4, 5, 6]),
  (12, [3, 5, 7, 4]),
  (12, [3, 6, 7, 4]),
  (3, [7, 5, 6, 3]),
  (3, [7, 5, 6, 4])
]
theorem tagsOK151_4 : checkFootprintTags host151 4 tags151_4 = true := by decide +kernel
theorem tagLabelsOK151_4 : checkTagLabels models4 tags151_4 = true := by decide +kernel

def tags151_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (77, [0, 1, 3, 2, 6]),
  (13, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (94, [0, 5, 1, 2, 6]),
  (94, [5, 0, 1, 2, 7]),
  (77, [0, 6, 7, 1, 2]),
  (77, [1, 3, 4, 0, 5]),
  (86, [0, 3, 1, 4, 6]),
  (13, [1, 3, 4, 0, 7]),
  (77, [1, 0, 6, 3, 5]),
  (77, [1, 5, 7, 0, 3]),
  (86, [1, 6, 0, 7, 3]),
  (13, [0, 1, 5, 6, 4]),
  (13, [1, 5, 7, 0, 4]),
  (13, [0, 6, 7, 1, 4]),
  (236, [0, 5, 7, 6, 1]),
  (77, [2, 4, 3, 0, 5]),
  (86, [0, 4, 2, 3, 6]),
  (13, [2, 4, 3, 0, 7]),
  (13, [0, 2, 5, 6, 3]),
  (13, [2, 5, 7, 0, 3]),
  (13, [0, 6, 7, 2, 3]),
  (77, [2, 0, 6, 4, 5]),
  (77, [2, 5, 7, 0, 4]),
  (86, [2, 6, 0, 7, 4]),
  (236, [0, 5, 7, 6, 2]),
  (12, [0, 3, 4, 6, 5]),
  (12, [3, 5, 7, 4, 0]),
  (76, [6, 3, 4, 0, 7]),
  (13, [6, 7, 5, 0, 3]),
  (13, [6, 7, 5, 0, 4]),
  (236, [1, 2, 4, 3, 5]),
  (13, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (13, [1, 5, 2, 3, 6]),
  (77, [5, 1, 3, 2, 7]),
  (12, [1, 6, 7, 3, 2]),
  (13, [2, 5, 1, 4, 6]),
  (77, [5, 2, 4, 1, 7]),
  (12, [2, 6, 7, 4, 1]),
  (77, [5, 7, 6, 1, 2]),
  (13, [1, 3, 4, 5, 6]),
  (86, [3, 5, 1, 7, 4]),
  (76, [3, 6, 7, 1, 4]),
  (86, [1, 7, 5, 6, 3]),
  (13, [5, 7, 6, 1, 4]),
  (13, [2, 4, 3, 5, 6]),
  (86, [4, 5, 2, 7, 3]),
  (76, [4, 6, 7, 2, 3]),
  (13, [5, 7, 6, 2, 3]),
  (86, [2, 7, 5, 6, 4]),
  (76, [7, 3, 4, 5, 6])
]
theorem tagsOK151_5 : checkFootprintTags host151 5 tags151_5 = true := by decide +kernel
theorem tagLabelsOK151_5 : checkTagLabels models5 tags151_5 = true := by decide +kernel

def tags151_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [0, 3, 4, 2, 1, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (1197, [0, 1, 5, 2, 3, 6]),
  (1197, [1, 5, 2, 0, 7, 3]),
  (1187, [0, 1, 6, 7, 3, 2]),
  (1197, [0, 2, 5, 1, 4, 6]),
  (1197, [2, 5, 1, 0, 7, 4]),
  (1187, [0, 2, 6, 7, 4, 1]),
  (3308, [0, 5, 7, 6, 1, 2]),
  (1187, [1, 0, 3, 4, 6, 5]),
  (1187, [1, 3, 5, 7, 4, 0]),
  (1196, [3, 6, 0, 1, 7, 4]),
  (1260, [1, 6, 7, 5, 0, 3]),
  (236, [0, 5, 7, 6, 1, 4]),
  (1187, [2, 0, 4, 3, 6, 5]),
  (1187, [2, 4, 5, 7, 3, 0]),
  (1196, [4, 6, 0, 2, 7, 3]),
  (236, [0, 5, 7, 6, 2, 3]),
  (1260, [2, 6, 7, 5, 0, 4]),
  (1185, [6, 7, 3, 4, 5, 0]),
  (236, [1, 2, 4, 3, 5, 6]),
  (1260, [5, 3, 4, 2, 1, 7]),
  (1185, [3, 4, 6, 7, 2, 1]),
  (1187, [5, 1, 7, 6, 3, 2]),
  (1187, [5, 2, 7, 6, 4, 1]),
  (1196, [3, 7, 5, 1, 6, 4]),
  (1196, [4, 7, 5, 2, 6, 3])
]
theorem tagsOK151_6 : checkFootprintTags host151 6 tags151_6 = true := by decide +kernel
theorem tagLabelsOK151_6 : checkTagLabels models6 tags151_6 = true := by decide +kernel

theorem valueTagged151_0 : bTagged0 host151 tags151_4 tags151_5 tags151_6 = -5079041575372800000000000 := by decide +kernel
theorem valueTagged151_1 : bTagged1 host151 tags151_4 tags151_5 tags151_6 = 0 := by decide +kernel
theorem valueTagged151_2 : bTagged2 host151 tags151_4 tags151_5 tags151_6 = -1598702212224000000000000 := by decide +kernel
theorem valueTagged151_3 : bTagged3 host151 tags151_4 tags151_5 tags151_6 = 0 := by decide +kernel
theorem valueTagged151_4 : bTagged4 host151 tags151_4 tags151_5 tags151_6 = 0 := by decide +kernel
theorem valueTagged151_5 : bTagged5 host151 tags151_4 tags151_5 tags151_6 = 0 := by decide +kernel
theorem valueTagged151_6 : bTagged6 host151 tags151_4 tags151_5 tags151_6 = 0 := by decide +kernel
theorem valueTagged151_7 : bTagged7 host151 tags151_4 tags151_5 tags151_6 = 0 := by decide +kernel
theorem valueTagged151_8 : bTagged8 host151 tags151_4 tags151_5 tags151_6 = 0 := by decide +kernel
theorem valueTagged151_9 : bTagged9 host151 tags151_4 tags151_5 tags151_6 = 15585259204829352380428800 := by decide +kernel
theorem valueTagged151_10 : bTagged10 host151 tags151_4 tags151_5 tags151_6 = -3596235919292340943257600 := by decide +kernel
theorem valueTagged151_11 : bTagged11 host151 tags151_4 tags151_5 tags151_6 = -28653841255340591226501120 := by decide +kernel
theorem valueTagged151_12 : bTagged12 host151 tags151_4 tags151_5 tags151_6 = 0 := by decide +kernel
theorem valueTagged151_13 : bTagged13 host151 tags151_4 tags151_5 tags151_6 = 23157109676258172921600000 := by decide +kernel
theorem valueTagged151_14 : bTagged14 host151 tags151_4 tags151_5 tags151_6 = 0 := by decide +kernel
theorem valueTagged151_15 : bTagged15 host151 tags151_4 tags151_5 tags151_6 = 0 := by decide +kernel
theorem valueTagged151_16 : bTagged16 host151 tags151_4 tags151_5 tags151_6 = 0 := by decide +kernel
theorem valueTagged151_17 : bTagged17 host151 tags151_4 tags151_5 tags151_6 = -1212253845934703920304640 := by decide +kernel
theorem valueTagged151_18 : bTagged18 host151 tags151_4 tags151_5 tags151_6 = 80156421006910934849280 := by decide +kernel
theorem valueTagged151_19 : bTagged19 host151 tags151_4 tags151_5 tags151_6 = 1259302988949814151312640 := by decide +kernel
end Erdos23Certificate103R1H8Core
