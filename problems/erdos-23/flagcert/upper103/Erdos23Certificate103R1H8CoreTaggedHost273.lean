import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags273_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (13, [0, 2, 6, 1]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (30, [0, 5, 1, 4]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (12, [0, 6, 7, 1]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (13, [0, 2, 6, 4]),
  (3, [0, 2, 4, 7]),
  (3, [2, 0, 6, 5]),
  (1, [0, 2, 5, 7]),
  (13, [2, 6, 7, 0]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (1, [0, 4, 3, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (1, [6, 7, 0, 3]),
  (3, [4, 0, 5, 6]),
  (3, [4, 0, 5, 7]),
  (12, [0, 6, 7, 4]),
  (1, [6, 7, 0, 5]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (13, [2, 3, 1, 6]),
  (3, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (1, [2, 6, 1, 4]),
  (0, [1, 2, 4, 7]),
  (12, [1, 2, 6, 5]),
  (1, [1, 5, 2, 7]),
  (3, [6, 2, 7, 1]),
  (13, [1, 5, 4, 3]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (12, [1, 6, 7, 3]),
  (3, [5, 1, 4, 6]),
  (3, [5, 1, 4, 7]),
  (1, [6, 7, 1, 4]),
  (12, [1, 6, 7, 5]),
  (12, [2, 4, 5, 3]),
  (3, [2, 3, 6, 4]),
  (1, [2, 3, 4, 7]),
  (3, [2, 3, 6, 5]),
  (1, [2, 3, 5, 7]),
  (13, [2, 6, 7, 3]),
  (12, [2, 4, 5, 6]),
  (1, [4, 5, 2, 7]),
  (3, [6, 2, 7, 4]),
  (3, [6, 2, 7, 5]),
  (1, [4, 5, 3, 6]),
  (1, [4, 5, 3, 7]),
  (1, [6, 7, 3, 4]),
  (1, [6, 7, 3, 5]),
  (12, [4, 6, 7, 5])
]
theorem tagsOK273_4 : checkFootprintTags host273 4 tags273_4 = true := by decide +kernel
theorem tagLabelsOK273_4 : checkTagLabels models4 tags273_4 = true := by decide +kernel

def tags273_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [2, 1, 0, 3, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (77, [0, 2, 6, 1, 4]),
  (11, [0, 1, 2, 4, 7]),
  (86, [1, 2, 0, 6, 5]),
  (13, [0, 1, 5, 2, 7]),
  (86, [0, 6, 2, 7, 1]),
  (94, [1, 4, 0, 5, 3]),
  (13, [0, 1, 3, 4, 6]),
  (13, [0, 1, 3, 4, 7]),
  (11, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (76, [1, 6, 7, 0, 3]),
  (30, [0, 5, 1, 4, 6]),
  (30, [0, 5, 1, 4, 7]),
  (76, [0, 6, 7, 1, 4]),
  (76, [1, 6, 7, 0, 5]),
  (86, [2, 4, 0, 5, 3]),
  (77, [2, 0, 4, 3, 6]),
  (13, [0, 2, 3, 4, 7]),
  (11, [2, 0, 3, 6, 5]),
  (3, [2, 0, 3, 5, 7]),
  (77, [2, 6, 7, 0, 3]),
  (86, [2, 4, 0, 5, 6]),
  (13, [0, 4, 5, 2, 7]),
  (86, [0, 6, 2, 7, 4]),
  (13, [2, 6, 7, 0, 5]),
  (3, [4, 0, 5, 3, 6]),
  (3, [4, 0, 5, 3, 7]),
  (12, [0, 6, 7, 4, 3]),
  (1, [6, 7, 0, 3, 5]),
  (76, [4, 6, 7, 0, 5]),
  (86, [3, 5, 1, 4, 2]),
  (13, [2, 3, 1, 6, 4]),
  (3, [3, 1, 2, 4, 7]),
  (86, [1, 2, 3, 6, 5]),
  (13, [1, 3, 2, 5, 7]),
  (86, [3, 6, 2, 7, 1]),
  (76, [5, 2, 6, 1, 4]),
  (3, [5, 1, 4, 2, 7]),
  (3, [6, 2, 7, 1, 4]),
  (76, [6, 1, 5, 2, 7]),
  (13, [1, 5, 4, 3, 6]),
  (13, [1, 5, 4, 3, 7]),
  (12, [1, 6, 7, 3, 4]),
  (76, [1, 6, 7, 3, 5]),
  (76, [5, 6, 7, 1, 4]),
  (76, [2, 4, 5, 3, 6]),
  (12, [2, 4, 5, 3, 7]),
  (13, [2, 6, 7, 3, 4]),
  (13, [2, 6, 7, 3, 5]),
  (76, [6, 4, 5, 2, 7]),
  (12, [4, 6, 7, 5, 3])
]
theorem tagsOK273_5 : checkFootprintTags host273 5 tags273_5 = true := by decide +kernel
theorem tagLabelsOK273_5 : checkTagLabels models5 tags273_5 = true := by decide +kernel

def tags273_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (1197, [0, 2, 3, 1, 6, 4]),
  (94, [0, 3, 1, 2, 4, 7]),
  (1182, [1, 2, 0, 3, 6, 5]),
  (94, [1, 2, 0, 3, 5, 7]),
  (3298, [2, 1, 6, 7, 0, 3]),
  (3298, [0, 5, 2, 6, 1, 4]),
  (94, [0, 5, 1, 4, 2, 7]),
  (1110, [0, 6, 2, 7, 1, 4]),
  (1196, [1, 6, 2, 0, 7, 5]),
  (94, [1, 4, 0, 5, 3, 6]),
  (94, [1, 4, 0, 5, 3, 7]),
  (1185, [0, 1, 6, 7, 3, 4]),
  (1100, [1, 6, 7, 0, 3, 5]),
  (3296, [0, 5, 6, 7, 1, 4]),
  (1110, [2, 4, 0, 5, 3, 6]),
  (86, [2, 4, 0, 5, 3, 7]),
  (1187, [2, 0, 6, 7, 4, 3]),
  (77, [2, 6, 7, 0, 3, 5]),
  (1196, [4, 6, 2, 0, 7, 5]),
  (76, [4, 6, 7, 0, 5, 3]),
  (1196, [2, 5, 1, 3, 4, 6]),
  (86, [3, 5, 1, 4, 2, 7]),
  (86, [3, 6, 2, 7, 1, 4]),
  (1196, [1, 6, 2, 3, 7, 5]),
  (1108, [5, 6, 2, 7, 1, 4]),
  (1185, [1, 5, 6, 7, 4, 3]),
  (1185, [2, 6, 4, 5, 7, 3])
]
theorem tagsOK273_6 : checkFootprintTags host273 6 tags273_6 = true := by decide +kernel
theorem tagLabelsOK273_6 : checkTagLabels models6 tags273_6 = true := by decide +kernel

theorem valueTagged273_0 : bTagged0 host273 tags273_4 tags273_5 tags273_6 = -2015731791936000000000000 := by decide +kernel
theorem valueTagged273_1 : bTagged1 host273 tags273_4 tags273_5 tags273_6 = 0 := by decide +kernel
theorem valueTagged273_2 : bTagged2 host273 tags273_4 tags273_5 tags273_6 = -517295001984000000000000 := by decide +kernel
theorem valueTagged273_3 : bTagged3 host273 tags273_4 tags273_5 tags273_6 = 0 := by decide +kernel
theorem valueTagged273_4 : bTagged4 host273 tags273_4 tags273_5 tags273_6 = 0 := by decide +kernel
theorem valueTagged273_5 : bTagged5 host273 tags273_4 tags273_5 tags273_6 = 0 := by decide +kernel
theorem valueTagged273_6 : bTagged6 host273 tags273_4 tags273_5 tags273_6 = -1598677337240369373283200 := by decide +kernel
theorem valueTagged273_7 : bTagged7 host273 tags273_4 tags273_5 tags273_6 = -4374234337826895811171200 := by decide +kernel
theorem valueTagged273_8 : bTagged8 host273 tags273_4 tags273_5 tags273_6 = 3029189063323447120536000 := by decide +kernel
theorem valueTagged273_9 : bTagged9 host273 tags273_4 tags273_5 tags273_6 = 10604488006228398016305600 := by decide +kernel
theorem valueTagged273_10 : bTagged10 host273 tags273_4 tags273_5 tags273_6 = 9511112165242621104000 := by decide +kernel
theorem valueTagged273_11 : bTagged11 host273 tags273_4 tags273_5 tags273_6 = -2528251929554351560358400 := by decide +kernel
theorem valueTagged273_12 : bTagged12 host273 tags273_4 tags273_5 tags273_6 = 1615145722279807918118400 := by decide +kernel
theorem valueTagged273_13 : bTagged13 host273 tags273_4 tags273_5 tags273_6 = 0 := by decide +kernel
theorem valueTagged273_14 : bTagged14 host273 tags273_4 tags273_5 tags273_6 = 1983400615974482385609600 := by decide +kernel
theorem valueTagged273_15 : bTagged15 host273 tags273_4 tags273_5 tags273_6 = -1412629201022318559619200 := by decide +kernel
theorem valueTagged273_16 : bTagged16 host273 tags273_4 tags273_5 tags273_6 = -4307687685671050398153600 := by decide +kernel
theorem valueTagged273_17 : bTagged17 host273 tags273_4 tags273_5 tags273_6 = -65448606751698839706240 := by decide +kernel
theorem valueTagged273_18 : bTagged18 host273 tags273_4 tags273_5 tags273_6 = -270459216687103439888640 := by decide +kernel
theorem valueTagged273_19 : bTagged19 host273 tags273_4 tags273_5 tags273_6 = -209469440936029117717440 := by decide +kernel
end Erdos23Certificate103R1H8Core
