import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags290_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (13, [0, 2, 6, 1]),
  (13, [0, 1, 7, 2]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (11, [1, 0, 3, 7]),
  (30, [0, 5, 1, 4]),
  (13, [0, 4, 6, 1]),
  (13, [0, 1, 7, 4]),
  (3, [1, 0, 5, 6]),
  (11, [1, 0, 5, 7]),
  (3, [1, 0, 7, 6]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (30, [0, 6, 2, 4]),
  (3, [0, 2, 4, 7]),
  (3, [2, 0, 6, 5]),
  (1, [0, 2, 5, 7]),
  (3, [2, 0, 6, 7]),
  (3, [4, 0, 5, 3]),
  (3, [4, 0, 6, 3]),
  (1, [0, 4, 3, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (11, [4, 0, 5, 6]),
  (3, [4, 0, 5, 7]),
  (3, [4, 0, 6, 7]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (13, [2, 3, 1, 6]),
  (13, [1, 3, 2, 7]),
  (3, [5, 1, 4, 2]),
  (3, [6, 2, 4, 1]),
  (1, [1, 7, 2, 4]),
  (12, [1, 2, 6, 5]),
  (3, [1, 5, 7, 2]),
  (12, [1, 2, 6, 7]),
  (13, [1, 5, 4, 3]),
  (12, [1, 4, 6, 3]),
  (3, [1, 3, 7, 4]),
  (3, [1, 3, 5, 6]),
  (11, [1, 3, 5, 7]),
  (3, [1, 3, 7, 6]),
  (13, [4, 5, 1, 6]),
  (13, [1, 5, 4, 7]),
  (12, [1, 4, 6, 7]),
  (3, [1, 5, 7, 6]),
  (12, [2, 4, 5, 3]),
  (13, [2, 6, 4, 3]),
  (1, [2, 3, 4, 7]),
  (3, [2, 3, 6, 5]),
  (1, [2, 3, 5, 7]),
  (3, [2, 3, 6, 7]),
  (13, [4, 6, 2, 5]),
  (1, [4, 5, 2, 7]),
  (3, [6, 2, 4, 7]),
  (1, [2, 6, 5, 7]),
  (3, [4, 5, 6, 3]),
  (1, [4, 5, 3, 7]),
  (1, [4, 6, 3, 7]),
  (0, [3, 5, 6, 7]),
  (3, [4, 5, 6, 7])
]
theorem tagsOK290_4 : checkFootprintTags host290 4 tags290_4 = true := by decide +kernel
theorem tagLabelsOK290_4 : checkTagLabels models4 tags290_4 = true := by decide +kernel

def tags290_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [2, 1, 0, 3, 6]),
  (94, [1, 2, 0, 3, 7]),
  (94, [0, 5, 1, 4, 2]),
  (94, [0, 6, 2, 4, 1]),
  (77, [0, 1, 7, 2, 4]),
  (86, [1, 2, 0, 6, 5]),
  (77, [1, 0, 2, 5, 7]),
  (86, [1, 2, 0, 6, 7]),
  (94, [1, 4, 0, 5, 3]),
  (86, [1, 4, 0, 6, 3]),
  (77, [1, 0, 4, 3, 7]),
  (11, [1, 0, 3, 5, 6]),
  (75, [1, 0, 3, 5, 7]),
  (11, [1, 0, 3, 7, 6]),
  (94, [4, 1, 0, 5, 6]),
  (94, [1, 4, 0, 5, 7]),
  (86, [1, 4, 0, 6, 7]),
  (11, [1, 0, 5, 7, 6]),
  (86, [2, 4, 0, 5, 3]),
  (94, [2, 4, 0, 6, 3]),
  (13, [0, 2, 3, 4, 7]),
  (11, [2, 0, 3, 6, 5]),
  (3, [2, 0, 3, 5, 7]),
  (11, [2, 0, 3, 6, 7]),
  (94, [4, 2, 0, 6, 5]),
  (13, [0, 4, 5, 2, 7]),
  (30, [0, 6, 2, 4, 7]),
  (3, [2, 0, 6, 5, 7]),
  (11, [4, 0, 5, 6, 3]),
  (3, [4, 0, 5, 3, 7]),
  (3, [4, 0, 6, 3, 7]),
  (0, [0, 3, 5, 6, 7]),
  (11, [4, 0, 5, 6, 7]),
  (86, [3, 5, 1, 4, 2]),
  (86, [3, 6, 2, 4, 1]),
  (13, [1, 3, 2, 7, 4]),
  (86, [1, 2, 3, 6, 5]),
  (77, [1, 3, 2, 5, 7]),
  (86, [1, 2, 3, 6, 7]),
  (86, [5, 6, 4, 2, 1]),
  (13, [1, 5, 4, 7, 2]),
  (76, [6, 1, 7, 2, 4]),
  (76, [1, 2, 6, 5, 7]),
  (86, [1, 4, 5, 6, 3]),
  (77, [1, 5, 4, 3, 7]),
  (76, [1, 4, 6, 3, 7]),
  (11, [1, 3, 5, 7, 6]),
  (86, [1, 4, 5, 6, 7]),
  (86, [2, 4, 6, 5, 3]),
  (12, [2, 4, 5, 3, 7]),
  (13, [2, 6, 4, 3, 7]),
  (3, [2, 3, 6, 5, 7]),
  (13, [4, 6, 2, 5, 7]),
  (3, [4, 5, 6, 3, 7])
]
theorem tagsOK290_5 : checkFootprintTags host290 5 tags290_5 = true := by decide +kernel
theorem tagLabelsOK290_5 : checkTagLabels models5 tags290_5 = true := by decide +kernel

def tags290_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (3448, [0, 3, 6, 2, 4, 1]),
  (1197, [0, 1, 3, 2, 7, 4]),
  (1182, [1, 2, 0, 3, 6, 5]),
  (1118, [1, 2, 0, 3, 5, 7]),
  (1182, [1, 2, 0, 3, 6, 7]),
  (3448, [0, 5, 6, 4, 2, 1]),
  (1197, [0, 1, 5, 4, 7, 2]),
  (3298, [0, 6, 1, 7, 2, 4]),
  (1110, [1, 2, 0, 6, 5, 7]),
  (1182, [1, 4, 0, 5, 6, 3]),
  (1118, [1, 4, 0, 5, 3, 7]),
  (1110, [1, 4, 0, 6, 3, 7]),
  (75, [1, 0, 3, 5, 7, 6]),
  (1182, [1, 4, 0, 5, 6, 7]),
  (1182, [2, 4, 0, 6, 5, 3]),
  (86, [2, 4, 0, 5, 3, 7]),
  (94, [2, 4, 0, 6, 3, 7]),
  (11, [2, 0, 3, 6, 5, 7]),
  (94, [4, 2, 0, 6, 5, 7]),
  (11, [4, 0, 5, 6, 3, 7]),
  (3440, [1, 2, 4, 6, 5, 3]),
  (1187, [1, 3, 5, 4, 2, 7]),
  (1196, [1, 6, 2, 3, 4, 7]),
  (1110, [1, 2, 3, 6, 5, 7]),
  (1196, [1, 6, 4, 5, 2, 7]),
  (1110, [1, 4, 5, 6, 3, 7]),
  (86, [2, 4, 6, 5, 3, 7])
]
theorem tagsOK290_6 : checkFootprintTags host290 6 tags290_6 = true := by decide +kernel
theorem tagLabelsOK290_6 : checkTagLabels models6 tags290_6 = true := by decide +kernel

theorem valueTagged290_0 : bTagged0 host290 tags290_4 tags290_5 tags290_6 = 1705465911744000000000000 := by decide +kernel
theorem valueTagged290_1 : bTagged1 host290 tags290_4 tags290_5 tags290_6 = 239826173952000000000000 := by decide +kernel
theorem valueTagged290_2 : bTagged2 host290 tags290_4 tags290_5 tags290_6 = -236303114304000000000000 := by decide +kernel
theorem valueTagged290_3 : bTagged3 host290 tags290_4 tags290_5 tags290_6 = 0 := by decide +kernel
theorem valueTagged290_4 : bTagged4 host290 tags290_4 tags290_5 tags290_6 = 0 := by decide +kernel
theorem valueTagged290_5 : bTagged5 host290 tags290_4 tags290_5 tags290_6 = -1839579900788656274438400 := by decide +kernel
theorem valueTagged290_6 : bTagged6 host290 tags290_4 tags290_5 tags290_6 = 0 := by decide +kernel
theorem valueTagged290_7 : bTagged7 host290 tags290_4 tags290_5 tags290_6 = -493105505416247021616000 := by decide +kernel
theorem valueTagged290_8 : bTagged8 host290 tags290_4 tags290_5 tags290_6 = -1328202818700668722771200 := by decide +kernel
theorem valueTagged290_9 : bTagged9 host290 tags290_4 tags290_5 tags290_6 = 769916216185364199600000 := by decide +kernel
theorem valueTagged290_10 : bTagged10 host290 tags290_4 tags290_5 tags290_6 = -5016013459250634119520000 := by decide +kernel
theorem valueTagged290_11 : bTagged11 host290 tags290_4 tags290_5 tags290_6 = -2577758566673356082323200 := by decide +kernel
theorem valueTagged290_12 : bTagged12 host290 tags290_4 tags290_5 tags290_6 = -1540685916241467216998400 := by decide +kernel
theorem valueTagged290_13 : bTagged13 host290 tags290_4 tags290_5 tags290_6 = 10463494352366258541532800 := by decide +kernel
theorem valueTagged290_14 : bTagged14 host290 tags290_4 tags290_5 tags290_6 = -4780229045169360227990400 := by decide +kernel
theorem valueTagged290_15 : bTagged15 host290 tags290_4 tags290_5 tags290_6 = 0 := by decide +kernel
theorem valueTagged290_16 : bTagged16 host290 tags290_4 tags290_5 tags290_6 = 5179170779900124839078400 := by decide +kernel
theorem valueTagged290_17 : bTagged17 host290 tags290_4 tags290_5 tags290_6 = 76718439210830501418240 := by decide +kernel
theorem valueTagged290_18 : bTagged18 host290 tags290_4 tags290_5 tags290_6 = -888129723578830461794880 := by decide +kernel
theorem valueTagged290_19 : bTagged19 host290 tags290_4 tags290_5 tags290_6 = 207199861014677271432000 := by decide +kernel
end Erdos23Certificate103R1H8Core
