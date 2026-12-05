import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags335_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (30, [0, 5, 1, 2]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (11, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (11, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (13, [1, 6, 7, 0]),
  (11, [2, 0, 3, 4]),
  (11, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (11, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [2, 0, 5, 6]),
  (3, [2, 0, 5, 7]),
  (12, [0, 6, 7, 2]),
  (0, [0, 3, 4, 5]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (1, [6, 7, 0, 3]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (1, [6, 7, 0, 4]),
  (1, [6, 7, 0, 5]),
  (30, [1, 2, 3, 4]),
  (30, [1, 2, 3, 5]),
  (13, [1, 3, 2, 6]),
  (3, [3, 1, 2, 7]),
  (30, [1, 2, 4, 5]),
  (13, [1, 4, 2, 6]),
  (3, [4, 1, 2, 7]),
  (13, [1, 5, 2, 6]),
  (3, [5, 1, 2, 7]),
  (3, [6, 1, 7, 2]),
  (11, [1, 3, 4, 5]),
  (11, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (11, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (13, [1, 6, 7, 3]),
  (11, [1, 4, 5, 6]),
  (3, [1, 4, 5, 7]),
  (13, [1, 6, 7, 4]),
  (13, [1, 6, 7, 5]),
  (11, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (3, [2, 3, 5, 6]),
  (3, [2, 3, 5, 7]),
  (12, [2, 6, 7, 3]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (12, [2, 6, 7, 4]),
  (12, [2, 6, 7, 5]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (1, [6, 7, 3, 4]),
  (1, [6, 7, 3, 5]),
  (1, [6, 7, 4, 5])
]
theorem tagsOK335_4 : checkFootprintTags host335 4 tags335_4 = true := by decide +kernel
theorem tagLabelsOK335_4 : checkTagLabels models4 tags335_4 = true := by decide +kernel

def tags335_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (94, [1, 2, 0, 3, 6]),
  (30, [0, 3, 1, 2, 7]),
  (222, [1, 2, 0, 4, 5]),
  (94, [1, 2, 0, 4, 6]),
  (30, [0, 4, 1, 2, 7]),
  (94, [1, 2, 0, 5, 6]),
  (30, [0, 5, 1, 2, 7]),
  (86, [0, 6, 1, 7, 2]),
  (75, [1, 0, 3, 4, 5]),
  (75, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (75, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (77, [1, 6, 7, 0, 3]),
  (75, [1, 0, 4, 5, 6]),
  (11, [1, 0, 4, 5, 7]),
  (77, [1, 6, 7, 0, 4]),
  (77, [1, 6, 7, 0, 5]),
  (75, [2, 0, 3, 4, 5]),
  (11, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (11, [2, 0, 3, 5, 6]),
  (11, [2, 0, 3, 5, 7]),
  (76, [2, 6, 7, 0, 3]),
  (11, [2, 0, 4, 5, 6]),
  (11, [2, 0, 4, 5, 7]),
  (76, [2, 6, 7, 0, 4]),
  (76, [2, 6, 7, 0, 5]),
  (0, [0, 3, 4, 5, 6]),
  (0, [0, 3, 4, 5, 7]),
  (1, [6, 7, 0, 3, 4]),
  (1, [6, 7, 0, 3, 5]),
  (1, [6, 7, 0, 4, 5]),
  (222, [1, 2, 3, 4, 5]),
  (94, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (94, [1, 2, 3, 5, 6]),
  (30, [1, 2, 3, 5, 7]),
  (86, [3, 6, 1, 7, 2]),
  (94, [1, 2, 4, 5, 6]),
  (30, [1, 2, 4, 5, 7]),
  (86, [4, 6, 1, 7, 2]),
  (86, [5, 6, 1, 7, 2]),
  (75, [1, 3, 4, 5, 6]),
  (11, [1, 3, 4, 5, 7]),
  (77, [1, 6, 7, 3, 4]),
  (77, [1, 6, 7, 3, 5]),
  (77, [1, 6, 7, 4, 5]),
  (11, [2, 3, 4, 5, 6]),
  (11, [2, 3, 4, 5, 7]),
  (76, [2, 6, 7, 3, 4]),
  (76, [2, 6, 7, 3, 5]),
  (76, [2, 6, 7, 4, 5]),
  (1, [6, 7, 3, 4, 5])
]
theorem tagsOK335_5 : checkFootprintTags host335 5 tags335_5 = true := by decide +kernel
theorem tagLabelsOK335_5 : checkTagLabels models5 tags335_5 = true := by decide +kernel

def tags335_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (1246, [1, 2, 0, 3, 4, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (1246, [1, 2, 0, 3, 5, 6]),
  (222, [1, 2, 0, 3, 5, 7]),
  (3298, [1, 2, 6, 7, 0, 3]),
  (1246, [1, 2, 0, 4, 5, 6]),
  (222, [1, 2, 0, 4, 5, 7]),
  (3298, [1, 2, 6, 7, 0, 4]),
  (3298, [1, 2, 6, 7, 0, 5]),
  (1099, [1, 0, 3, 4, 5, 6]),
  (75, [1, 0, 3, 4, 5, 7]),
  (1101, [1, 6, 7, 0, 3, 4]),
  (1101, [1, 6, 7, 0, 3, 5]),
  (1101, [1, 6, 7, 0, 4, 5]),
  (75, [2, 0, 3, 4, 5, 6]),
  (75, [2, 0, 3, 4, 5, 7]),
  (1100, [2, 6, 7, 0, 3, 4]),
  (1100, [2, 6, 7, 0, 3, 5]),
  (1100, [2, 6, 7, 0, 4, 5]),
  (1, [6, 7, 0, 3, 4, 5]),
  (1246, [1, 2, 3, 4, 5, 6]),
  (222, [1, 2, 3, 4, 5, 7]),
  (3298, [1, 2, 6, 7, 3, 4]),
  (3298, [1, 2, 6, 7, 3, 5]),
  (3298, [1, 2, 6, 7, 4, 5]),
  (1101, [1, 6, 7, 3, 4, 5]),
  (1100, [2, 6, 7, 3, 4, 5])
]
theorem tagsOK335_6 : checkFootprintTags host335 6 tags335_6 = true := by decide +kernel
theorem tagLabelsOK335_6 : checkTagLabels models6 tags335_6 = true := by decide +kernel

theorem valueTagged335_0 : bTagged0 host335 tags335_4 tags335_5 tags335_6 = 5762514814387200000000000 := by decide +kernel
theorem valueTagged335_1 : bTagged1 host335 tags335_4 tags335_5 tags335_6 = 105611526144000000000000 := by decide +kernel
theorem valueTagged335_2 : bTagged2 host335 tags335_4 tags335_5 tags335_6 = -2134119529728000000000000 := by decide +kernel
theorem valueTagged335_3 : bTagged3 host335 tags335_4 tags335_5 tags335_6 = 1012201367483869813656960 := by decide +kernel
theorem valueTagged335_4 : bTagged4 host335 tags335_4 tags335_5 tags335_6 = 0 := by decide +kernel
theorem valueTagged335_5 : bTagged5 host335 tags335_4 tags335_5 tags335_6 = -7089696617804596918425600 := by decide +kernel
theorem valueTagged335_6 : bTagged6 host335 tags335_4 tags335_5 tags335_6 = 0 := by decide +kernel
theorem valueTagged335_7 : bTagged7 host335 tags335_4 tags335_5 tags335_6 = -2326104966506127868224000 := by decide +kernel
theorem valueTagged335_8 : bTagged8 host335 tags335_4 tags335_5 tags335_6 = 0 := by decide +kernel
theorem valueTagged335_9 : bTagged9 host335 tags335_4 tags335_5 tags335_6 = 0 := by decide +kernel
theorem valueTagged335_10 : bTagged10 host335 tags335_4 tags335_5 tags335_6 = -1020325701154798036569600 := by decide +kernel
theorem valueTagged335_11 : bTagged11 host335 tags335_4 tags335_5 tags335_6 = 0 := by decide +kernel
theorem valueTagged335_12 : bTagged12 host335 tags335_4 tags335_5 tags335_6 = 6390028439139283471987200 := by decide +kernel
theorem valueTagged335_13 : bTagged13 host335 tags335_4 tags335_5 tags335_6 = 8740943895325239417600 := by decide +kernel
theorem valueTagged335_14 : bTagged14 host335 tags335_4 tags335_5 tags335_6 = -156430197903263930035200 := by decide +kernel
theorem valueTagged335_15 : bTagged15 host335 tags335_4 tags335_5 tags335_6 = -3630807370136962745625600 := by decide +kernel
theorem valueTagged335_16 : bTagged16 host335 tags335_4 tags335_5 tags335_6 = -707772307276800000000000 := by decide +kernel
theorem valueTagged335_17 : bTagged17 host335 tags335_4 tags335_5 tags335_6 = 1265163344337896573427840 := by decide +kernel
theorem valueTagged335_18 : bTagged18 host335 tags335_4 tags335_5 tags335_6 = -215349086029633318540800 := by decide +kernel
theorem valueTagged335_19 : bTagged19 host335 tags335_4 tags335_5 tags335_6 = -883522739523971685657600 := by decide +kernel
end Erdos23Certificate103R1H8Core
