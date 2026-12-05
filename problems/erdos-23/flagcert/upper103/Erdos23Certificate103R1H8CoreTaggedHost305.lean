import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags305_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (13, [0, 2, 7, 1]),
  (11, [1, 0, 3, 4]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (13, [0, 1, 4, 5]),
  (11, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (13, [0, 1, 6, 5]),
  (3, [0, 1, 5, 7]),
  (3, [1, 0, 6, 7]),
  (11, [2, 0, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (11, [2, 0, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (11, [2, 0, 4, 7]),
  (3, [0, 2, 5, 6]),
  (13, [0, 2, 7, 5]),
  (3, [2, 0, 7, 6]),
  (1, [0, 5, 3, 4]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (1, [0, 5, 3, 6]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (1, [0, 5, 4, 6]),
  (1, [0, 5, 4, 7]),
  (0, [0, 4, 6, 7]),
  (1, [0, 5, 6, 7]),
  (30, [1, 2, 3, 4]),
  (3, [3, 1, 2, 5]),
  (13, [1, 3, 2, 6]),
  (13, [2, 3, 1, 7]),
  (3, [4, 1, 2, 5]),
  (13, [1, 4, 2, 6]),
  (13, [2, 4, 1, 7]),
  (1, [1, 6, 2, 5]),
  (1, [2, 7, 1, 5]),
  (12, [1, 2, 7, 6]),
  (3, [1, 3, 4, 5]),
  (11, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (3, [1, 3, 6, 5]),
  (1, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (3, [1, 4, 6, 5]),
  (1, [1, 4, 5, 7]),
  (3, [1, 4, 6, 7]),
  (1, [1, 6, 5, 7]),
  (3, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (11, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (3, [2, 3, 7, 5]),
  (3, [2, 3, 7, 6]),
  (1, [2, 4, 5, 6]),
  (3, [2, 4, 7, 5]),
  (3, [2, 4, 7, 6]),
  (1, [2, 7, 5, 6]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK305_4 : checkFootprintTags host305 4 tags305_4 = true := by decide +kernel
theorem tagLabelsOK305_4 : checkTagLabels models4 tags305_4 = true := by decide +kernel

def tags305_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [1, 2, 0, 3, 6]),
  (94, [2, 1, 0, 3, 7]),
  (94, [0, 4, 1, 2, 5]),
  (94, [1, 2, 0, 4, 6]),
  (94, [2, 1, 0, 4, 7]),
  (77, [0, 1, 6, 2, 5]),
  (77, [0, 2, 7, 1, 5]),
  (86, [1, 2, 0, 7, 6]),
  (77, [1, 0, 5, 3, 4]),
  (75, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (77, [1, 0, 5, 3, 6]),
  (13, [0, 1, 3, 5, 7]),
  (11, [1, 0, 3, 6, 7]),
  (77, [1, 0, 5, 4, 6]),
  (13, [0, 1, 4, 5, 7]),
  (11, [1, 0, 4, 6, 7]),
  (13, [0, 1, 6, 5, 7]),
  (77, [2, 0, 5, 3, 4]),
  (11, [2, 0, 3, 4, 6]),
  (75, [2, 0, 3, 4, 7]),
  (13, [0, 2, 3, 5, 6]),
  (77, [2, 0, 5, 3, 7]),
  (11, [2, 0, 3, 7, 6]),
  (13, [0, 2, 4, 5, 6]),
  (77, [2, 0, 5, 4, 7]),
  (11, [2, 0, 4, 7, 6]),
  (13, [0, 2, 7, 5, 6]),
  (1, [0, 5, 3, 4, 6]),
  (1, [0, 5, 3, 4, 7]),
  (0, [0, 3, 4, 6, 7]),
  (1, [0, 5, 3, 6, 7]),
  (1, [0, 5, 4, 6, 7]),
  (30, [1, 2, 3, 4, 5]),
  (94, [1, 2, 3, 4, 6]),
  (94, [2, 1, 3, 4, 7]),
  (13, [1, 3, 2, 6, 5]),
  (13, [2, 3, 1, 7, 5]),
  (86, [1, 2, 3, 7, 6]),
  (13, [1, 4, 2, 6, 5]),
  (13, [2, 4, 1, 7, 5]),
  (86, [1, 2, 4, 7, 6]),
  (12, [1, 2, 7, 6, 5]),
  (11, [1, 3, 4, 6, 5]),
  (3, [1, 3, 4, 5, 7]),
  (11, [1, 3, 4, 6, 7]),
  (3, [1, 3, 6, 5, 7]),
  (3, [1, 4, 6, 5, 7]),
  (3, [2, 3, 4, 5, 6]),
  (11, [2, 3, 4, 7, 5]),
  (11, [2, 3, 4, 7, 6]),
  (3, [2, 3, 7, 5, 6]),
  (3, [2, 4, 7, 5, 6]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK305_5 : checkFootprintTags host305 5 tags305_5 = true := by decide +kernel
theorem tagLabelsOK305_5 : checkTagLabels models5 tags305_5 = true := by decide +kernel

def tags305_6 : List (RootTag 8) := [
  (3302, [1, 2, 0, 5, 3, 4]),
  (1246, [1, 2, 0, 3, 4, 6]),
  (1246, [2, 1, 0, 3, 4, 7]),
  (1197, [0, 1, 3, 2, 6, 5]),
  (1197, [0, 2, 3, 1, 7, 5]),
  (1182, [1, 2, 0, 3, 7, 6]),
  (1197, [0, 1, 4, 2, 6, 5]),
  (1197, [0, 2, 4, 1, 7, 5]),
  (1182, [1, 2, 0, 4, 7, 6]),
  (1187, [0, 1, 2, 7, 6, 5]),
  (1101, [1, 0, 5, 3, 4, 6]),
  (77, [1, 0, 5, 3, 4, 7]),
  (75, [1, 0, 3, 4, 6, 7]),
  (77, [1, 0, 5, 3, 6, 7]),
  (77, [1, 0, 5, 4, 6, 7]),
  (77, [2, 0, 5, 3, 4, 6]),
  (1101, [2, 0, 5, 3, 4, 7]),
  (75, [2, 0, 3, 4, 7, 6]),
  (77, [2, 0, 5, 3, 7, 6]),
  (77, [2, 0, 5, 4, 7, 6]),
  (1, [0, 5, 3, 4, 6, 7]),
  (94, [1, 2, 3, 4, 6, 5]),
  (94, [2, 1, 3, 4, 7, 5]),
  (1182, [1, 2, 3, 4, 7, 6]),
  (86, [1, 2, 3, 7, 6, 5]),
  (86, [1, 2, 4, 7, 6, 5]),
  (11, [1, 3, 4, 6, 5, 7]),
  (11, [2, 3, 4, 7, 5, 6])
]
theorem tagsOK305_6 : checkFootprintTags host305 6 tags305_6 = true := by decide +kernel
theorem tagLabelsOK305_6 : checkTagLabels models6 tags305_6 = true := by decide +kernel

theorem valueTagged305_0 : bTagged0 host305 tags305_4 tags305_5 tags305_6 = 2390748318720000000000000 := by decide +kernel
theorem valueTagged305_1 : bTagged1 host305 tags305_4 tags305_5 tags305_6 = -180419690496000000000000 := by decide +kernel
theorem valueTagged305_2 : bTagged2 host305 tags305_4 tags305_5 tags305_6 = 37987931808000000000000 := by decide +kernel
theorem valueTagged305_3 : bTagged3 host305 tags305_4 tags305_5 tags305_6 = 1584993425114712888163680 := by decide +kernel
theorem valueTagged305_4 : bTagged4 host305 tags305_4 tags305_5 tags305_6 = 0 := by decide +kernel
theorem valueTagged305_5 : bTagged5 host305 tags305_4 tags305_5 tags305_6 = -5183611435565928608044800 := by decide +kernel
theorem valueTagged305_6 : bTagged6 host305 tags305_4 tags305_5 tags305_6 = -1136994155833845407500800 := by decide +kernel
theorem valueTagged305_7 : bTagged7 host305 tags305_4 tags305_5 tags305_6 = -170285498335285943270400 := by decide +kernel
theorem valueTagged305_8 : bTagged8 host305 tags305_4 tags305_5 tags305_6 = 0 := by decide +kernel
theorem valueTagged305_9 : bTagged9 host305 tags305_4 tags305_5 tags305_6 = 4194389099364145897305600 := by decide +kernel
theorem valueTagged305_10 : bTagged10 host305 tags305_4 tags305_5 tags305_6 = 3246116759424000000000000 := by decide +kernel
theorem valueTagged305_11 : bTagged11 host305 tags305_4 tags305_5 tags305_6 = 7480950363239024792217600 := by decide +kernel
theorem valueTagged305_12 : bTagged12 host305 tags305_4 tags305_5 tags305_6 = -8445451112484748691155200 := by decide +kernel
theorem valueTagged305_13 : bTagged13 host305 tags305_4 tags305_5 tags305_6 = 0 := by decide +kernel
theorem valueTagged305_14 : bTagged14 host305 tags305_4 tags305_5 tags305_6 = -1684181505435397931044800 := by decide +kernel
theorem valueTagged305_15 : bTagged15 host305 tags305_4 tags305_5 tags305_6 = 0 := by decide +kernel
theorem valueTagged305_16 : bTagged16 host305 tags305_4 tags305_5 tags305_6 = 0 := by decide +kernel
theorem valueTagged305_17 : bTagged17 host305 tags305_4 tags305_5 tags305_6 = -425308526141233803358080 := by decide +kernel
theorem valueTagged305_18 : bTagged18 host305 tags305_4 tags305_5 tags305_6 = 68522059691926944816000 := by decide +kernel
theorem valueTagged305_19 : bTagged19 host305 tags305_4 tags305_5 tags305_6 = -1835792060448052077244800 := by decide +kernel
end Erdos23Certificate103R1H8Core
