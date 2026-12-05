import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags348_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (30, [0, 3, 1, 6]),
  (3, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (13, [0, 1, 4, 6]),
  (3, [1, 0, 4, 7]),
  (13, [0, 1, 5, 6]),
  (3, [1, 0, 5, 7]),
  (13, [0, 6, 7, 1]),
  (11, [2, 0, 3, 4]),
  (11, [2, 0, 3, 5]),
  (30, [0, 3, 2, 6]),
  (3, [2, 0, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 2, 5, 6]),
  (3, [2, 0, 5, 7]),
  (13, [0, 6, 7, 2]),
  (0, [0, 3, 4, 5]),
  (3, [6, 0, 3, 4]),
  (0, [0, 3, 4, 7]),
  (3, [6, 0, 3, 5]),
  (0, [0, 3, 5, 7]),
  (11, [6, 0, 3, 7]),
  (1, [0, 6, 4, 5]),
  (0, [0, 4, 5, 7]),
  (3, [6, 0, 7, 4]),
  (3, [6, 0, 7, 5]),
  (30, [1, 2, 3, 4]),
  (30, [1, 2, 3, 5]),
  (11, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (30, [1, 2, 4, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (1, [6, 7, 1, 2]),
  (11, [1, 3, 4, 5]),
  (13, [1, 3, 6, 4]),
  (3, [1, 3, 4, 7]),
  (13, [1, 3, 6, 5]),
  (3, [1, 3, 5, 7]),
  (13, [3, 6, 7, 1]),
  (3, [1, 4, 5, 6]),
  (3, [1, 4, 5, 7]),
  (12, [1, 6, 7, 4]),
  (12, [1, 6, 7, 5]),
  (11, [2, 3, 4, 5]),
  (13, [2, 3, 6, 4]),
  (3, [2, 3, 4, 7]),
  (13, [2, 3, 6, 5]),
  (3, [2, 3, 5, 7]),
  (13, [3, 6, 7, 2]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (12, [2, 6, 7, 4]),
  (12, [2, 6, 7, 5]),
  (1, [3, 6, 4, 5]),
  (0, [3, 4, 5, 7]),
  (3, [6, 3, 7, 4]),
  (3, [6, 3, 7, 5]),
  (1, [6, 7, 4, 5])
]
theorem tagsOK348_4 : checkFootprintTags host348 4 tags348_4 = true := by decide +kernel
theorem tagLabelsOK348_4 : checkTagLabels models4 tags348_4 = true := by decide +kernel

def tags348_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (222, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (222, [1, 2, 0, 4, 5]),
  (94, [0, 4, 1, 2, 6]),
  (30, [0, 4, 1, 2, 7]),
  (94, [0, 5, 1, 2, 6]),
  (30, [0, 5, 1, 2, 7]),
  (77, [0, 6, 7, 1, 2]),
  (75, [1, 0, 3, 4, 5]),
  (94, [1, 6, 0, 3, 4]),
  (11, [1, 0, 3, 4, 7]),
  (94, [1, 6, 0, 3, 5]),
  (11, [1, 0, 3, 5, 7]),
  (94, [6, 1, 0, 3, 7]),
  (77, [1, 0, 6, 4, 5]),
  (11, [1, 0, 4, 5, 7]),
  (86, [1, 6, 0, 7, 4]),
  (86, [1, 6, 0, 7, 5]),
  (75, [2, 0, 3, 4, 5]),
  (94, [2, 6, 0, 3, 4]),
  (11, [2, 0, 3, 4, 7]),
  (94, [2, 6, 0, 3, 5]),
  (11, [2, 0, 3, 5, 7]),
  (94, [6, 2, 0, 3, 7]),
  (77, [2, 0, 6, 4, 5]),
  (11, [2, 0, 4, 5, 7]),
  (86, [2, 6, 0, 7, 4]),
  (86, [2, 6, 0, 7, 5]),
  (3, [6, 0, 3, 4, 5]),
  (0, [0, 3, 4, 5, 7]),
  (11, [6, 0, 3, 7, 4]),
  (11, [6, 0, 3, 7, 5]),
  (3, [6, 0, 7, 4, 5]),
  (222, [1, 2, 3, 4, 5]),
  (94, [3, 4, 1, 2, 6]),
  (30, [1, 2, 3, 4, 7]),
  (94, [3, 5, 1, 2, 6]),
  (30, [1, 2, 3, 5, 7]),
  (77, [3, 6, 7, 1, 2]),
  (30, [1, 2, 4, 5, 6]),
  (30, [1, 2, 4, 5, 7]),
  (76, [4, 6, 7, 1, 2]),
  (76, [5, 6, 7, 1, 2]),
  (77, [1, 3, 6, 4, 5]),
  (11, [1, 3, 4, 5, 7]),
  (86, [1, 6, 3, 7, 4]),
  (86, [1, 6, 3, 7, 5]),
  (76, [1, 6, 7, 4, 5]),
  (77, [2, 3, 6, 4, 5]),
  (11, [2, 3, 4, 5, 7]),
  (86, [2, 6, 3, 7, 4]),
  (86, [2, 6, 3, 7, 5]),
  (76, [2, 6, 7, 4, 5]),
  (3, [6, 3, 7, 4, 5])
]
theorem tagsOK348_5 : checkFootprintTags host348 5 tags348_5 = true := by decide +kernel
theorem tagLabelsOK348_5 : checkTagLabels models5 tags348_5 = true := by decide +kernel

def tags348_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (3576, [0, 3, 4, 1, 2, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (3576, [0, 3, 5, 1, 2, 6]),
  (222, [1, 2, 0, 3, 5, 7]),
  (3302, [0, 3, 6, 7, 1, 2]),
  (3302, [1, 2, 0, 6, 4, 5]),
  (222, [1, 2, 0, 4, 5, 7]),
  (3298, [0, 4, 6, 7, 1, 2]),
  (3298, [0, 5, 6, 7, 1, 2]),
  (1118, [1, 6, 0, 3, 4, 5]),
  (75, [1, 0, 3, 4, 5, 7]),
  (1182, [1, 6, 0, 3, 7, 4]),
  (1182, [1, 6, 0, 3, 7, 5]),
  (1110, [1, 6, 0, 7, 4, 5]),
  (1118, [2, 6, 0, 3, 4, 5]),
  (75, [2, 0, 3, 4, 5, 7]),
  (1182, [2, 6, 0, 3, 7, 4]),
  (1182, [2, 6, 0, 3, 7, 5]),
  (1110, [2, 6, 0, 7, 4, 5]),
  (11, [6, 0, 3, 7, 4, 5]),
  (3302, [1, 2, 3, 6, 4, 5]),
  (222, [1, 2, 3, 4, 5, 7]),
  (3298, [3, 4, 6, 7, 1, 2]),
  (3298, [3, 5, 6, 7, 1, 2]),
  (3296, [1, 2, 6, 7, 4, 5]),
  (1110, [1, 6, 3, 7, 4, 5]),
  (1110, [2, 6, 3, 7, 4, 5])
]
theorem tagsOK348_6 : checkFootprintTags host348 6 tags348_6 = true := by decide +kernel
theorem tagLabelsOK348_6 : checkTagLabels models6 tags348_6 = true := by decide +kernel

theorem valueTagged348_0 : bTagged0 host348 tags348_4 tags348_5 tags348_6 = 2092377791692800000000000 := by decide +kernel
theorem valueTagged348_1 : bTagged1 host348 tags348_4 tags348_5 tags348_6 = 195821371392000000000000 := by decide +kernel
theorem valueTagged348_2 : bTagged2 host348 tags348_4 tags348_5 tags348_6 = -272092781376000000000000 := by decide +kernel
theorem valueTagged348_3 : bTagged3 host348 tags348_4 tags348_5 tags348_6 = -575026909022937807437280 := by decide +kernel
theorem valueTagged348_4 : bTagged4 host348 tags348_4 tags348_5 tags348_6 = 0 := by decide +kernel
theorem valueTagged348_5 : bTagged5 host348 tags348_4 tags348_5 tags348_6 = -354941815943620093958400 := by decide +kernel
theorem valueTagged348_6 : bTagged6 host348 tags348_4 tags348_5 tags348_6 = 0 := by decide +kernel
theorem valueTagged348_7 : bTagged7 host348 tags348_4 tags348_5 tags348_6 = 0 := by decide +kernel
theorem valueTagged348_8 : bTagged8 host348 tags348_4 tags348_5 tags348_6 = 610299192135147664780800 := by decide +kernel
theorem valueTagged348_9 : bTagged9 host348 tags348_4 tags348_5 tags348_6 = -4790025374843408606668800 := by decide +kernel
theorem valueTagged348_10 : bTagged10 host348 tags348_4 tags348_5 tags348_6 = -170928046863314667705600 := by decide +kernel
theorem valueTagged348_11 : bTagged11 host348 tags348_4 tags348_5 tags348_6 = 0 := by decide +kernel
theorem valueTagged348_12 : bTagged12 host348 tags348_4 tags348_5 tags348_6 = 9971472826997110059609600 := by decide +kernel
theorem valueTagged348_13 : bTagged13 host348 tags348_4 tags348_5 tags348_6 = -132746342400000000000000 := by decide +kernel
theorem valueTagged348_14 : bTagged14 host348 tags348_4 tags348_5 tags348_6 = -9060442984558602947692800 := by decide +kernel
theorem valueTagged348_15 : bTagged15 host348 tags348_4 tags348_5 tags348_6 = 0 := by decide +kernel
theorem valueTagged348_16 : bTagged16 host348 tags348_4 tags348_5 tags348_6 = 1488744371818400602060800 := by decide +kernel
theorem valueTagged348_17 : bTagged17 host348 tags348_4 tags348_5 tags348_6 = -812827004118465745831680 := by decide +kernel
theorem valueTagged348_18 : bTagged18 host348 tags348_4 tags348_5 tags348_6 = 775718248924126900151040 := by decide +kernel
theorem valueTagged348_19 : bTagged19 host348 tags348_4 tags348_5 tags348_6 = 976369309383729869293440 := by decide +kernel
end Erdos23Certificate103R1H8Core
