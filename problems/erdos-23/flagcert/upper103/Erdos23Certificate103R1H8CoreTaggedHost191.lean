import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags191_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (11, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (13, [0, 1, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (3, [0, 1, 7, 4]),
  (30, [0, 5, 1, 6]),
  (13, [0, 1, 5, 7]),
  (11, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (3, [0, 2, 6, 3]),
  (3, [0, 2, 7, 3]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (13, [0, 2, 4, 7]),
  (30, [0, 5, 2, 6]),
  (13, [0, 2, 5, 7]),
  (11, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (12, [0, 3, 4, 6]),
  (12, [0, 3, 4, 7]),
  (3, [6, 0, 5, 3]),
  (1, [0, 7, 3, 5]),
  (3, [0, 6, 7, 3]),
  (3, [6, 0, 5, 4]),
  (1, [0, 7, 4, 5]),
  (3, [0, 6, 7, 4]),
  (13, [0, 6, 5, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (1, [1, 3, 2, 6]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (11, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (13, [1, 3, 4, 5]),
  (3, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (13, [1, 5, 6, 3]),
  (3, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (3, [5, 1, 6, 4]),
  (1, [1, 5, 4, 7]),
  (0, [1, 4, 6, 7]),
  (3, [5, 1, 6, 7]),
  (13, [2, 4, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (3, [5, 2, 6, 3]),
  (1, [2, 5, 3, 7]),
  (0, [2, 3, 6, 7]),
  (13, [2, 5, 6, 4]),
  (3, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (3, [5, 2, 6, 7]),
  (12, [3, 5, 6, 4]),
  (1, [3, 4, 5, 7]),
  (1, [3, 4, 6, 7]),
  (1, [5, 6, 3, 7]),
  (1, [5, 6, 4, 7])
]
theorem tagsOK191_4 : checkFootprintTags host191 4 tags191_4 = true := by decide +kernel
theorem tagLabelsOK191_4 : checkTagLabels models4 tags191_4 = true := by decide +kernel

def tags191_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (77, [0, 1, 3, 2, 6]),
  (77, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (77, [0, 2, 4, 1, 7]),
  (222, [0, 5, 1, 2, 6]),
  (94, [0, 5, 1, 2, 7]),
  (75, [0, 1, 2, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (86, [0, 3, 1, 4, 6]),
  (86, [0, 3, 1, 4, 7]),
  (94, [1, 6, 0, 5, 3]),
  (77, [1, 0, 7, 3, 5]),
  (77, [0, 1, 3, 6, 7]),
  (30, [0, 5, 1, 6, 4]),
  (13, [0, 1, 5, 7, 4]),
  (11, [0, 1, 6, 7, 4]),
  (94, [0, 5, 1, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (86, [0, 4, 2, 3, 6]),
  (86, [0, 4, 2, 3, 7]),
  (30, [0, 5, 2, 6, 3]),
  (13, [0, 2, 5, 7, 3]),
  (11, [0, 2, 6, 7, 3]),
  (94, [2, 6, 0, 5, 4]),
  (77, [2, 0, 7, 4, 5]),
  (77, [0, 2, 4, 6, 7]),
  (94, [0, 5, 2, 6, 7]),
  (76, [6, 3, 4, 0, 5]),
  (12, [0, 3, 4, 7, 5]),
  (76, [0, 3, 4, 6, 7]),
  (13, [0, 6, 5, 7, 3]),
  (13, [0, 6, 5, 7, 4]),
  (236, [1, 2, 4, 3, 5]),
  (13, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (77, [5, 1, 3, 2, 6]),
  (13, [1, 5, 2, 3, 7]),
  (1, [1, 3, 2, 6, 7]),
  (77, [5, 2, 4, 1, 6]),
  (13, [2, 5, 1, 4, 7]),
  (1, [2, 4, 1, 6, 7]),
  (11, [5, 1, 2, 6, 7]),
  (86, [3, 5, 1, 6, 4]),
  (13, [1, 3, 4, 5, 7]),
  (3, [3, 1, 4, 6, 7]),
  (13, [1, 5, 6, 3, 7]),
  (3, [5, 1, 6, 4, 7]),
  (86, [4, 5, 2, 6, 3]),
  (13, [2, 4, 3, 5, 7]),
  (3, [4, 2, 3, 6, 7]),
  (3, [5, 2, 6, 3, 7]),
  (13, [2, 5, 6, 4, 7]),
  (12, [3, 5, 6, 4, 7])
]
theorem tagsOK191_5 : checkFootprintTags host191 5 tags191_5 = true := by decide +kernel
theorem tagLabelsOK191_5 : checkTagLabels models5 tags191_5 = true := by decide +kernel

def tags191_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [0, 3, 4, 2, 1, 6]),
  (1260, [0, 3, 4, 2, 1, 7]),
  (3302, [0, 5, 1, 3, 2, 6]),
  (1197, [0, 1, 5, 2, 3, 7]),
  (1101, [0, 1, 3, 2, 6, 7]),
  (3302, [0, 5, 2, 4, 1, 6]),
  (1197, [0, 2, 5, 1, 4, 7]),
  (1101, [0, 2, 4, 1, 6, 7]),
  (1246, [0, 5, 1, 2, 6, 7]),
  (3298, [1, 6, 3, 4, 0, 5]),
  (1187, [1, 0, 3, 4, 7, 5]),
  (1110, [0, 3, 1, 4, 6, 7]),
  (1197, [0, 1, 5, 6, 3, 7]),
  (94, [0, 5, 1, 6, 7, 4]),
  (3298, [2, 6, 4, 3, 0, 5]),
  (1187, [2, 0, 4, 3, 7, 5]),
  (1110, [0, 4, 2, 3, 6, 7]),
  (94, [0, 5, 2, 6, 7, 3]),
  (1197, [0, 2, 5, 6, 4, 7]),
  (1185, [0, 6, 3, 4, 5, 7]),
  (1260, [5, 3, 4, 2, 1, 6]),
  (236, [1, 2, 4, 3, 5, 7]),
  (13, [3, 4, 2, 1, 6, 7]),
  (77, [5, 1, 3, 2, 6, 7]),
  (77, [5, 2, 4, 1, 6, 7]),
  (86, [3, 5, 1, 6, 4, 7]),
  (86, [4, 5, 2, 6, 3, 7])
]
theorem tagsOK191_6 : checkFootprintTags host191 6 tags191_6 = true := by decide +kernel
theorem tagLabelsOK191_6 : checkTagLabels models6 tags191_6 = true := by decide +kernel

theorem valueTagged191_0 : bTagged0 host191 tags191_4 tags191_5 tags191_6 = 2471795616614400000000000 := by decide +kernel
theorem valueTagged191_1 : bTagged1 host191 tags191_4 tags191_5 tags191_6 = 0 := by decide +kernel
theorem valueTagged191_2 : bTagged2 host191 tags191_4 tags191_5 tags191_6 = 28829460000000000000000 := by decide +kernel
theorem valueTagged191_3 : bTagged3 host191 tags191_4 tags191_5 tags191_6 = 323317249363460019590880 := by decide +kernel
theorem valueTagged191_4 : bTagged4 host191 tags191_4 tags191_5 tags191_6 = 0 := by decide +kernel
theorem valueTagged191_5 : bTagged5 host191 tags191_4 tags191_5 tags191_6 = 0 := by decide +kernel
theorem valueTagged191_6 : bTagged6 host191 tags191_4 tags191_5 tags191_6 = -654925718534752769817600 := by decide +kernel
theorem valueTagged191_7 : bTagged7 host191 tags191_4 tags191_5 tags191_6 = -14542817682850602349075200 := by decide +kernel
theorem valueTagged191_8 : bTagged8 host191 tags191_4 tags191_5 tags191_6 = 0 := by decide +kernel
theorem valueTagged191_9 : bTagged9 host191 tags191_4 tags191_5 tags191_6 = -1569292793850129042441600 := by decide +kernel
theorem valueTagged191_10 : bTagged10 host191 tags191_4 tags191_5 tags191_6 = -1241524722816000000000000 := by decide +kernel
theorem valueTagged191_11 : bTagged11 host191 tags191_4 tags191_5 tags191_6 = 17301043483236523154407680 := by decide +kernel
theorem valueTagged191_12 : bTagged12 host191 tags191_4 tags191_5 tags191_6 = -2766819299377142349331200 := by decide +kernel
theorem valueTagged191_13 : bTagged13 host191 tags191_4 tags191_5 tags191_6 = -1865438508161254535740800 := by decide +kernel
theorem valueTagged191_14 : bTagged14 host191 tags191_4 tags191_5 tags191_6 = 0 := by decide +kernel
theorem valueTagged191_15 : bTagged15 host191 tags191_4 tags191_5 tags191_6 = 0 := by decide +kernel
theorem valueTagged191_16 : bTagged16 host191 tags191_4 tags191_5 tags191_6 = 3952592274237447573964800 := by decide +kernel
theorem valueTagged191_17 : bTagged17 host191 tags191_4 tags191_5 tags191_6 = 658241835079115806224000 := by decide +kernel
theorem valueTagged191_18 : bTagged18 host191 tags191_4 tags191_5 tags191_6 = -321591054525156201267840 := by decide +kernel
theorem valueTagged191_19 : bTagged19 host191 tags191_4 tags191_5 tags191_6 = -1831638703413025720601280 := by decide +kernel
end Erdos23Certificate103R1H8Core
