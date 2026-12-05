import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags236_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (11, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (3, [1, 0, 3, 6]),
  (30, [0, 3, 1, 7]),
  (11, [0, 1, 4, 5]),
  (13, [0, 4, 6, 1]),
  (11, [0, 1, 4, 7]),
  (13, [0, 5, 6, 1]),
  (11, [0, 1, 5, 7]),
  (3, [0, 1, 7, 6]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (30, [0, 3, 2, 7]),
  (11, [0, 2, 4, 5]),
  (13, [0, 4, 6, 2]),
  (11, [0, 2, 4, 7]),
  (13, [0, 5, 6, 2]),
  (11, [0, 2, 5, 7]),
  (3, [0, 2, 7, 6]),
  (3, [0, 4, 5, 3]),
  (3, [4, 0, 6, 3]),
  (13, [0, 7, 3, 4]),
  (3, [5, 0, 6, 3]),
  (13, [0, 7, 3, 5]),
  (3, [7, 0, 3, 6]),
  (30, [0, 6, 4, 5]),
  (11, [0, 4, 5, 7]),
  (13, [0, 4, 6, 7]),
  (13, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (11, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (1, [4, 6, 1, 2]),
  (0, [1, 2, 4, 7]),
  (1, [5, 6, 1, 2]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (1, [1, 3, 4, 5]),
  (12, [1, 4, 6, 3]),
  (3, [3, 1, 7, 4]),
  (12, [1, 5, 6, 3]),
  (3, [3, 1, 7, 5]),
  (3, [3, 1, 7, 6]),
  (3, [6, 4, 5, 1]),
  (0, [1, 4, 5, 7]),
  (1, [4, 6, 1, 7]),
  (1, [5, 6, 1, 7]),
  (1, [2, 3, 4, 5]),
  (12, [2, 4, 6, 3]),
  (3, [3, 2, 7, 4]),
  (12, [2, 5, 6, 3]),
  (3, [3, 2, 7, 5]),
  (3, [3, 2, 7, 6]),
  (3, [6, 4, 5, 2]),
  (0, [2, 4, 5, 7]),
  (1, [4, 6, 2, 7]),
  (1, [5, 6, 2, 7]),
  (3, [6, 4, 5, 3]),
  (1, [3, 7, 4, 5]),
  (12, [3, 4, 6, 7]),
  (12, [3, 5, 6, 7]),
  (3, [6, 4, 5, 7])
]
theorem tagsOK236_4 : checkFootprintTags host236 4 tags236_4 = true := by decide +kernel
theorem tagLabelsOK236_4 : checkTagLabels models4 tags236_4 = true := by decide +kernel

def tags236_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (222, [0, 3, 1, 2, 7]),
  (75, [0, 1, 2, 4, 5]),
  (77, [0, 4, 6, 1, 2]),
  (75, [0, 1, 2, 4, 7]),
  (77, [0, 5, 6, 1, 2]),
  (75, [0, 1, 2, 5, 7]),
  (11, [0, 1, 2, 7, 6]),
  (77, [0, 1, 3, 4, 5]),
  (86, [1, 4, 0, 6, 3]),
  (94, [0, 3, 1, 7, 4]),
  (86, [1, 5, 0, 6, 3]),
  (94, [0, 3, 1, 7, 5]),
  (30, [0, 3, 1, 7, 6]),
  (94, [0, 6, 4, 5, 1]),
  (75, [0, 1, 4, 5, 7]),
  (77, [0, 4, 6, 1, 7]),
  (77, [0, 5, 6, 1, 7]),
  (77, [0, 2, 3, 4, 5]),
  (86, [2, 4, 0, 6, 3]),
  (94, [0, 3, 2, 7, 4]),
  (86, [2, 5, 0, 6, 3]),
  (94, [0, 3, 2, 7, 5]),
  (30, [0, 3, 2, 7, 6]),
  (94, [0, 6, 4, 5, 2]),
  (75, [0, 2, 4, 5, 7]),
  (77, [0, 4, 6, 2, 7]),
  (77, [0, 5, 6, 2, 7]),
  (30, [0, 6, 4, 5, 3]),
  (77, [0, 7, 3, 4, 5]),
  (86, [4, 7, 0, 3, 6]),
  (86, [5, 7, 0, 3, 6]),
  (94, [0, 6, 4, 5, 7]),
  (3, [3, 1, 2, 4, 5]),
  (76, [3, 4, 6, 1, 2]),
  (11, [3, 1, 2, 7, 4]),
  (76, [3, 5, 6, 1, 2]),
  (11, [3, 1, 2, 7, 5]),
  (11, [3, 1, 2, 7, 6]),
  (3, [6, 4, 5, 1, 2]),
  (0, [1, 2, 4, 5, 7]),
  (1, [4, 6, 1, 2, 7]),
  (1, [5, 6, 1, 2, 7]),
  (76, [6, 1, 3, 4, 5]),
  (3, [3, 1, 7, 4, 5]),
  (76, [3, 4, 6, 1, 7]),
  (76, [3, 5, 6, 1, 7]),
  (3, [6, 4, 5, 1, 7]),
  (76, [6, 2, 3, 4, 5]),
  (3, [3, 2, 7, 4, 5]),
  (76, [3, 4, 6, 2, 7]),
  (76, [3, 5, 6, 2, 7]),
  (3, [6, 4, 5, 2, 7]),
  (76, [6, 3, 7, 4, 5])
]
theorem tagsOK236_5 : checkFootprintTags host236 5 tags236_5 = true := by decide +kernel
theorem tagLabelsOK236_5 : checkTagLabels models5 tags236_5 = true := by decide +kernel

def tags236_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (3298, [0, 3, 4, 6, 1, 2]),
  (1246, [0, 3, 1, 2, 7, 4]),
  (3298, [0, 3, 5, 6, 1, 2]),
  (1246, [0, 3, 1, 2, 7, 5]),
  (222, [0, 3, 1, 2, 7, 6]),
  (1118, [0, 6, 4, 5, 1, 2]),
  (1099, [0, 1, 2, 4, 5, 7]),
  (1101, [0, 4, 6, 1, 2, 7]),
  (1101, [0, 5, 6, 1, 2, 7]),
  (3298, [0, 6, 1, 3, 4, 5]),
  (1118, [0, 3, 1, 7, 4, 5]),
  (3298, [0, 3, 4, 6, 1, 7]),
  (3298, [0, 3, 5, 6, 1, 7]),
  (1118, [0, 6, 4, 5, 1, 7]),
  (3298, [0, 6, 2, 3, 4, 5]),
  (1118, [0, 3, 2, 7, 4, 5]),
  (3298, [0, 3, 4, 6, 2, 7]),
  (3298, [0, 3, 5, 6, 2, 7]),
  (1118, [0, 6, 4, 5, 2, 7]),
  (3298, [0, 6, 7, 3, 4, 5]),
  (1108, [3, 6, 4, 5, 1, 2]),
  (11, [3, 1, 2, 7, 4, 5]),
  (1100, [3, 4, 6, 1, 2, 7]),
  (1100, [3, 5, 6, 1, 2, 7]),
  (3, [6, 4, 5, 1, 2, 7]),
  (1108, [3, 6, 4, 5, 1, 7]),
  (1108, [3, 6, 4, 5, 2, 7])
]
theorem tagsOK236_6 : checkFootprintTags host236 6 tags236_6 = true := by decide +kernel
theorem tagLabelsOK236_6 : checkTagLabels models6 tags236_6 = true := by decide +kernel

theorem valueTagged236_0 : bTagged0 host236 tags236_4 tags236_5 tags236_6 = 3765638742105600000000000 := by decide +kernel
theorem valueTagged236_1 : bTagged1 host236 tags236_4 tags236_5 tags236_6 = 239826173952000000000000 := by decide +kernel
theorem valueTagged236_2 : bTagged2 host236 tags236_4 tags236_5 tags236_6 = -2527213076640000000000000 := by decide +kernel
theorem valueTagged236_3 : bTagged3 host236 tags236_4 tags236_5 tags236_6 = -878243195977503339422880 := by decide +kernel
theorem valueTagged236_4 : bTagged4 host236 tags236_4 tags236_5 tags236_6 = 0 := by decide +kernel
theorem valueTagged236_5 : bTagged5 host236 tags236_4 tags236_5 tags236_6 = -2126396904824933571628800 := by decide +kernel
theorem valueTagged236_6 : bTagged6 host236 tags236_4 tags236_5 tags236_6 = 0 := by decide +kernel
theorem valueTagged236_7 : bTagged7 host236 tags236_4 tags236_5 tags236_6 = -2948919741290026498752000 := by decide +kernel
theorem valueTagged236_8 : bTagged8 host236 tags236_4 tags236_5 tags236_6 = 559059785646356248041600 := by decide +kernel
theorem valueTagged236_9 : bTagged9 host236 tags236_4 tags236_5 tags236_6 = 0 := by decide +kernel
theorem valueTagged236_10 : bTagged10 host236 tags236_4 tags236_5 tags236_6 = -3899839205673607849862400 := by decide +kernel
theorem valueTagged236_11 : bTagged11 host236 tags236_4 tags236_5 tags236_6 = 0 := by decide +kernel
theorem valueTagged236_12 : bTagged12 host236 tags236_4 tags236_5 tags236_6 = 6731590841004253586860800 := by decide +kernel
theorem valueTagged236_13 : bTagged13 host236 tags236_4 tags236_5 tags236_6 = 0 := by decide +kernel
theorem valueTagged236_14 : bTagged14 host236 tags236_4 tags236_5 tags236_6 = 0 := by decide +kernel
theorem valueTagged236_15 : bTagged15 host236 tags236_4 tags236_5 tags236_6 = 2237148099603487416960000 := by decide +kernel
theorem valueTagged236_16 : bTagged16 host236 tags236_4 tags236_5 tags236_6 = -807008889945600000000000 := by decide +kernel
theorem valueTagged236_17 : bTagged17 host236 tags236_4 tags236_5 tags236_6 = 1267379925430721424708480 := by decide +kernel
theorem valueTagged236_18 : bTagged18 host236 tags236_4 tags236_5 tags236_6 = -267918442808793189148800 := by decide +kernel
theorem valueTagged236_19 : bTagged19 host236 tags236_4 tags236_5 tags236_6 = -1403387088477967561000320 := by decide +kernel
end Erdos23Certificate103R1H8Core
