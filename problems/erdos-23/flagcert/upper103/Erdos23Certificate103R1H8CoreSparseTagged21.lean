import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags21_4 : List (RootTag 8) := [
  (12, [0, 2, 3, 1]),
  (3, [0, 1, 4, 2]),
  (3, [0, 1, 5, 2]),
  (12, [0, 2, 6, 1]),
  (12, [0, 2, 7, 1]),
  (3, [0, 1, 4, 3]),
  (3, [0, 1, 5, 3]),
  (1, [0, 1, 3, 6]),
  (1, [0, 1, 3, 7]),
  (11, [0, 1, 4, 5]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (3, [0, 1, 5, 6]),
  (3, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (12, [0, 2, 3, 4]),
  (12, [0, 2, 3, 5]),
  (3, [2, 3, 6, 0]),
  (3, [2, 3, 7, 0]),
  (3, [0, 4, 5, 2]),
  (12, [0, 2, 6, 4]),
  (12, [0, 2, 7, 4]),
  (12, [0, 2, 6, 5]),
  (12, [0, 2, 7, 5]),
  (3, [2, 6, 7, 0]),
  (3, [0, 4, 5, 3]),
  (1, [0, 4, 3, 6]),
  (1, [0, 4, 3, 7]),
  (1, [0, 5, 3, 6]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (3, [0, 4, 5, 6]),
  (3, [0, 4, 5, 7]),
  (1, [0, 4, 6, 7]),
  (1, [0, 5, 6, 7]),
  (1, [2, 3, 1, 4]),
  (1, [2, 3, 1, 5]),
  (3, [2, 3, 6, 1]),
  (3, [2, 3, 7, 1]),
  (0, [1, 2, 4, 5]),
  (1, [2, 6, 1, 4]),
  (1, [2, 7, 1, 4]),
  (1, [2, 6, 1, 5]),
  (1, [2, 7, 1, 5]),
  (3, [2, 6, 7, 1]),
  (0, [1, 3, 4, 5]),
  (0, [1, 3, 4, 6]),
  (0, [1, 3, 4, 7]),
  (0, [1, 3, 5, 6]),
  (0, [1, 3, 5, 7]),
  (0, [1, 3, 6, 7]),
  (0, [1, 4, 5, 6]),
  (0, [1, 4, 5, 7]),
  (0, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (1, [2, 3, 4, 5]),
  (3, [2, 3, 6, 4]),
  (3, [2, 3, 7, 4]),
  (3, [2, 3, 6, 5]),
  (3, [2, 3, 7, 5]),
  (11, [2, 3, 6, 7]),
  (1, [2, 6, 4, 5]),
  (1, [2, 7, 4, 5]),
  (3, [2, 6, 7, 4]),
  (3, [2, 6, 7, 5]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK21_4 : checkFootprintTags host21 4 tags21_4 = true := by decide +kernel
theorem tagLabelsOK21_4 : checkTagLabels models4 tags21_4 = true := by decide +kernel

def tags21_5 : List (RootTag 8) := [
  (76, [0, 2, 3, 1, 4]),
  (76, [0, 2, 3, 1, 5]),
  (76, [2, 0, 1, 3, 6]),
  (76, [2, 0, 1, 3, 7]),
  (11, [0, 1, 4, 5, 2]),
  (76, [0, 2, 6, 1, 4]),
  (76, [0, 2, 7, 1, 4]),
  (76, [0, 2, 6, 1, 5]),
  (76, [0, 2, 7, 1, 5]),
  (76, [2, 0, 1, 6, 7]),
  (11, [0, 1, 4, 5, 3]),
  (3, [0, 1, 4, 3, 6]),
  (3, [0, 1, 4, 3, 7]),
  (3, [0, 1, 5, 3, 6]),
  (3, [0, 1, 5, 3, 7]),
  (1, [0, 1, 3, 6, 7]),
  (11, [0, 1, 4, 5, 6]),
  (11, [0, 1, 4, 5, 7]),
  (3, [0, 1, 4, 6, 7]),
  (3, [0, 1, 5, 6, 7]),
  (76, [0, 2, 3, 4, 5]),
  (76, [2, 0, 4, 3, 6]),
  (76, [2, 0, 4, 3, 7]),
  (76, [2, 0, 5, 3, 6]),
  (76, [2, 0, 5, 3, 7]),
  (11, [2, 3, 6, 7, 0]),
  (76, [0, 2, 6, 4, 5]),
  (76, [0, 2, 7, 4, 5]),
  (76, [2, 0, 4, 6, 7]),
  (76, [2, 0, 5, 6, 7]),
  (3, [0, 4, 5, 3, 6]),
  (3, [0, 4, 5, 3, 7]),
  (1, [0, 4, 3, 6, 7]),
  (1, [0, 5, 3, 6, 7]),
  (3, [0, 4, 5, 6, 7]),
  (1, [2, 3, 1, 4, 5]),
  (3, [2, 3, 6, 1, 4]),
  (3, [2, 3, 7, 1, 4]),
  (3, [2, 3, 6, 1, 5]),
  (3, [2, 3, 7, 1, 5]),
  (11, [2, 3, 6, 7, 1]),
  (1, [2, 6, 1, 4, 5]),
  (1, [2, 7, 1, 4, 5]),
  (3, [2, 6, 7, 1, 4]),
  (3, [2, 6, 7, 1, 5]),
  (0, [1, 3, 4, 5, 6]),
  (0, [1, 3, 4, 5, 7]),
  (0, [1, 3, 4, 6, 7]),
  (0, [1, 3, 5, 6, 7]),
  (0, [1, 4, 5, 6, 7]),
  (3, [2, 3, 6, 4, 5]),
  (3, [2, 3, 7, 4, 5]),
  (11, [2, 3, 6, 7, 4]),
  (11, [2, 3, 6, 7, 5]),
  (3, [2, 6, 7, 4, 5]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK21_5 : checkFootprintTags host21 5 tags21_5 = true := by decide +kernel
theorem tagLabelsOK21_5 : checkTagLabels models5 tags21_5 = true := by decide +kernel

def tags21_6 : List (RootTag 8) := [
  (1100, [0, 2, 3, 1, 4, 5]),
  (1108, [0, 2, 3, 6, 1, 4]),
  (1108, [0, 2, 3, 7, 1, 4]),
  (1108, [0, 2, 3, 6, 1, 5]),
  (1108, [0, 2, 3, 7, 1, 5]),
  (1100, [2, 0, 1, 3, 6, 7]),
  (1100, [0, 2, 6, 1, 4, 5]),
  (1100, [0, 2, 7, 1, 4, 5]),
  (1108, [0, 2, 6, 7, 1, 4]),
  (1108, [0, 2, 6, 7, 1, 5]),
  (11, [0, 1, 4, 5, 3, 6]),
  (11, [0, 1, 4, 5, 3, 7]),
  (3, [0, 1, 4, 3, 6, 7]),
  (3, [0, 1, 5, 3, 6, 7]),
  (11, [0, 1, 4, 5, 6, 7]),
  (1108, [0, 2, 3, 6, 4, 5]),
  (1108, [0, 2, 3, 7, 4, 5]),
  (1100, [2, 0, 4, 3, 6, 7]),
  (1100, [2, 0, 5, 3, 6, 7]),
  (1108, [0, 2, 6, 7, 4, 5]),
  (3, [0, 4, 5, 3, 6, 7]),
  (3, [2, 3, 6, 1, 4, 5]),
  (3, [2, 3, 7, 1, 4, 5]),
  (11, [2, 3, 6, 7, 1, 4]),
  (11, [2, 3, 6, 7, 1, 5]),
  (3, [2, 6, 7, 1, 4, 5]),
  (0, [1, 3, 4, 5, 6, 7]),
  (11, [2, 3, 6, 7, 4, 5])
]
theorem tagsOK21_6 : checkFootprintTags host21 6 tags21_6 = true := by decide +kernel
theorem tagLabelsOK21_6 : checkTagLabels models6 tags21_6 = true := by decide +kernel

theorem valueTagged21_0 : bTagged0 host21 tags21_4 tags21_5 tags21_6 = -16865997037977600000000000 := by decide +kernel
theorem valueTagged21_2 : bTagged2 host21 tags21_4 tags21_5 tags21_6 = 7016342860800000000000000 := by decide +kernel
theorem valueTagged21_3 : bTagged3 host21 tags21_4 tags21_5 tags21_6 = 0 := by decide +kernel
theorem valueTagged21_5 : bTagged5 host21 tags21_4 tags21_5 tags21_6 = -9161908205652479659680000 := by decide +kernel
theorem valueTagged21_6 : bTagged6 host21 tags21_4 tags21_5 tags21_6 = 0 := by decide +kernel
theorem valueTagged21_7 : bTagged7 host21 tags21_4 tags21_5 tags21_6 = 0 := by decide +kernel
theorem valueTagged21_8 : bTagged8 host21 tags21_4 tags21_5 tags21_6 = -26793352896806725414675200 := by decide +kernel
theorem valueTagged21_9 : bTagged9 host21 tags21_4 tags21_5 tags21_6 = 0 := by decide +kernel
theorem valueTagged21_10 : bTagged10 host21 tags21_4 tags21_5 tags21_6 = 0 := by decide +kernel
theorem valueTagged21_11 : bTagged11 host21 tags21_4 tags21_5 tags21_6 = 0 := by decide +kernel
theorem valueTagged21_12 : bTagged12 host21 tags21_4 tags21_5 tags21_6 = 0 := by decide +kernel
theorem valueTagged21_13 : bTagged13 host21 tags21_4 tags21_5 tags21_6 = 0 := by decide +kernel
theorem valueTagged21_14 : bTagged14 host21 tags21_4 tags21_5 tags21_6 = 0 := by decide +kernel
theorem valueTagged21_15 : bTagged15 host21 tags21_4 tags21_5 tags21_6 = 39248853286996026255283200 := by decide +kernel
theorem valueTagged21_16 : bTagged16 host21 tags21_4 tags21_5 tags21_6 = 0 := by decide +kernel
theorem valueTagged21_17 : bTagged17 host21 tags21_4 tags21_5 tags21_6 = 1484526586374358082519040 := by decide +kernel
theorem valueTagged21_18 : bTagged18 host21 tags21_4 tags21_5 tags21_6 = 4328760199385617473657600 := by decide +kernel
theorem valueTagged21_19 : bTagged19 host21 tags21_4 tags21_5 tags21_6 = 1842505117907783907957120 := by decide +kernel
end Erdos23Certificate103R1H8Core
