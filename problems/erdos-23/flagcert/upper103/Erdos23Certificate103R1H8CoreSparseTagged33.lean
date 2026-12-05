import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags33_4 : List (RootTag 8) := [
  (11, [0, 1, 2, 3]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [0, 1, 3, 4]),
  (11, [0, 1, 3, 5]),
  (3, [0, 1, 3, 6]),
  (3, [0, 1, 3, 7]),
  (11, [0, 1, 4, 5]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (3, [0, 1, 5, 6]),
  (3, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (11, [0, 2, 3, 4]),
  (11, [0, 2, 3, 5]),
  (3, [0, 2, 3, 6]),
  (3, [0, 2, 3, 7]),
  (11, [0, 2, 4, 5]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (11, [0, 3, 4, 5]),
  (3, [0, 3, 4, 6]),
  (3, [0, 3, 4, 7]),
  (3, [0, 3, 5, 6]),
  (3, [0, 3, 5, 7]),
  (1, [0, 3, 6, 7]),
  (3, [0, 4, 5, 6]),
  (3, [0, 4, 5, 7]),
  (1, [0, 4, 6, 7]),
  (1, [0, 5, 6, 7]),
  (0, [1, 2, 3, 4]),
  (0, [1, 2, 3, 5]),
  (0, [1, 2, 3, 6]),
  (0, [1, 2, 3, 7]),
  (0, [1, 2, 4, 5]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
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
  (0, [2, 3, 4, 5]),
  (0, [2, 3, 4, 6]),
  (0, [2, 3, 4, 7]),
  (0, [2, 3, 5, 6]),
  (0, [2, 3, 5, 7]),
  (0, [2, 3, 6, 7]),
  (0, [2, 4, 5, 6]),
  (0, [2, 4, 5, 7]),
  (0, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK33_4 : checkFootprintTags host33 4 tags33_4 = true := by decide +kernel
theorem tagLabelsOK33_4 : checkTagLabels models4 tags33_4 = true := by decide +kernel

def tags33_5 : List (RootTag 8) := [
  (75, [0, 1, 2, 3, 4]),
  (75, [0, 1, 2, 3, 5]),
  (11, [0, 1, 2, 3, 6]),
  (11, [0, 1, 2, 3, 7]),
  (75, [0, 1, 2, 4, 5]),
  (11, [0, 1, 2, 4, 6]),
  (11, [0, 1, 2, 4, 7]),
  (11, [0, 1, 2, 5, 6]),
  (11, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (75, [0, 1, 3, 4, 5]),
  (11, [0, 1, 3, 4, 6]),
  (11, [0, 1, 3, 4, 7]),
  (11, [0, 1, 3, 5, 6]),
  (11, [0, 1, 3, 5, 7]),
  (3, [0, 1, 3, 6, 7]),
  (11, [0, 1, 4, 5, 6]),
  (11, [0, 1, 4, 5, 7]),
  (3, [0, 1, 4, 6, 7]),
  (3, [0, 1, 5, 6, 7]),
  (75, [0, 2, 3, 4, 5]),
  (11, [0, 2, 3, 4, 6]),
  (11, [0, 2, 3, 4, 7]),
  (11, [0, 2, 3, 5, 6]),
  (11, [0, 2, 3, 5, 7]),
  (3, [0, 2, 3, 6, 7]),
  (11, [0, 2, 4, 5, 6]),
  (11, [0, 2, 4, 5, 7]),
  (3, [0, 2, 4, 6, 7]),
  (3, [0, 2, 5, 6, 7]),
  (11, [0, 3, 4, 5, 6]),
  (11, [0, 3, 4, 5, 7]),
  (3, [0, 3, 4, 6, 7]),
  (3, [0, 3, 5, 6, 7]),
  (3, [0, 4, 5, 6, 7]),
  (0, [1, 2, 3, 4, 5]),
  (0, [1, 2, 3, 4, 6]),
  (0, [1, 2, 3, 4, 7]),
  (0, [1, 2, 3, 5, 6]),
  (0, [1, 2, 3, 5, 7]),
  (0, [1, 2, 3, 6, 7]),
  (0, [1, 2, 4, 5, 6]),
  (0, [1, 2, 4, 5, 7]),
  (0, [1, 2, 4, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (0, [1, 3, 4, 5, 6]),
  (0, [1, 3, 4, 5, 7]),
  (0, [1, 3, 4, 6, 7]),
  (0, [1, 3, 5, 6, 7]),
  (0, [1, 4, 5, 6, 7]),
  (0, [2, 3, 4, 5, 6]),
  (0, [2, 3, 4, 5, 7]),
  (0, [2, 3, 4, 6, 7]),
  (0, [2, 3, 5, 6, 7]),
  (0, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK33_5 : checkFootprintTags host33 5 tags33_5 = true := by decide +kernel
theorem tagLabelsOK33_5 : checkTagLabels models5 tags33_5 = true := by decide +kernel

def tags33_6 : List (RootTag 8) := [
  (1099, [0, 1, 2, 3, 4, 5]),
  (75, [0, 1, 2, 3, 4, 6]),
  (75, [0, 1, 2, 3, 4, 7]),
  (75, [0, 1, 2, 3, 5, 6]),
  (75, [0, 1, 2, 3, 5, 7]),
  (11, [0, 1, 2, 3, 6, 7]),
  (75, [0, 1, 2, 4, 5, 6]),
  (75, [0, 1, 2, 4, 5, 7]),
  (11, [0, 1, 2, 4, 6, 7]),
  (11, [0, 1, 2, 5, 6, 7]),
  (75, [0, 1, 3, 4, 5, 6]),
  (75, [0, 1, 3, 4, 5, 7]),
  (11, [0, 1, 3, 4, 6, 7]),
  (11, [0, 1, 3, 5, 6, 7]),
  (11, [0, 1, 4, 5, 6, 7]),
  (75, [0, 2, 3, 4, 5, 6]),
  (75, [0, 2, 3, 4, 5, 7]),
  (11, [0, 2, 3, 4, 6, 7]),
  (11, [0, 2, 3, 5, 6, 7]),
  (11, [0, 2, 4, 5, 6, 7]),
  (11, [0, 3, 4, 5, 6, 7]),
  (0, [1, 2, 3, 4, 5, 6]),
  (0, [1, 2, 3, 4, 5, 7]),
  (0, [1, 2, 3, 4, 6, 7]),
  (0, [1, 2, 3, 5, 6, 7]),
  (0, [1, 2, 4, 5, 6, 7]),
  (0, [1, 3, 4, 5, 6, 7]),
  (0, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK33_6 : checkFootprintTags host33 6 tags33_6 = true := by decide +kernel
theorem tagLabelsOK33_6 : checkTagLabels models6 tags33_6 = true := by decide +kernel

theorem valueTagged33_0 : bTagged0 host33 tags33_4 tags33_5 tags33_6 = -7116450736896000000000000 := by decide +kernel
theorem valueTagged33_2 : bTagged2 host33 tags33_4 tags33_5 tags33_6 = 4112084633760000000000000 := by decide +kernel
theorem valueTagged33_3 : bTagged3 host33 tags33_4 tags33_5 tags33_6 = 0 := by decide +kernel
theorem valueTagged33_5 : bTagged5 host33 tags33_4 tags33_5 tags33_6 = 9357787095208812388512000 := by decide +kernel
theorem valueTagged33_6 : bTagged6 host33 tags33_4 tags33_5 tags33_6 = 0 := by decide +kernel
theorem valueTagged33_7 : bTagged7 host33 tags33_4 tags33_5 tags33_6 = 0 := by decide +kernel
theorem valueTagged33_8 : bTagged8 host33 tags33_4 tags33_5 tags33_6 = 0 := by decide +kernel
theorem valueTagged33_9 : bTagged9 host33 tags33_4 tags33_5 tags33_6 = 0 := by decide +kernel
theorem valueTagged33_10 : bTagged10 host33 tags33_4 tags33_5 tags33_6 = 0 := by decide +kernel
theorem valueTagged33_11 : bTagged11 host33 tags33_4 tags33_5 tags33_6 = 0 := by decide +kernel
theorem valueTagged33_12 : bTagged12 host33 tags33_4 tags33_5 tags33_6 = 0 := by decide +kernel
theorem valueTagged33_13 : bTagged13 host33 tags33_4 tags33_5 tags33_6 = 0 := by decide +kernel
theorem valueTagged33_14 : bTagged14 host33 tags33_4 tags33_5 tags33_6 = 0 := by decide +kernel
theorem valueTagged33_15 : bTagged15 host33 tags33_4 tags33_5 tags33_6 = 0 := by decide +kernel
theorem valueTagged33_16 : bTagged16 host33 tags33_4 tags33_5 tags33_6 = -1072966186944000000000000 := by decide +kernel
theorem valueTagged33_17 : bTagged17 host33 tags33_4 tags33_5 tags33_6 = 0 := by decide +kernel
theorem valueTagged33_18 : bTagged18 host33 tags33_4 tags33_5 tags33_6 = 4503240376938130864320000 := by decide +kernel
theorem valueTagged33_19 : bTagged19 host33 tags33_4 tags33_5 tags33_6 = 2190767081395358836742400 := by decide +kernel
end Erdos23Certificate103R1H8Core
