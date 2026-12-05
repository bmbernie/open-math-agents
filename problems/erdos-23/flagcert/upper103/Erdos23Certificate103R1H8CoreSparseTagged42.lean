import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags42_4 : List (RootTag 8) := [
  (11, [0, 1, 2, 3]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (11, [0, 1, 3, 4]),
  (13, [0, 1, 5, 3]),
  (13, [0, 1, 6, 3]),
  (3, [0, 1, 3, 7]),
  (13, [0, 1, 5, 4]),
  (13, [0, 1, 6, 4]),
  (3, [0, 1, 4, 7]),
  (11, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [1, 0, 6, 7]),
  (11, [0, 2, 3, 4]),
  (3, [0, 2, 3, 5]),
  (3, [0, 2, 3, 6]),
  (3, [0, 2, 3, 7]),
  (3, [0, 2, 4, 5]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (3, [0, 3, 4, 5]),
  (3, [0, 3, 4, 6]),
  (3, [0, 3, 4, 7]),
  (1, [0, 3, 5, 6]),
  (1, [0, 3, 5, 7]),
  (1, [0, 3, 6, 7]),
  (1, [0, 4, 5, 6]),
  (1, [0, 4, 5, 7]),
  (1, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (0, [1, 2, 3, 4]),
  (1, [1, 5, 2, 3]),
  (1, [1, 6, 2, 3]),
  (0, [1, 2, 3, 7]),
  (1, [1, 5, 2, 4]),
  (1, [1, 6, 2, 4]),
  (0, [1, 2, 4, 7]),
  (3, [1, 5, 6, 2]),
  (1, [1, 5, 2, 7]),
  (1, [1, 6, 2, 7]),
  (1, [1, 5, 3, 4]),
  (1, [1, 6, 3, 4]),
  (0, [1, 3, 4, 7]),
  (3, [1, 5, 6, 3]),
  (1, [1, 5, 3, 7]),
  (1, [1, 6, 3, 7]),
  (3, [1, 5, 6, 4]),
  (1, [1, 5, 4, 7]),
  (1, [1, 6, 4, 7]),
  (3, [1, 5, 6, 7]),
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
theorem tagsOK42_4 : checkFootprintTags host42 4 tags42_4 = true := by decide +kernel
theorem tagLabelsOK42_4 : checkTagLabels models4 tags42_4 = true := by decide +kernel

def tags42_5 : List (RootTag 8) := [
  (75, [0, 1, 2, 3, 4]),
  (77, [0, 1, 5, 2, 3]),
  (77, [0, 1, 6, 2, 3]),
  (11, [0, 1, 2, 3, 7]),
  (77, [0, 1, 5, 2, 4]),
  (77, [0, 1, 6, 2, 4]),
  (11, [0, 1, 2, 4, 7]),
  (77, [1, 0, 2, 5, 6]),
  (13, [0, 1, 5, 2, 7]),
  (13, [0, 1, 6, 2, 7]),
  (77, [0, 1, 5, 3, 4]),
  (77, [0, 1, 6, 3, 4]),
  (11, [0, 1, 3, 4, 7]),
  (77, [1, 0, 3, 5, 6]),
  (13, [0, 1, 5, 3, 7]),
  (13, [0, 1, 6, 3, 7]),
  (77, [1, 0, 4, 5, 6]),
  (13, [0, 1, 5, 4, 7]),
  (13, [0, 1, 6, 4, 7]),
  (11, [1, 0, 5, 6, 7]),
  (11, [0, 2, 3, 4, 5]),
  (11, [0, 2, 3, 4, 6]),
  (11, [0, 2, 3, 4, 7]),
  (3, [0, 2, 3, 5, 6]),
  (3, [0, 2, 3, 5, 7]),
  (3, [0, 2, 3, 6, 7]),
  (3, [0, 2, 4, 5, 6]),
  (3, [0, 2, 4, 5, 7]),
  (3, [0, 2, 4, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (3, [0, 3, 4, 5, 6]),
  (3, [0, 3, 4, 5, 7]),
  (3, [0, 3, 4, 6, 7]),
  (1, [0, 3, 5, 6, 7]),
  (1, [0, 4, 5, 6, 7]),
  (1, [1, 5, 2, 3, 4]),
  (1, [1, 6, 2, 3, 4]),
  (0, [1, 2, 3, 4, 7]),
  (3, [1, 5, 6, 2, 3]),
  (1, [1, 5, 2, 3, 7]),
  (1, [1, 6, 2, 3, 7]),
  (3, [1, 5, 6, 2, 4]),
  (1, [1, 5, 2, 4, 7]),
  (1, [1, 6, 2, 4, 7]),
  (3, [1, 5, 6, 2, 7]),
  (3, [1, 5, 6, 3, 4]),
  (1, [1, 5, 3, 4, 7]),
  (1, [1, 6, 3, 4, 7]),
  (3, [1, 5, 6, 3, 7]),
  (3, [1, 5, 6, 4, 7]),
  (0, [2, 3, 4, 5, 6]),
  (0, [2, 3, 4, 5, 7]),
  (0, [2, 3, 4, 6, 7]),
  (0, [2, 3, 5, 6, 7]),
  (0, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK42_5 : checkFootprintTags host42 5 tags42_5 = true := by decide +kernel
theorem tagLabelsOK42_5 : checkTagLabels models5 tags42_5 = true := by decide +kernel

def tags42_6 : List (RootTag 8) := [
  (1101, [0, 1, 5, 2, 3, 4]),
  (1101, [0, 1, 6, 2, 3, 4]),
  (75, [0, 1, 2, 3, 4, 7]),
  (1109, [0, 1, 5, 6, 2, 3]),
  (77, [0, 1, 5, 2, 3, 7]),
  (77, [0, 1, 6, 2, 3, 7]),
  (1109, [0, 1, 5, 6, 2, 4]),
  (77, [0, 1, 5, 2, 4, 7]),
  (77, [0, 1, 6, 2, 4, 7]),
  (77, [1, 0, 2, 5, 6, 7]),
  (1109, [0, 1, 5, 6, 3, 4]),
  (77, [0, 1, 5, 3, 4, 7]),
  (77, [0, 1, 6, 3, 4, 7]),
  (77, [1, 0, 3, 5, 6, 7]),
  (77, [1, 0, 4, 5, 6, 7]),
  (11, [0, 2, 3, 4, 5, 6]),
  (11, [0, 2, 3, 4, 5, 7]),
  (11, [0, 2, 3, 4, 6, 7]),
  (3, [0, 2, 3, 5, 6, 7]),
  (3, [0, 2, 4, 5, 6, 7]),
  (3, [0, 3, 4, 5, 6, 7]),
  (3, [1, 5, 6, 2, 3, 4]),
  (1, [1, 5, 2, 3, 4, 7]),
  (1, [1, 6, 2, 3, 4, 7]),
  (3, [1, 5, 6, 2, 3, 7]),
  (3, [1, 5, 6, 2, 4, 7]),
  (3, [1, 5, 6, 3, 4, 7]),
  (0, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK42_6 : checkFootprintTags host42 6 tags42_6 = true := by decide +kernel
theorem tagLabelsOK42_6 : checkTagLabels models6 tags42_6 = true := by decide +kernel

theorem valueTagged42_0 : bTagged0 host42 tags42_4 tags42_5 tags42_6 = -15348056294822400000000000 := by decide +kernel
theorem valueTagged42_2 : bTagged2 host42 tags42_4 tags42_5 tags42_6 = 763036643232000000000000 := by decide +kernel
theorem valueTagged42_3 : bTagged3 host42 tags42_4 tags42_5 tags42_6 = 0 := by decide +kernel
theorem valueTagged42_5 : bTagged5 host42 tags42_4 tags42_5 tags42_6 = 9902598904657777042627200 := by decide +kernel
theorem valueTagged42_6 : bTagged6 host42 tags42_4 tags42_5 tags42_6 = 1636252991460636269011200 := by decide +kernel
theorem valueTagged42_7 : bTagged7 host42 tags42_4 tags42_5 tags42_6 = -1734618072492969412032000 := by decide +kernel
theorem valueTagged42_8 : bTagged8 host42 tags42_4 tags42_5 tags42_6 = -6164732512081923620947200 := by decide +kernel
theorem valueTagged42_9 : bTagged9 host42 tags42_4 tags42_5 tags42_6 = 0 := by decide +kernel
theorem valueTagged42_10 : bTagged10 host42 tags42_4 tags42_5 tags42_6 = 0 := by decide +kernel
theorem valueTagged42_11 : bTagged11 host42 tags42_4 tags42_5 tags42_6 = 0 := by decide +kernel
theorem valueTagged42_12 : bTagged12 host42 tags42_4 tags42_5 tags42_6 = 0 := by decide +kernel
theorem valueTagged42_13 : bTagged13 host42 tags42_4 tags42_5 tags42_6 = 0 := by decide +kernel
theorem valueTagged42_14 : bTagged14 host42 tags42_4 tags42_5 tags42_6 = 1753354364411369002363200 := by decide +kernel
theorem valueTagged42_15 : bTagged15 host42 tags42_4 tags42_5 tags42_6 = 0 := by decide +kernel
theorem valueTagged42_16 : bTagged16 host42 tags42_4 tags42_5 tags42_6 = 0 := by decide +kernel
theorem valueTagged42_17 : bTagged17 host42 tags42_4 tags42_5 tags42_6 = 1209078037100099211727680 := by decide +kernel
theorem valueTagged42_18 : bTagged18 host42 tags42_4 tags42_5 tags42_6 = 460948606614227064715200 := by decide +kernel
theorem valueTagged42_19 : bTagged19 host42 tags42_4 tags42_5 tags42_6 = 3514586604201282472279680 := by decide +kernel
end Erdos23Certificate103R1H8Core
