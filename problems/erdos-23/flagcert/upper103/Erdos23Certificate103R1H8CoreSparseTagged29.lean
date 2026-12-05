import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags29_4 : List (RootTag 8) := [
  (12, [0, 2, 3, 1]),
  (3, [0, 1, 4, 2]),
  (12, [0, 2, 5, 1]),
  (1, [0, 1, 2, 6]),
  (1, [0, 1, 2, 7]),
  (3, [0, 1, 4, 3]),
  (1, [0, 1, 3, 5]),
  (1, [0, 1, 3, 6]),
  (1, [0, 1, 3, 7]),
  (3, [0, 1, 4, 5]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (1, [0, 1, 5, 6]),
  (1, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (12, [0, 2, 3, 4]),
  (3, [2, 3, 5, 0]),
  (1, [2, 3, 0, 6]),
  (1, [2, 3, 0, 7]),
  (12, [0, 2, 5, 4]),
  (1, [0, 4, 2, 6]),
  (1, [0, 4, 2, 7]),
  (1, [2, 5, 0, 6]),
  (1, [2, 5, 0, 7]),
  (0, [0, 2, 6, 7]),
  (1, [0, 4, 3, 5]),
  (1, [0, 4, 3, 6]),
  (1, [0, 4, 3, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (1, [0, 4, 5, 6]),
  (1, [0, 4, 5, 7]),
  (1, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (1, [2, 3, 1, 4]),
  (3, [2, 3, 5, 1]),
  (1, [2, 3, 1, 6]),
  (1, [2, 3, 1, 7]),
  (1, [2, 5, 1, 4]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (1, [2, 5, 1, 6]),
  (1, [2, 5, 1, 7]),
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
  (3, [2, 3, 5, 4]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (3, [2, 3, 5, 6]),
  (3, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (1, [2, 5, 4, 6]),
  (1, [2, 5, 4, 7]),
  (0, [2, 4, 6, 7]),
  (1, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK29_4 : checkFootprintTags host29 4 tags29_4 = true := by decide +kernel
theorem tagLabelsOK29_4 : checkTagLabels models4 tags29_4 = true := by decide +kernel

def tags29_5 : List (RootTag 8) := [
  (76, [0, 2, 3, 1, 4]),
  (76, [2, 0, 1, 3, 5]),
  (12, [0, 2, 3, 1, 6]),
  (12, [0, 2, 3, 1, 7]),
  (76, [0, 2, 5, 1, 4]),
  (3, [0, 1, 4, 2, 6]),
  (3, [0, 1, 4, 2, 7]),
  (12, [0, 2, 5, 1, 6]),
  (12, [0, 2, 5, 1, 7]),
  (1, [0, 1, 2, 6, 7]),
  (3, [0, 1, 4, 3, 5]),
  (3, [0, 1, 4, 3, 6]),
  (3, [0, 1, 4, 3, 7]),
  (1, [0, 1, 3, 5, 6]),
  (1, [0, 1, 3, 5, 7]),
  (1, [0, 1, 3, 6, 7]),
  (3, [0, 1, 4, 5, 6]),
  (3, [0, 1, 4, 5, 7]),
  (3, [0, 1, 4, 6, 7]),
  (1, [0, 1, 5, 6, 7]),
  (76, [2, 0, 4, 3, 5]),
  (12, [0, 2, 3, 4, 6]),
  (12, [0, 2, 3, 4, 7]),
  (3, [2, 3, 5, 0, 6]),
  (3, [2, 3, 5, 0, 7]),
  (1, [2, 3, 0, 6, 7]),
  (12, [0, 2, 5, 4, 6]),
  (12, [0, 2, 5, 4, 7]),
  (1, [0, 4, 2, 6, 7]),
  (1, [2, 5, 0, 6, 7]),
  (1, [0, 4, 3, 5, 6]),
  (1, [0, 4, 3, 5, 7]),
  (1, [0, 4, 3, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (1, [0, 4, 5, 6, 7]),
  (3, [2, 3, 5, 1, 4]),
  (1, [2, 3, 1, 4, 6]),
  (1, [2, 3, 1, 4, 7]),
  (3, [2, 3, 5, 1, 6]),
  (3, [2, 3, 5, 1, 7]),
  (1, [2, 3, 1, 6, 7]),
  (1, [2, 5, 1, 4, 6]),
  (1, [2, 5, 1, 4, 7]),
  (0, [1, 2, 4, 6, 7]),
  (1, [2, 5, 1, 6, 7]),
  (0, [1, 3, 4, 5, 6]),
  (0, [1, 3, 4, 5, 7]),
  (0, [1, 3, 4, 6, 7]),
  (0, [1, 3, 5, 6, 7]),
  (0, [1, 4, 5, 6, 7]),
  (3, [2, 3, 5, 4, 6]),
  (3, [2, 3, 5, 4, 7]),
  (1, [2, 3, 4, 6, 7]),
  (3, [2, 3, 5, 6, 7]),
  (1, [2, 5, 4, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK29_5 : checkFootprintTags host29 5 tags29_5 = true := by decide +kernel
theorem tagLabelsOK29_5 : checkTagLabels models5 tags29_5 = true := by decide +kernel

def tags29_6 : List (RootTag 8) := [
  (1108, [0, 2, 3, 5, 1, 4]),
  (76, [0, 2, 3, 1, 4, 6]),
  (76, [0, 2, 3, 1, 4, 7]),
  (76, [2, 0, 1, 3, 5, 6]),
  (76, [2, 0, 1, 3, 5, 7]),
  (12, [0, 2, 3, 1, 6, 7]),
  (76, [0, 2, 5, 1, 4, 6]),
  (76, [0, 2, 5, 1, 4, 7]),
  (3, [0, 1, 4, 2, 6, 7]),
  (12, [0, 2, 5, 1, 6, 7]),
  (3, [0, 1, 4, 3, 5, 6]),
  (3, [0, 1, 4, 3, 5, 7]),
  (3, [0, 1, 4, 3, 6, 7]),
  (1, [0, 1, 3, 5, 6, 7]),
  (3, [0, 1, 4, 5, 6, 7]),
  (76, [2, 0, 4, 3, 5, 6]),
  (76, [2, 0, 4, 3, 5, 7]),
  (12, [0, 2, 3, 4, 6, 7]),
  (3, [2, 3, 5, 0, 6, 7]),
  (12, [0, 2, 5, 4, 6, 7]),
  (1, [0, 4, 3, 5, 6, 7]),
  (3, [2, 3, 5, 1, 4, 6]),
  (3, [2, 3, 5, 1, 4, 7]),
  (1, [2, 3, 1, 4, 6, 7]),
  (3, [2, 3, 5, 1, 6, 7]),
  (1, [2, 5, 1, 4, 6, 7]),
  (0, [1, 3, 4, 5, 6, 7]),
  (3, [2, 3, 5, 4, 6, 7])
]
theorem tagsOK29_6 : checkFootprintTags host29 6 tags29_6 = true := by decide +kernel
theorem tagLabelsOK29_6 : checkTagLabels models6 tags29_6 = true := by decide +kernel

theorem valueTagged29_0 : bTagged0 host29 tags29_4 tags29_5 tags29_6 = -36401321739571200000000000 := by decide +kernel
theorem valueTagged29_2 : bTagged2 host29 tags29_4 tags29_5 tags29_6 = 239905189632000000000000 := by decide +kernel
theorem valueTagged29_3 : bTagged3 host29 tags29_4 tags29_5 tags29_6 = 0 := by decide +kernel
theorem valueTagged29_5 : bTagged5 host29 tags29_4 tags29_5 tags29_6 = 12303216314871322052160000 := by decide +kernel
theorem valueTagged29_6 : bTagged6 host29 tags29_4 tags29_5 tags29_6 = 4665436220798524911283200 := by decide +kernel
theorem valueTagged29_7 : bTagged7 host29 tags29_4 tags29_5 tags29_6 = 0 := by decide +kernel
theorem valueTagged29_8 : bTagged8 host29 tags29_4 tags29_5 tags29_6 = 1882852288500452147020800 := by decide +kernel
theorem valueTagged29_9 : bTagged9 host29 tags29_4 tags29_5 tags29_6 = 0 := by decide +kernel
theorem valueTagged29_10 : bTagged10 host29 tags29_4 tags29_5 tags29_6 = 0 := by decide +kernel
theorem valueTagged29_11 : bTagged11 host29 tags29_4 tags29_5 tags29_6 = 0 := by decide +kernel
theorem valueTagged29_12 : bTagged12 host29 tags29_4 tags29_5 tags29_6 = 0 := by decide +kernel
theorem valueTagged29_13 : bTagged13 host29 tags29_4 tags29_5 tags29_6 = 0 := by decide +kernel
theorem valueTagged29_14 : bTagged14 host29 tags29_4 tags29_5 tags29_6 = -2526057704593677898406400 := by decide +kernel
theorem valueTagged29_15 : bTagged15 host29 tags29_4 tags29_5 tags29_6 = 14296683917285900321702400 := by decide +kernel
theorem valueTagged29_16 : bTagged16 host29 tags29_4 tags29_5 tags29_6 = 0 := by decide +kernel
theorem valueTagged29_17 : bTagged17 host29 tags29_4 tags29_5 tags29_6 = 235639140694342552780800 := by decide +kernel
theorem valueTagged29_18 : bTagged18 host29 tags29_4 tags29_5 tags29_6 = 3399285564512775744336000 := by decide +kernel
theorem valueTagged29_19 : bTagged19 host29 tags29_4 tags29_5 tags29_6 = 0 := by decide +kernel
end Erdos23Certificate103R1H8Core
