import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags31_4 : List (RootTag 8) := [
  (11, [0, 1, 2, 3]),
  (3, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (3, [0, 1, 3, 4]),
  (3, [0, 1, 3, 5]),
  (3, [0, 1, 3, 6]),
  (3, [0, 1, 3, 7]),
  (1, [0, 1, 4, 5]),
  (1, [0, 1, 4, 6]),
  (1, [0, 1, 4, 7]),
  (1, [0, 1, 5, 6]),
  (1, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (3, [0, 2, 3, 4]),
  (3, [0, 2, 3, 5]),
  (3, [0, 2, 3, 6]),
  (3, [0, 2, 3, 7]),
  (1, [0, 2, 4, 5]),
  (1, [0, 2, 4, 6]),
  (1, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [0, 3, 4, 5]),
  (1, [0, 3, 4, 6]),
  (1, [0, 3, 4, 7]),
  (1, [0, 3, 5, 6]),
  (1, [0, 3, 5, 7]),
  (1, [0, 3, 6, 7]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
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
theorem tagsOK31_4 : checkFootprintTags host31 4 tags31_4 = true := by decide +kernel
theorem tagLabelsOK31_4 : checkTagLabels models4 tags31_4 = true := by decide +kernel

def tags31_5 : List (RootTag 8) := [
  (11, [0, 1, 2, 3, 4]),
  (11, [0, 1, 2, 3, 5]),
  (11, [0, 1, 2, 3, 6]),
  (11, [0, 1, 2, 3, 7]),
  (3, [0, 1, 2, 4, 5]),
  (3, [0, 1, 2, 4, 6]),
  (3, [0, 1, 2, 4, 7]),
  (3, [0, 1, 2, 5, 6]),
  (3, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (3, [0, 1, 3, 4, 5]),
  (3, [0, 1, 3, 4, 6]),
  (3, [0, 1, 3, 4, 7]),
  (3, [0, 1, 3, 5, 6]),
  (3, [0, 1, 3, 5, 7]),
  (3, [0, 1, 3, 6, 7]),
  (1, [0, 1, 4, 5, 6]),
  (1, [0, 1, 4, 5, 7]),
  (1, [0, 1, 4, 6, 7]),
  (1, [0, 1, 5, 6, 7]),
  (3, [0, 2, 3, 4, 5]),
  (3, [0, 2, 3, 4, 6]),
  (3, [0, 2, 3, 4, 7]),
  (3, [0, 2, 3, 5, 6]),
  (3, [0, 2, 3, 5, 7]),
  (3, [0, 2, 3, 6, 7]),
  (1, [0, 2, 4, 5, 6]),
  (1, [0, 2, 4, 5, 7]),
  (1, [0, 2, 4, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (1, [0, 3, 4, 5, 6]),
  (1, [0, 3, 4, 5, 7]),
  (1, [0, 3, 4, 6, 7]),
  (1, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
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
theorem tagsOK31_5 : checkFootprintTags host31 5 tags31_5 = true := by decide +kernel
theorem tagLabelsOK31_5 : checkTagLabels models5 tags31_5 = true := by decide +kernel

def tags31_6 : List (RootTag 8) := [
  (11, [0, 1, 2, 3, 4, 5]),
  (11, [0, 1, 2, 3, 4, 6]),
  (11, [0, 1, 2, 3, 4, 7]),
  (11, [0, 1, 2, 3, 5, 6]),
  (11, [0, 1, 2, 3, 5, 7]),
  (11, [0, 1, 2, 3, 6, 7]),
  (3, [0, 1, 2, 4, 5, 6]),
  (3, [0, 1, 2, 4, 5, 7]),
  (3, [0, 1, 2, 4, 6, 7]),
  (3, [0, 1, 2, 5, 6, 7]),
  (3, [0, 1, 3, 4, 5, 6]),
  (3, [0, 1, 3, 4, 5, 7]),
  (3, [0, 1, 3, 4, 6, 7]),
  (3, [0, 1, 3, 5, 6, 7]),
  (1, [0, 1, 4, 5, 6, 7]),
  (3, [0, 2, 3, 4, 5, 6]),
  (3, [0, 2, 3, 4, 5, 7]),
  (3, [0, 2, 3, 4, 6, 7]),
  (3, [0, 2, 3, 5, 6, 7]),
  (1, [0, 2, 4, 5, 6, 7]),
  (1, [0, 3, 4, 5, 6, 7]),
  (0, [1, 2, 3, 4, 5, 6]),
  (0, [1, 2, 3, 4, 5, 7]),
  (0, [1, 2, 3, 4, 6, 7]),
  (0, [1, 2, 3, 5, 6, 7]),
  (0, [1, 2, 4, 5, 6, 7]),
  (0, [1, 3, 4, 5, 6, 7]),
  (0, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK31_6 : checkFootprintTags host31 6 tags31_6 = true := by decide +kernel
theorem tagLabelsOK31_6 : checkTagLabels models6 tags31_6 = true := by decide +kernel

theorem valueTagged31_0 : bTagged0 host31 tags31_4 tags31_5 tags31_6 = -31043944021248000000000000 := by decide +kernel
theorem valueTagged31_2 : bTagged2 host31 tags31_4 tags31_5 tags31_6 = 0 := by decide +kernel
theorem valueTagged31_3 : bTagged3 host31 tags31_4 tags31_5 tags31_6 = 0 := by decide +kernel
theorem valueTagged31_5 : bTagged5 host31 tags31_4 tags31_5 tags31_6 = 4712830658291143967385600 := by decide +kernel
theorem valueTagged31_6 : bTagged6 host31 tags31_4 tags31_5 tags31_6 = 0 := by decide +kernel
theorem valueTagged31_7 : bTagged7 host31 tags31_4 tags31_5 tags31_6 = 0 := by decide +kernel
theorem valueTagged31_8 : bTagged8 host31 tags31_4 tags31_5 tags31_6 = 0 := by decide +kernel
theorem valueTagged31_9 : bTagged9 host31 tags31_4 tags31_5 tags31_6 = 0 := by decide +kernel
theorem valueTagged31_10 : bTagged10 host31 tags31_4 tags31_5 tags31_6 = 0 := by decide +kernel
theorem valueTagged31_11 : bTagged11 host31 tags31_4 tags31_5 tags31_6 = 0 := by decide +kernel
theorem valueTagged31_12 : bTagged12 host31 tags31_4 tags31_5 tags31_6 = 0 := by decide +kernel
theorem valueTagged31_13 : bTagged13 host31 tags31_4 tags31_5 tags31_6 = 0 := by decide +kernel
theorem valueTagged31_14 : bTagged14 host31 tags31_4 tags31_5 tags31_6 = 5565118685247513421804800 := by decide +kernel
theorem valueTagged31_15 : bTagged15 host31 tags31_4 tags31_5 tags31_6 = 0 := by decide +kernel
theorem valueTagged31_16 : bTagged16 host31 tags31_4 tags31_5 tags31_6 = 0 := by decide +kernel
theorem valueTagged31_17 : bTagged17 host31 tags31_4 tags31_5 tags31_6 = 2969053172748716165038080 := by decide +kernel
theorem valueTagged31_18 : bTagged18 host31 tags31_4 tags31_5 tags31_6 = 6454701523207826681673600 := by decide +kernel
theorem valueTagged31_19 : bTagged19 host31 tags31_4 tags31_5 tags31_6 = 5488469415279183999052800 := by decide +kernel
end Erdos23Certificate103R1H8Core
