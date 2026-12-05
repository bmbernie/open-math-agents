import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags326_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (30, [0, 5, 1, 2]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (3, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (12, [0, 6, 7, 1]),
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
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (30, [1, 2, 4, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (1, [6, 7, 1, 2]),
  (11, [1, 3, 4, 5]),
  (3, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (12, [1, 6, 7, 3]),
  (3, [1, 4, 5, 6]),
  (3, [1, 4, 5, 7]),
  (12, [1, 6, 7, 4]),
  (12, [1, 6, 7, 5]),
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
theorem tagsOK326_4 : checkFootprintTags host326 4 tags326_4 = true := by decide +kernel
theorem tagLabelsOK326_4 : checkTagLabels models4 tags326_4 = true := by decide +kernel

def tags326_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (222, [1, 2, 0, 4, 5]),
  (30, [0, 4, 1, 2, 6]),
  (30, [0, 4, 1, 2, 7]),
  (30, [0, 5, 1, 2, 6]),
  (30, [0, 5, 1, 2, 7]),
  (76, [0, 6, 7, 1, 2]),
  (75, [1, 0, 3, 4, 5]),
  (11, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (11, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (76, [1, 6, 7, 0, 3]),
  (11, [1, 0, 4, 5, 6]),
  (11, [1, 0, 4, 5, 7]),
  (76, [1, 6, 7, 0, 4]),
  (76, [1, 6, 7, 0, 5]),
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
  (30, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (30, [1, 2, 3, 5, 6]),
  (30, [1, 2, 3, 5, 7]),
  (76, [3, 6, 7, 1, 2]),
  (30, [1, 2, 4, 5, 6]),
  (30, [1, 2, 4, 5, 7]),
  (76, [4, 6, 7, 1, 2]),
  (76, [5, 6, 7, 1, 2]),
  (11, [1, 3, 4, 5, 6]),
  (11, [1, 3, 4, 5, 7]),
  (76, [1, 6, 7, 3, 4]),
  (76, [1, 6, 7, 3, 5]),
  (76, [1, 6, 7, 4, 5]),
  (11, [2, 3, 4, 5, 6]),
  (11, [2, 3, 4, 5, 7]),
  (76, [2, 6, 7, 3, 4]),
  (76, [2, 6, 7, 3, 5]),
  (76, [2, 6, 7, 4, 5]),
  (1, [6, 7, 3, 4, 5])
]
theorem tagsOK326_5 : checkFootprintTags host326 5 tags326_5 = true := by decide +kernel
theorem tagLabelsOK326_5 : checkTagLabels models5 tags326_5 = true := by decide +kernel

def tags326_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (222, [1, 2, 0, 3, 4, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (222, [1, 2, 0, 3, 5, 6]),
  (222, [1, 2, 0, 3, 5, 7]),
  (3296, [0, 3, 6, 7, 1, 2]),
  (222, [1, 2, 0, 4, 5, 6]),
  (222, [1, 2, 0, 4, 5, 7]),
  (3296, [0, 4, 6, 7, 1, 2]),
  (3296, [0, 5, 6, 7, 1, 2]),
  (75, [1, 0, 3, 4, 5, 6]),
  (75, [1, 0, 3, 4, 5, 7]),
  (1100, [1, 6, 7, 0, 3, 4]),
  (1100, [1, 6, 7, 0, 3, 5]),
  (1100, [1, 6, 7, 0, 4, 5]),
  (75, [2, 0, 3, 4, 5, 6]),
  (75, [2, 0, 3, 4, 5, 7]),
  (1100, [2, 6, 7, 0, 3, 4]),
  (1100, [2, 6, 7, 0, 3, 5]),
  (1100, [2, 6, 7, 0, 4, 5]),
  (1, [6, 7, 0, 3, 4, 5]),
  (222, [1, 2, 3, 4, 5, 6]),
  (222, [1, 2, 3, 4, 5, 7]),
  (3296, [1, 2, 6, 7, 3, 4]),
  (3296, [1, 2, 6, 7, 3, 5]),
  (3296, [1, 2, 6, 7, 4, 5]),
  (1100, [1, 6, 7, 3, 4, 5]),
  (1100, [2, 6, 7, 3, 4, 5])
]
theorem tagsOK326_6 : checkFootprintTags host326 6 tags326_6 = true := by decide +kernel
theorem tagLabelsOK326_6 : checkTagLabels models6 tags326_6 = true := by decide +kernel

theorem valueTagged326_0 : bTagged0 host326 tags326_4 tags326_5 tags326_6 = 3324993455001600000000000 := by decide +kernel
theorem valueTagged326_1 : bTagged1 host326 tags326_4 tags326_5 tags326_6 = 567661953024000000000000 := by decide +kernel
theorem valueTagged326_2 : bTagged2 host326 tags326_4 tags326_5 tags326_6 = -1788657362496000000000000 := by decide +kernel
theorem valueTagged326_3 : bTagged3 host326 tags326_4 tags326_5 tags326_6 = 1645821069642188789445120 := by decide +kernel
theorem valueTagged326_4 : bTagged4 host326 tags326_4 tags326_5 tags326_6 = 0 := by decide +kernel
theorem valueTagged326_5 : bTagged5 host326 tags326_4 tags326_5 tags326_6 = -8645072967027808447219200 := by decide +kernel
theorem valueTagged326_6 : bTagged6 host326 tags326_4 tags326_5 tags326_6 = 0 := by decide +kernel
theorem valueTagged326_7 : bTagged7 host326 tags326_4 tags326_5 tags326_6 = 0 := by decide +kernel
theorem valueTagged326_8 : bTagged8 host326 tags326_4 tags326_5 tags326_6 = 0 := by decide +kernel
theorem valueTagged326_9 : bTagged9 host326 tags326_4 tags326_5 tags326_6 = 0 := by decide +kernel
theorem valueTagged326_10 : bTagged10 host326 tags326_4 tags326_5 tags326_6 = -21985574910301142297395200 := by decide +kernel
theorem valueTagged326_11 : bTagged11 host326 tags326_4 tags326_5 tags326_6 = 0 := by decide +kernel
theorem valueTagged326_12 : bTagged12 host326 tags326_4 tags326_5 tags326_6 = 25229186798183818097817600 := by decide +kernel
theorem valueTagged326_13 : bTagged13 host326 tags326_4 tags326_5 tags326_6 = 1252406429568000000000000 := by decide +kernel
theorem valueTagged326_14 : bTagged14 host326 tags326_4 tags326_5 tags326_6 = 735337384704000000000000 := by decide +kernel
theorem valueTagged326_15 : bTagged15 host326 tags326_4 tags326_5 tags326_6 = -23122182251270981793945600 := by decide +kernel
theorem valueTagged326_16 : bTagged16 host326 tags326_4 tags326_5 tags326_6 = 0 := by decide +kernel
theorem valueTagged326_17 : bTagged17 host326 tags326_4 tags326_5 tags326_6 = 0 := by decide +kernel
theorem valueTagged326_18 : bTagged18 host326 tags326_4 tags326_5 tags326_6 = -351309607886133684403200 := by decide +kernel
theorem valueTagged326_19 : bTagged19 host326 tags326_4 tags326_5 tags326_6 = -655174497759555438981120 := by decide +kernel
end Erdos23Certificate103R1H8Core
