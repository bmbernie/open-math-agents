import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags339_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (30, [0, 5, 1, 2]),
  (30, [0, 6, 1, 2]),
  (30, [0, 7, 1, 2]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (11, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (11, [1, 0, 4, 6]),
  (11, [1, 0, 4, 7]),
  (11, [1, 0, 5, 6]),
  (11, [1, 0, 5, 7]),
  (11, [1, 0, 6, 7]),
  (11, [2, 0, 3, 4]),
  (11, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (11, [2, 0, 3, 7]),
  (11, [2, 0, 4, 5]),
  (11, [2, 0, 4, 6]),
  (11, [2, 0, 4, 7]),
  (11, [2, 0, 5, 6]),
  (11, [2, 0, 5, 7]),
  (11, [2, 0, 6, 7]),
  (0, [0, 3, 4, 5]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (30, [1, 2, 3, 4]),
  (30, [1, 2, 3, 5]),
  (30, [1, 2, 3, 6]),
  (30, [1, 2, 3, 7]),
  (30, [1, 2, 4, 5]),
  (30, [1, 2, 4, 6]),
  (30, [1, 2, 4, 7]),
  (30, [1, 2, 5, 6]),
  (30, [1, 2, 5, 7]),
  (30, [1, 2, 6, 7]),
  (11, [1, 3, 4, 5]),
  (11, [1, 3, 4, 6]),
  (11, [1, 3, 4, 7]),
  (11, [1, 3, 5, 6]),
  (11, [1, 3, 5, 7]),
  (11, [1, 3, 6, 7]),
  (11, [1, 4, 5, 6]),
  (11, [1, 4, 5, 7]),
  (11, [1, 4, 6, 7]),
  (11, [1, 5, 6, 7]),
  (11, [2, 3, 4, 5]),
  (11, [2, 3, 4, 6]),
  (11, [2, 3, 4, 7]),
  (11, [2, 3, 5, 6]),
  (11, [2, 3, 5, 7]),
  (11, [2, 3, 6, 7]),
  (11, [2, 4, 5, 6]),
  (11, [2, 4, 5, 7]),
  (11, [2, 4, 6, 7]),
  (11, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK339_4 : checkFootprintTags host339 4 tags339_4 = true := by decide +kernel
theorem tagLabelsOK339_4 : checkTagLabels models4 tags339_4 = true := by decide +kernel

def tags339_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (222, [1, 2, 0, 3, 6]),
  (222, [1, 2, 0, 3, 7]),
  (222, [1, 2, 0, 4, 5]),
  (222, [1, 2, 0, 4, 6]),
  (222, [1, 2, 0, 4, 7]),
  (222, [1, 2, 0, 5, 6]),
  (222, [1, 2, 0, 5, 7]),
  (222, [1, 2, 0, 6, 7]),
  (75, [1, 0, 3, 4, 5]),
  (75, [1, 0, 3, 4, 6]),
  (75, [1, 0, 3, 4, 7]),
  (75, [1, 0, 3, 5, 6]),
  (75, [1, 0, 3, 5, 7]),
  (75, [1, 0, 3, 6, 7]),
  (75, [1, 0, 4, 5, 6]),
  (75, [1, 0, 4, 5, 7]),
  (75, [1, 0, 4, 6, 7]),
  (75, [1, 0, 5, 6, 7]),
  (75, [2, 0, 3, 4, 5]),
  (75, [2, 0, 3, 4, 6]),
  (75, [2, 0, 3, 4, 7]),
  (75, [2, 0, 3, 5, 6]),
  (75, [2, 0, 3, 5, 7]),
  (75, [2, 0, 3, 6, 7]),
  (75, [2, 0, 4, 5, 6]),
  (75, [2, 0, 4, 5, 7]),
  (75, [2, 0, 4, 6, 7]),
  (75, [2, 0, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6]),
  (0, [0, 3, 4, 5, 7]),
  (0, [0, 3, 4, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
  (222, [1, 2, 3, 4, 5]),
  (222, [1, 2, 3, 4, 6]),
  (222, [1, 2, 3, 4, 7]),
  (222, [1, 2, 3, 5, 6]),
  (222, [1, 2, 3, 5, 7]),
  (222, [1, 2, 3, 6, 7]),
  (222, [1, 2, 4, 5, 6]),
  (222, [1, 2, 4, 5, 7]),
  (222, [1, 2, 4, 6, 7]),
  (222, [1, 2, 5, 6, 7]),
  (75, [1, 3, 4, 5, 6]),
  (75, [1, 3, 4, 5, 7]),
  (75, [1, 3, 4, 6, 7]),
  (75, [1, 3, 5, 6, 7]),
  (75, [1, 4, 5, 6, 7]),
  (75, [2, 3, 4, 5, 6]),
  (75, [2, 3, 4, 5, 7]),
  (75, [2, 3, 4, 6, 7]),
  (75, [2, 3, 5, 6, 7]),
  (75, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK339_5 : checkFootprintTags host339 5 tags339_5 = true := by decide +kernel
theorem tagLabelsOK339_5 : checkTagLabels models5 tags339_5 = true := by decide +kernel

def tags339_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (3294, [1, 2, 0, 3, 4, 6]),
  (3294, [1, 2, 0, 3, 4, 7]),
  (3294, [1, 2, 0, 3, 5, 6]),
  (3294, [1, 2, 0, 3, 5, 7]),
  (3294, [1, 2, 0, 3, 6, 7]),
  (3294, [1, 2, 0, 4, 5, 6]),
  (3294, [1, 2, 0, 4, 5, 7]),
  (3294, [1, 2, 0, 4, 6, 7]),
  (3294, [1, 2, 0, 5, 6, 7]),
  (1099, [1, 0, 3, 4, 5, 6]),
  (1099, [1, 0, 3, 4, 5, 7]),
  (1099, [1, 0, 3, 4, 6, 7]),
  (1099, [1, 0, 3, 5, 6, 7]),
  (1099, [1, 0, 4, 5, 6, 7]),
  (1099, [2, 0, 3, 4, 5, 6]),
  (1099, [2, 0, 3, 4, 5, 7]),
  (1099, [2, 0, 3, 4, 6, 7]),
  (1099, [2, 0, 3, 5, 6, 7]),
  (1099, [2, 0, 4, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6, 7]),
  (3294, [1, 2, 3, 4, 5, 6]),
  (3294, [1, 2, 3, 4, 5, 7]),
  (3294, [1, 2, 3, 4, 6, 7]),
  (3294, [1, 2, 3, 5, 6, 7]),
  (3294, [1, 2, 4, 5, 6, 7]),
  (1099, [1, 3, 4, 5, 6, 7]),
  (1099, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK339_6 : checkFootprintTags host339 6 tags339_6 = true := by decide +kernel
theorem tagLabelsOK339_6 : checkTagLabels models6 tags339_6 = true := by decide +kernel

theorem valueTagged339_0 : bTagged0 host339 tags339_4 tags339_5 tags339_6 = -8759808036864000000000000 := by decide +kernel
theorem valueTagged339_2 : bTagged2 host339 tags339_4 tags339_5 tags339_6 = -18081296331840000000000000 := by decide +kernel
theorem valueTagged339_3 : bTagged3 host339 tags339_4 tags339_5 tags339_6 = 24658183908996217886016000 := by decide +kernel
theorem valueTagged339_5 : bTagged5 host339 tags339_4 tags339_5 tags339_6 = 0 := by decide +kernel
theorem valueTagged339_6 : bTagged6 host339 tags339_4 tags339_5 tags339_6 = 0 := by decide +kernel
theorem valueTagged339_7 : bTagged7 host339 tags339_4 tags339_5 tags339_6 = 0 := by decide +kernel
theorem valueTagged339_8 : bTagged8 host339 tags339_4 tags339_5 tags339_6 = 0 := by decide +kernel
theorem valueTagged339_9 : bTagged9 host339 tags339_4 tags339_5 tags339_6 = 0 := by decide +kernel
theorem valueTagged339_10 : bTagged10 host339 tags339_4 tags339_5 tags339_6 = 0 := by decide +kernel
theorem valueTagged339_11 : bTagged11 host339 tags339_4 tags339_5 tags339_6 = 0 := by decide +kernel
theorem valueTagged339_12 : bTagged12 host339 tags339_4 tags339_5 tags339_6 = 0 := by decide +kernel
theorem valueTagged339_13 : bTagged13 host339 tags339_4 tags339_5 tags339_6 = 18038627864640000000000000 := by decide +kernel
theorem valueTagged339_14 : bTagged14 host339 tags339_4 tags339_5 tags339_6 = 0 := by decide +kernel
theorem valueTagged339_15 : bTagged15 host339 tags339_4 tags339_5 tags339_6 = 0 := by decide +kernel
theorem valueTagged339_16 : bTagged16 host339 tags339_4 tags339_5 tags339_6 = -10880914515840000000000000 := by decide +kernel
theorem valueTagged339_17 : bTagged17 host339 tags339_4 tags339_5 tags339_6 = 0 := by decide +kernel
theorem valueTagged339_18 : bTagged18 host339 tags339_4 tags339_5 tags339_6 = 0 := by decide +kernel
theorem valueTagged339_19 : bTagged19 host339 tags339_4 tags339_5 tags339_6 = 0 := by decide +kernel
end Erdos23Certificate103R1H8Core
