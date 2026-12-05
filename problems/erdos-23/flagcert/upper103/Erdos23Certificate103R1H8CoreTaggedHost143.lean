import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags143_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (1, [0, 1, 4, 6]),
  (1, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (1, [0, 2, 3, 6]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [2, 0, 5, 6]),
  (3, [2, 0, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (1, [3, 4, 0, 6]),
  (1, [3, 4, 0, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (1, [1, 3, 2, 6]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (13, [1, 3, 4, 5]),
  (3, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (1, [1, 5, 4, 6]),
  (1, [1, 5, 4, 7]),
  (0, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (1, [2, 5, 3, 6]),
  (1, [2, 5, 3, 7]),
  (0, [2, 3, 6, 7]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [2, 5, 6, 7]),
  (1, [3, 4, 5, 6]),
  (1, [3, 4, 5, 7]),
  (1, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK143_4 : checkFootprintTags host143 4 tags143_4 = true := by decide +kernel
theorem tagLabelsOK143_4 : checkTagLabels models4 tags143_4 = true := by decide +kernel

def tags143_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (13, [0, 1, 3, 2, 6]),
  (13, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (13, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (30, [0, 5, 1, 2, 6]),
  (30, [0, 5, 1, 2, 7]),
  (3, [0, 1, 2, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (13, [1, 3, 4, 0, 6]),
  (13, [1, 3, 4, 0, 7]),
  (11, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (3, [1, 0, 5, 4, 6]),
  (3, [1, 0, 5, 4, 7]),
  (1, [0, 1, 4, 6, 7]),
  (3, [1, 0, 5, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (13, [2, 4, 3, 0, 6]),
  (13, [2, 4, 3, 0, 7]),
  (3, [2, 0, 5, 3, 6]),
  (3, [2, 0, 5, 3, 7]),
  (1, [0, 2, 3, 6, 7]),
  (11, [2, 0, 4, 5, 6]),
  (11, [2, 0, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (3, [2, 0, 5, 6, 7]),
  (1, [3, 4, 0, 5, 6]),
  (1, [3, 4, 0, 5, 7]),
  (1, [3, 4, 0, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
  (236, [1, 2, 4, 3, 5]),
  (13, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (13, [1, 5, 2, 3, 6]),
  (13, [1, 5, 2, 3, 7]),
  (1, [1, 3, 2, 6, 7]),
  (13, [2, 5, 1, 4, 6]),
  (13, [2, 5, 1, 4, 7]),
  (1, [2, 4, 1, 6, 7]),
  (3, [5, 1, 2, 6, 7]),
  (13, [1, 3, 4, 5, 6]),
  (13, [1, 3, 4, 5, 7]),
  (3, [3, 1, 4, 6, 7]),
  (3, [1, 3, 5, 6, 7]),
  (1, [1, 5, 4, 6, 7]),
  (13, [2, 4, 3, 5, 6]),
  (13, [2, 4, 3, 5, 7]),
  (3, [4, 2, 3, 6, 7]),
  (1, [2, 5, 3, 6, 7]),
  (3, [2, 4, 5, 6, 7]),
  (1, [3, 4, 5, 6, 7])
]
theorem tagsOK143_5 : checkFootprintTags host143 5 tags143_5 = true := by decide +kernel
theorem tagLabelsOK143_5 : checkTagLabels models5 tags143_5 = true := by decide +kernel

def tags143_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (236, [0, 3, 4, 2, 1, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (94, [1, 2, 0, 5, 3, 6]),
  (94, [1, 2, 0, 5, 3, 7]),
  (13, [0, 1, 3, 2, 6, 7]),
  (94, [2, 1, 0, 5, 4, 6]),
  (94, [2, 1, 0, 5, 4, 7]),
  (13, [0, 2, 4, 1, 6, 7]),
  (30, [0, 5, 1, 2, 6, 7]),
  (77, [1, 3, 4, 0, 5, 6]),
  (77, [1, 3, 4, 0, 5, 7]),
  (13, [1, 3, 4, 0, 6, 7]),
  (11, [1, 0, 3, 5, 6, 7]),
  (3, [1, 0, 5, 4, 6, 7]),
  (77, [2, 4, 3, 0, 5, 6]),
  (77, [2, 4, 3, 0, 5, 7]),
  (13, [2, 4, 3, 0, 6, 7]),
  (3, [2, 0, 5, 3, 6, 7]),
  (11, [2, 0, 4, 5, 6, 7]),
  (1, [3, 4, 0, 5, 6, 7]),
  (236, [1, 2, 4, 3, 5, 6]),
  (236, [1, 2, 4, 3, 5, 7]),
  (13, [3, 4, 2, 1, 6, 7]),
  (13, [1, 5, 2, 3, 6, 7]),
  (13, [2, 5, 1, 4, 6, 7]),
  (13, [1, 3, 4, 5, 6, 7]),
  (13, [2, 4, 3, 5, 6, 7])
]
theorem tagsOK143_6 : checkFootprintTags host143 6 tags143_6 = true := by decide +kernel
theorem tagLabelsOK143_6 : checkTagLabels models6 tags143_6 = true := by decide +kernel

theorem valueTagged143_0 : bTagged0 host143 tags143_4 tags143_5 tags143_6 = -10798421979571200000000000 := by decide +kernel
theorem valueTagged143_1 : bTagged1 host143 tags143_4 tags143_5 tags143_6 = -4400480256000000000000 := by decide +kernel
theorem valueTagged143_2 : bTagged2 host143 tags143_4 tags143_5 tags143_6 = 0 := by decide +kernel
theorem valueTagged143_3 : bTagged3 host143 tags143_4 tags143_5 tags143_6 = 0 := by decide +kernel
theorem valueTagged143_4 : bTagged4 host143 tags143_4 tags143_5 tags143_6 = 0 := by decide +kernel
theorem valueTagged143_5 : bTagged5 host143 tags143_4 tags143_5 tags143_6 = -3026653771233190738233600 := by decide +kernel
theorem valueTagged143_6 : bTagged6 host143 tags143_4 tags143_5 tags143_6 = 16417648325363451968851200 := by decide +kernel
theorem valueTagged143_7 : bTagged7 host143 tags143_4 tags143_5 tags143_6 = -1992729538525519433548800 := by decide +kernel
theorem valueTagged143_8 : bTagged8 host143 tags143_4 tags143_5 tags143_6 = 0 := by decide +kernel
theorem valueTagged143_9 : bTagged9 host143 tags143_4 tags143_5 tags143_6 = 0 := by decide +kernel
theorem valueTagged143_10 : bTagged10 host143 tags143_4 tags143_5 tags143_6 = 0 := by decide +kernel
theorem valueTagged143_11 : bTagged11 host143 tags143_4 tags143_5 tags143_6 = -2410168664935601177656320 := by decide +kernel
theorem valueTagged143_12 : bTagged12 host143 tags143_4 tags143_5 tags143_6 = 0 := by decide +kernel
theorem valueTagged143_13 : bTagged13 host143 tags143_4 tags143_5 tags143_6 = 1266825595616603562470400 := by decide +kernel
theorem valueTagged143_14 : bTagged14 host143 tags143_4 tags143_5 tags143_6 = -4888514880094455035443200 := by decide +kernel
theorem valueTagged143_15 : bTagged15 host143 tags143_4 tags143_5 tags143_6 = 2622185341603267961548800 := by decide +kernel
theorem valueTagged143_16 : bTagged16 host143 tags143_4 tags143_5 tags143_6 = 0 := by decide +kernel
theorem valueTagged143_17 : bTagged17 host143 tags143_4 tags143_5 tags143_6 = -287627078903294242118400 := by decide +kernel
theorem valueTagged143_18 : bTagged18 host143 tags143_4 tags143_5 tags143_6 = 101171438073329365622400 := by decide +kernel
theorem valueTagged143_19 : bTagged19 host143 tags143_4 tags143_5 tags143_6 = 2942588543013560208568320 := by decide +kernel
end Erdos23Certificate103R1H8Core
