import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags128_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (13, [0, 1, 3, 5]),
  (13, [1, 3, 6, 0]),
  (3, [1, 0, 3, 7]),
  (3, [0, 1, 5, 4]),
  (1, [0, 1, 4, 6]),
  (1, [0, 1, 4, 7]),
  (3, [0, 1, 5, 6]),
  (3, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (12, [0, 3, 6, 2]),
  (1, [0, 2, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (12, [0, 3, 4, 5]),
  (3, [3, 4, 6, 0]),
  (1, [3, 4, 0, 7]),
  (12, [0, 3, 6, 5]),
  (1, [0, 5, 3, 7]),
  (1, [3, 6, 0, 7]),
  (1, [0, 5, 4, 6]),
  (1, [0, 5, 4, 7]),
  (0, [0, 4, 6, 7]),
  (1, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (3, [3, 1, 6, 2]),
  (1, [1, 3, 2, 7]),
  (1, [2, 4, 1, 5]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (3, [3, 1, 4, 5]),
  (11, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (3, [3, 1, 6, 5]),
  (1, [1, 3, 5, 7]),
  (3, [3, 1, 6, 7]),
  (0, [1, 4, 5, 6]),
  (0, [1, 4, 5, 7]),
  (0, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (3, [4, 2, 3, 5]),
  (13, [3, 4, 2, 6]),
  (3, [4, 2, 3, 7]),
  (1, [3, 6, 2, 5]),
  (0, [2, 3, 5, 7]),
  (1, [3, 6, 2, 7]),
  (1, [2, 4, 5, 6]),
  (1, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (3, [3, 4, 6, 5]),
  (1, [3, 4, 5, 7]),
  (3, [3, 4, 6, 7]),
  (1, [3, 6, 5, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK128_4 : checkFootprintTags host128 4 tags128_4 = true := by decide +kernel
theorem tagLabelsOK128_4 : checkTagLabels models4 tags128_4 = true := by decide +kernel

def tags128_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (86, [0, 3, 1, 6, 2]),
  (13, [0, 1, 3, 2, 7]),
  (77, [0, 2, 4, 1, 5]),
  (13, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (11, [0, 1, 2, 5, 6]),
  (11, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (86, [0, 3, 1, 4, 5]),
  (77, [3, 1, 0, 4, 6]),
  (13, [1, 3, 4, 0, 7]),
  (86, [0, 3, 1, 6, 5]),
  (13, [0, 1, 3, 5, 7]),
  (13, [1, 3, 6, 0, 7]),
  (3, [0, 1, 5, 4, 6]),
  (3, [0, 1, 5, 4, 7]),
  (1, [0, 1, 4, 6, 7]),
  (3, [0, 1, 5, 6, 7]),
  (86, [0, 4, 2, 3, 5]),
  (86, [2, 3, 4, 6, 0]),
  (13, [2, 4, 3, 0, 7]),
  (76, [0, 3, 6, 2, 5]),
  (3, [0, 2, 5, 3, 7]),
  (12, [0, 3, 6, 2, 7]),
  (13, [0, 2, 4, 5, 6]),
  (13, [0, 2, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (3, [0, 2, 5, 6, 7]),
  (76, [3, 0, 5, 4, 6]),
  (12, [0, 3, 4, 5, 7]),
  (3, [3, 4, 6, 0, 7]),
  (12, [0, 3, 6, 5, 7]),
  (1, [0, 5, 4, 6, 7]),
  (13, [3, 4, 2, 1, 5]),
  (77, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (3, [3, 1, 6, 2, 5]),
  (1, [1, 3, 2, 5, 7]),
  (3, [3, 1, 6, 2, 7]),
  (1, [2, 4, 1, 5, 6]),
  (1, [2, 4, 1, 5, 7]),
  (1, [2, 4, 1, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (11, [3, 1, 4, 6, 5]),
  (3, [3, 1, 4, 5, 7]),
  (11, [3, 1, 4, 6, 7]),
  (3, [3, 1, 6, 5, 7]),
  (0, [1, 4, 5, 6, 7]),
  (13, [3, 4, 2, 6, 5]),
  (3, [4, 2, 3, 5, 7]),
  (13, [3, 4, 2, 6, 7]),
  (1, [3, 6, 2, 5, 7]),
  (1, [2, 4, 5, 6, 7]),
  (3, [3, 4, 6, 5, 7])
]
theorem tagsOK128_5 : checkFootprintTags host128 5 tags128_5 = true := by decide +kernel
theorem tagLabelsOK128_5 : checkTagLabels models5 tags128_5 = true := by decide +kernel

def tags128_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (1260, [3, 0, 2, 4, 1, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (1110, [0, 3, 1, 6, 2, 5]),
  (77, [0, 1, 3, 2, 5, 7]),
  (86, [0, 3, 1, 6, 2, 7]),
  (77, [0, 2, 4, 1, 5, 6]),
  (77, [0, 2, 4, 1, 5, 7]),
  (13, [0, 2, 4, 1, 6, 7]),
  (11, [0, 1, 2, 5, 6, 7]),
  (1110, [3, 0, 1, 5, 4, 6]),
  (86, [0, 3, 1, 4, 5, 7]),
  (77, [3, 1, 0, 4, 6, 7]),
  (86, [0, 3, 1, 6, 5, 7]),
  (3, [0, 1, 5, 4, 6, 7]),
  (1196, [0, 3, 4, 2, 6, 5]),
  (86, [0, 4, 2, 3, 5, 7]),
  (86, [2, 3, 4, 6, 0, 7]),
  (76, [0, 3, 6, 2, 5, 7]),
  (13, [0, 2, 4, 5, 6, 7]),
  (76, [3, 0, 5, 4, 6, 7]),
  (77, [3, 4, 2, 1, 6, 5]),
  (13, [3, 4, 2, 1, 5, 7]),
  (77, [3, 4, 2, 1, 6, 7]),
  (3, [3, 1, 6, 2, 5, 7]),
  (1, [2, 4, 1, 5, 6, 7]),
  (11, [3, 1, 4, 6, 5, 7]),
  (13, [3, 4, 2, 6, 5, 7])
]
theorem tagsOK128_6 : checkFootprintTags host128 6 tags128_6 = true := by decide +kernel
theorem tagLabelsOK128_6 : checkTagLabels models6 tags128_6 = true := by decide +kernel

theorem valueTagged128_0 : bTagged0 host128 tags128_4 tags128_5 tags128_6 = -12012447582259200000000000 := by decide +kernel
theorem valueTagged128_1 : bTagged1 host128 tags128_4 tags128_5 tags128_6 = -4400480256000000000000 := by decide +kernel
theorem valueTagged128_2 : bTagged2 host128 tags128_4 tags128_5 tags128_6 = 385138262112000000000000 := by decide +kernel
theorem valueTagged128_3 : bTagged3 host128 tags128_4 tags128_5 tags128_6 = 0 := by decide +kernel
theorem valueTagged128_4 : bTagged4 host128 tags128_4 tags128_5 tags128_6 = 0 := by decide +kernel
theorem valueTagged128_5 : bTagged5 host128 tags128_4 tags128_5 tags128_6 = -2800507489671197280403200 := by decide +kernel
theorem valueTagged128_6 : bTagged6 host128 tags128_4 tags128_5 tags128_6 = -4925216335920356118931200 := by decide +kernel
theorem valueTagged128_7 : bTagged7 host128 tags128_4 tags128_5 tags128_6 = 14177737825399398927974400 := by decide +kernel
theorem valueTagged128_8 : bTagged8 host128 tags128_4 tags128_5 tags128_6 = 0 := by decide +kernel
theorem valueTagged128_9 : bTagged9 host128 tags128_4 tags128_5 tags128_6 = 0 := by decide +kernel
theorem valueTagged128_10 : bTagged10 host128 tags128_4 tags128_5 tags128_6 = 3040183358424043541740800 := by decide +kernel
theorem valueTagged128_11 : bTagged11 host128 tags128_4 tags128_5 tags128_6 = 4186993108308339495064320 := by decide +kernel
theorem valueTagged128_12 : bTagged12 host128 tags128_4 tags128_5 tags128_6 = 0 := by decide +kernel
theorem valueTagged128_13 : bTagged13 host128 tags128_4 tags128_5 tags128_6 = 0 := by decide +kernel
theorem valueTagged128_14 : bTagged14 host128 tags128_4 tags128_5 tags128_6 = -5022554314873523064499200 := by decide +kernel
theorem valueTagged128_15 : bTagged15 host128 tags128_4 tags128_5 tags128_6 = 0 := by decide +kernel
theorem valueTagged128_16 : bTagged16 host128 tags128_4 tags128_5 tags128_6 = -460343646368024723596800 := by decide +kernel
theorem valueTagged128_17 : bTagged17 host128 tags128_4 tags128_5 tags128_6 = 804032358867722052684480 := by decide +kernel
theorem valueTagged128_18 : bTagged18 host128 tags128_4 tags128_5 tags128_6 = 55015102258843834398240 := by decide +kernel
theorem valueTagged128_19 : bTagged19 host128 tags128_4 tags128_5 tags128_6 = 2518189548378776041182720 := by decide +kernel
end Erdos23Certificate103R1H8Core
