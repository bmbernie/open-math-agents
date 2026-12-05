import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags43_4 : List (RootTag 8) := [
  (11, [0, 1, 2, 3]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (13, [0, 1, 6, 2]),
  (13, [0, 1, 7, 2]),
  (11, [0, 1, 3, 4]),
  (13, [0, 1, 5, 3]),
  (13, [0, 1, 6, 3]),
  (13, [0, 1, 7, 3]),
  (13, [0, 1, 5, 4]),
  (13, [0, 1, 6, 4]),
  (13, [0, 1, 7, 4]),
  (11, [1, 0, 5, 6]),
  (11, [1, 0, 5, 7]),
  (11, [1, 0, 6, 7]),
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
  (1, [1, 7, 2, 3]),
  (1, [1, 5, 2, 4]),
  (1, [1, 6, 2, 4]),
  (1, [1, 7, 2, 4]),
  (3, [1, 5, 6, 2]),
  (3, [1, 5, 7, 2]),
  (3, [1, 6, 7, 2]),
  (1, [1, 5, 3, 4]),
  (1, [1, 6, 3, 4]),
  (1, [1, 7, 3, 4]),
  (3, [1, 5, 6, 3]),
  (3, [1, 5, 7, 3]),
  (3, [1, 6, 7, 3]),
  (3, [1, 5, 6, 4]),
  (3, [1, 5, 7, 4]),
  (3, [1, 6, 7, 4]),
  (11, [1, 5, 6, 7]),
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
theorem tagsOK43_4 : checkFootprintTags host43 4 tags43_4 = true := by decide +kernel
theorem tagLabelsOK43_4 : checkTagLabels models4 tags43_4 = true := by decide +kernel

def tags43_5 : List (RootTag 8) := [
  (75, [0, 1, 2, 3, 4]),
  (77, [0, 1, 5, 2, 3]),
  (77, [0, 1, 6, 2, 3]),
  (77, [0, 1, 7, 2, 3]),
  (77, [0, 1, 5, 2, 4]),
  (77, [0, 1, 6, 2, 4]),
  (77, [0, 1, 7, 2, 4]),
  (77, [1, 0, 2, 5, 6]),
  (77, [1, 0, 2, 5, 7]),
  (77, [1, 0, 2, 6, 7]),
  (77, [0, 1, 5, 3, 4]),
  (77, [0, 1, 6, 3, 4]),
  (77, [0, 1, 7, 3, 4]),
  (77, [1, 0, 3, 5, 6]),
  (77, [1, 0, 3, 5, 7]),
  (77, [1, 0, 3, 6, 7]),
  (77, [1, 0, 4, 5, 6]),
  (77, [1, 0, 4, 5, 7]),
  (77, [1, 0, 4, 6, 7]),
  (75, [1, 0, 5, 6, 7]),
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
  (1, [1, 7, 2, 3, 4]),
  (3, [1, 5, 6, 2, 3]),
  (3, [1, 5, 7, 2, 3]),
  (3, [1, 6, 7, 2, 3]),
  (3, [1, 5, 6, 2, 4]),
  (3, [1, 5, 7, 2, 4]),
  (3, [1, 6, 7, 2, 4]),
  (11, [1, 5, 6, 7, 2]),
  (3, [1, 5, 6, 3, 4]),
  (3, [1, 5, 7, 3, 4]),
  (3, [1, 6, 7, 3, 4]),
  (11, [1, 5, 6, 7, 3]),
  (11, [1, 5, 6, 7, 4]),
  (0, [2, 3, 4, 5, 6]),
  (0, [2, 3, 4, 5, 7]),
  (0, [2, 3, 4, 6, 7]),
  (0, [2, 3, 5, 6, 7]),
  (0, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK43_5 : checkFootprintTags host43 5 tags43_5 = true := by decide +kernel
theorem tagLabelsOK43_5 : checkTagLabels models5 tags43_5 = true := by decide +kernel

def tags43_6 : List (RootTag 8) := [
  (1101, [0, 1, 5, 2, 3, 4]),
  (1101, [0, 1, 6, 2, 3, 4]),
  (1101, [0, 1, 7, 2, 3, 4]),
  (1109, [0, 1, 5, 6, 2, 3]),
  (1109, [0, 1, 5, 7, 2, 3]),
  (1109, [0, 1, 6, 7, 2, 3]),
  (1109, [0, 1, 5, 6, 2, 4]),
  (1109, [0, 1, 5, 7, 2, 4]),
  (1109, [0, 1, 6, 7, 2, 4]),
  (1101, [1, 0, 2, 5, 6, 7]),
  (1109, [0, 1, 5, 6, 3, 4]),
  (1109, [0, 1, 5, 7, 3, 4]),
  (1109, [0, 1, 6, 7, 3, 4]),
  (1101, [1, 0, 3, 5, 6, 7]),
  (1101, [1, 0, 4, 5, 6, 7]),
  (11, [0, 2, 3, 4, 5, 6]),
  (11, [0, 2, 3, 4, 5, 7]),
  (11, [0, 2, 3, 4, 6, 7]),
  (3, [0, 2, 3, 5, 6, 7]),
  (3, [0, 2, 4, 5, 6, 7]),
  (3, [0, 3, 4, 5, 6, 7]),
  (3, [1, 5, 6, 2, 3, 4]),
  (3, [1, 5, 7, 2, 3, 4]),
  (3, [1, 6, 7, 2, 3, 4]),
  (11, [1, 5, 6, 7, 2, 3]),
  (11, [1, 5, 6, 7, 2, 4]),
  (11, [1, 5, 6, 7, 3, 4]),
  (0, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK43_6 : checkFootprintTags host43 6 tags43_6 = true := by decide +kernel
theorem tagLabelsOK43_6 : checkTagLabels models6 tags43_6 = true := by decide +kernel

theorem valueTagged43_0 : bTagged0 host43 tags43_4 tags43_5 tags43_6 = -10587223546905600000000000 := by decide +kernel
theorem valueTagged43_2 : bTagged2 host43 tags43_4 tags43_5 tags43_6 = 1407312719424000000000000 := by decide +kernel
theorem valueTagged43_3 : bTagged3 host43 tags43_4 tags43_5 tags43_6 = 0 := by decide +kernel
theorem valueTagged43_5 : bTagged5 host43 tags43_4 tags43_5 tags43_6 = 9100219146692891206291200 := by decide +kernel
theorem valueTagged43_6 : bTagged6 host43 tags43_4 tags43_5 tags43_6 = 0 := by decide +kernel
theorem valueTagged43_7 : bTagged7 host43 tags43_4 tags43_5 tags43_6 = -1554197586192215668800000 := by decide +kernel
theorem valueTagged43_8 : bTagged8 host43 tags43_4 tags43_5 tags43_6 = -8977157331239899466784000 := by decide +kernel
theorem valueTagged43_9 : bTagged9 host43 tags43_4 tags43_5 tags43_6 = 0 := by decide +kernel
theorem valueTagged43_10 : bTagged10 host43 tags43_4 tags43_5 tags43_6 = 0 := by decide +kernel
theorem valueTagged43_11 : bTagged11 host43 tags43_4 tags43_5 tags43_6 = 0 := by decide +kernel
theorem valueTagged43_12 : bTagged12 host43 tags43_4 tags43_5 tags43_6 = 0 := by decide +kernel
theorem valueTagged43_13 : bTagged13 host43 tags43_4 tags43_5 tags43_6 = 0 := by decide +kernel
theorem valueTagged43_14 : bTagged14 host43 tags43_4 tags43_5 tags43_6 = 0 := by decide +kernel
theorem valueTagged43_15 : bTagged15 host43 tags43_4 tags43_5 tags43_6 = 0 := by decide +kernel
theorem valueTagged43_16 : bTagged16 host43 tags43_4 tags43_5 tags43_6 = 0 := by decide +kernel
theorem valueTagged43_17 : bTagged17 host43 tags43_4 tags43_5 tags43_6 = 3403776001893352659072000 := by decide +kernel
theorem valueTagged43_18 : bTagged18 host43 tags43_4 tags43_5 tags43_6 = 3070805628040034151196800 := by decide +kernel
theorem valueTagged43_19 : bTagged19 host43 tags43_4 tags43_5 tags43_6 = -1627889563198603427656320 := by decide +kernel
end Erdos23Certificate103R1H8Core
