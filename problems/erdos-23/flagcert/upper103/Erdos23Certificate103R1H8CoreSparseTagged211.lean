import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags211_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [0, 1, 4, 5]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (3, [0, 1, 5, 6]),
  (3, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (11, [0, 2, 4, 5]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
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
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (1, [1, 3, 4, 5]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (0, [1, 4, 5, 6]),
  (0, [1, 4, 5, 7]),
  (0, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (1, [2, 3, 4, 5]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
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
theorem tagsOK211_4 : checkFootprintTags host211 4 tags211_4 = true := by decide +kernel
theorem tagLabelsOK211_4 : checkTagLabels models4 tags211_4 = true := by decide +kernel

def tags211_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (75, [0, 1, 2, 4, 5]),
  (11, [0, 1, 2, 4, 6]),
  (11, [0, 1, 2, 4, 7]),
  (11, [0, 1, 2, 5, 6]),
  (11, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (77, [0, 1, 3, 4, 5]),
  (13, [0, 1, 3, 4, 6]),
  (13, [0, 1, 3, 4, 7]),
  (13, [0, 1, 3, 5, 6]),
  (13, [0, 1, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (11, [0, 1, 4, 5, 6]),
  (11, [0, 1, 4, 5, 7]),
  (3, [0, 1, 4, 6, 7]),
  (3, [0, 1, 5, 6, 7]),
  (77, [0, 2, 3, 4, 5]),
  (13, [0, 2, 3, 4, 6]),
  (13, [0, 2, 3, 4, 7]),
  (13, [0, 2, 3, 5, 6]),
  (13, [0, 2, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (11, [0, 2, 4, 5, 6]),
  (11, [0, 2, 4, 5, 7]),
  (3, [0, 2, 4, 6, 7]),
  (3, [0, 2, 5, 6, 7]),
  (3, [0, 4, 5, 3, 6]),
  (3, [0, 4, 5, 3, 7]),
  (1, [0, 4, 3, 6, 7]),
  (1, [0, 5, 3, 6, 7]),
  (3, [0, 4, 5, 6, 7]),
  (3, [3, 1, 2, 4, 5]),
  (3, [3, 1, 2, 4, 6]),
  (3, [3, 1, 2, 4, 7]),
  (3, [3, 1, 2, 5, 6]),
  (3, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (0, [1, 2, 4, 5, 6]),
  (0, [1, 2, 4, 5, 7]),
  (0, [1, 2, 4, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (1, [1, 3, 4, 5, 6]),
  (1, [1, 3, 4, 5, 7]),
  (1, [1, 3, 4, 6, 7]),
  (1, [1, 3, 5, 6, 7]),
  (0, [1, 4, 5, 6, 7]),
  (1, [2, 3, 4, 5, 6]),
  (1, [2, 3, 4, 5, 7]),
  (1, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (0, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK211_5 : checkFootprintTags host211 5 tags211_5 = true := by decide +kernel
theorem tagLabelsOK211_5 : checkTagLabels models5 tags211_5 = true := by decide +kernel

def tags211_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (94, [0, 3, 1, 2, 4, 6]),
  (94, [0, 3, 1, 2, 4, 7]),
  (94, [0, 3, 1, 2, 5, 6]),
  (94, [0, 3, 1, 2, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (75, [0, 1, 2, 4, 5, 6]),
  (75, [0, 1, 2, 4, 5, 7]),
  (11, [0, 1, 2, 4, 6, 7]),
  (11, [0, 1, 2, 5, 6, 7]),
  (77, [0, 1, 3, 4, 5, 6]),
  (77, [0, 1, 3, 4, 5, 7]),
  (13, [0, 1, 3, 4, 6, 7]),
  (13, [0, 1, 3, 5, 6, 7]),
  (11, [0, 1, 4, 5, 6, 7]),
  (77, [0, 2, 3, 4, 5, 6]),
  (77, [0, 2, 3, 4, 5, 7]),
  (13, [0, 2, 3, 4, 6, 7]),
  (13, [0, 2, 3, 5, 6, 7]),
  (11, [0, 2, 4, 5, 6, 7]),
  (3, [0, 4, 5, 3, 6, 7]),
  (3, [3, 1, 2, 4, 5, 6]),
  (3, [3, 1, 2, 4, 5, 7]),
  (3, [3, 1, 2, 4, 6, 7]),
  (3, [3, 1, 2, 5, 6, 7]),
  (0, [1, 2, 4, 5, 6, 7]),
  (1, [1, 3, 4, 5, 6, 7]),
  (1, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK211_6 : checkFootprintTags host211 6 tags211_6 = true := by decide +kernel
theorem tagLabelsOK211_6 : checkTagLabels models6 tags211_6 = true := by decide +kernel

theorem valueTagged211_0 : bTagged0 host211 tags211_4 tags211_5 tags211_6 = -12644367831014400000000000 := by decide +kernel
theorem valueTagged211_2 : bTagged2 host211 tags211_4 tags211_5 tags211_6 = 763036643232000000000000 := by decide +kernel
theorem valueTagged211_3 : bTagged3 host211 tags211_4 tags211_5 tags211_6 = 0 := by decide +kernel
theorem valueTagged211_5 : bTagged5 host211 tags211_4 tags211_5 tags211_6 = 11850746171861645801049600 := by decide +kernel
theorem valueTagged211_6 : bTagged6 host211 tags211_4 tags211_5 tags211_6 = -2298087254939842463155200 := by decide +kernel
theorem valueTagged211_7 : bTagged7 host211 tags211_4 tags211_5 tags211_6 = 251976729254047122124800 := by decide +kernel
theorem valueTagged211_8 : bTagged8 host211 tags211_4 tags211_5 tags211_6 = 1272335352167122899609600 := by decide +kernel
theorem valueTagged211_9 : bTagged9 host211 tags211_4 tags211_5 tags211_6 = 0 := by decide +kernel
theorem valueTagged211_10 : bTagged10 host211 tags211_4 tags211_5 tags211_6 = 0 := by decide +kernel
theorem valueTagged211_11 : bTagged11 host211 tags211_4 tags211_5 tags211_6 = 0 := by decide +kernel
theorem valueTagged211_12 : bTagged12 host211 tags211_4 tags211_5 tags211_6 = 0 := by decide +kernel
theorem valueTagged211_13 : bTagged13 host211 tags211_4 tags211_5 tags211_6 = 0 := by decide +kernel
theorem valueTagged211_14 : bTagged14 host211 tags211_4 tags211_5 tags211_6 = -4769636854795884699744000 := by decide +kernel
theorem valueTagged211_15 : bTagged15 host211 tags211_4 tags211_5 tags211_6 = 2288766827491267961548800 := by decide +kernel
theorem valueTagged211_16 : bTagged16 host211 tags211_4 tags211_5 tags211_6 = 0 := by decide +kernel
theorem valueTagged211_17 : bTagged17 host211 tags211_4 tags211_5 tags211_6 = 100009365420176643308160 := by decide +kernel
theorem valueTagged211_18 : bTagged18 host211 tags211_4 tags211_5 tags211_6 = 1007825461324384867512000 := by decide +kernel
theorem valueTagged211_19 : bTagged19 host211 tags211_4 tags211_5 tags211_6 = 3256901166923258632896000 := by decide +kernel
end Erdos23Certificate103R1H8Core
