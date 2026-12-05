import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags115_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (13, [0, 1, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [0, 1, 5, 4]),
  (1, [0, 1, 4, 6]),
  (1, [0, 1, 4, 7]),
  (3, [0, 1, 5, 6]),
  (3, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (1, [0, 2, 3, 6]),
  (1, [0, 2, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (12, [0, 3, 4, 5]),
  (1, [3, 4, 0, 6]),
  (1, [3, 4, 0, 7]),
  (1, [0, 5, 3, 6]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (1, [0, 5, 4, 6]),
  (1, [0, 5, 4, 7]),
  (0, [0, 4, 6, 7]),
  (1, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (1, [1, 3, 2, 6]),
  (1, [1, 3, 2, 7]),
  (1, [2, 4, 1, 5]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (3, [3, 1, 4, 5]),
  (3, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (0, [1, 4, 5, 6]),
  (0, [1, 4, 5, 7]),
  (0, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (0, [2, 3, 5, 6]),
  (0, [2, 3, 5, 7]),
  (0, [2, 3, 6, 7]),
  (1, [2, 4, 5, 6]),
  (1, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (1, [3, 4, 5, 6]),
  (1, [3, 4, 5, 7]),
  (1, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK115_4 : checkFootprintTags host115 4 tags115_4 = true := by decide +kernel
theorem tagLabelsOK115_4 : checkTagLabels models4 tags115_4 = true := by decide +kernel

def tags115_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (13, [0, 1, 3, 2, 6]),
  (13, [0, 1, 3, 2, 7]),
  (77, [0, 2, 4, 1, 5]),
  (13, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (11, [0, 1, 2, 5, 6]),
  (11, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (86, [0, 3, 1, 4, 5]),
  (13, [1, 3, 4, 0, 6]),
  (13, [1, 3, 4, 0, 7]),
  (13, [0, 1, 3, 5, 6]),
  (13, [0, 1, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (3, [0, 1, 5, 4, 6]),
  (3, [0, 1, 5, 4, 7]),
  (1, [0, 1, 4, 6, 7]),
  (3, [0, 1, 5, 6, 7]),
  (86, [0, 4, 2, 3, 5]),
  (13, [2, 4, 3, 0, 6]),
  (13, [2, 4, 3, 0, 7]),
  (3, [0, 2, 5, 3, 6]),
  (3, [0, 2, 5, 3, 7]),
  (1, [0, 2, 3, 6, 7]),
  (13, [0, 2, 4, 5, 6]),
  (13, [0, 2, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (3, [0, 2, 5, 6, 7]),
  (12, [0, 3, 4, 5, 6]),
  (12, [0, 3, 4, 5, 7]),
  (1, [3, 4, 0, 6, 7]),
  (1, [0, 5, 3, 6, 7]),
  (1, [0, 5, 4, 6, 7]),
  (13, [3, 4, 2, 1, 5]),
  (13, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (1, [1, 3, 2, 5, 6]),
  (1, [1, 3, 2, 5, 7]),
  (1, [1, 3, 2, 6, 7]),
  (1, [2, 4, 1, 5, 6]),
  (1, [2, 4, 1, 5, 7]),
  (1, [2, 4, 1, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (3, [3, 1, 4, 5, 6]),
  (3, [3, 1, 4, 5, 7]),
  (3, [3, 1, 4, 6, 7]),
  (1, [1, 3, 5, 6, 7]),
  (0, [1, 4, 5, 6, 7]),
  (3, [4, 2, 3, 5, 6]),
  (3, [4, 2, 3, 5, 7]),
  (3, [4, 2, 3, 6, 7]),
  (0, [2, 3, 5, 6, 7]),
  (1, [2, 4, 5, 6, 7]),
  (1, [3, 4, 5, 6, 7])
]
theorem tagsOK115_5 : checkFootprintTags host115 5 tags115_5 = true := by decide +kernel
theorem tagLabelsOK115_5 : checkTagLabels models5 tags115_5 = true := by decide +kernel

def tags115_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (236, [0, 3, 4, 2, 1, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (77, [0, 1, 3, 2, 5, 6]),
  (77, [0, 1, 3, 2, 5, 7]),
  (13, [0, 1, 3, 2, 6, 7]),
  (77, [0, 2, 4, 1, 5, 6]),
  (77, [0, 2, 4, 1, 5, 7]),
  (13, [0, 2, 4, 1, 6, 7]),
  (11, [0, 1, 2, 5, 6, 7]),
  (86, [0, 3, 1, 4, 5, 6]),
  (86, [0, 3, 1, 4, 5, 7]),
  (13, [1, 3, 4, 0, 6, 7]),
  (13, [0, 1, 3, 5, 6, 7]),
  (3, [0, 1, 5, 4, 6, 7]),
  (86, [0, 4, 2, 3, 5, 6]),
  (86, [0, 4, 2, 3, 5, 7]),
  (13, [2, 4, 3, 0, 6, 7]),
  (3, [0, 2, 5, 3, 6, 7]),
  (13, [0, 2, 4, 5, 6, 7]),
  (12, [0, 3, 4, 5, 6, 7]),
  (13, [3, 4, 2, 1, 5, 6]),
  (13, [3, 4, 2, 1, 5, 7]),
  (13, [3, 4, 2, 1, 6, 7]),
  (1, [1, 3, 2, 5, 6, 7]),
  (1, [2, 4, 1, 5, 6, 7]),
  (3, [3, 1, 4, 5, 6, 7]),
  (3, [4, 2, 3, 5, 6, 7])
]
theorem tagsOK115_6 : checkFootprintTags host115 6 tags115_6 = true := by decide +kernel
theorem tagLabelsOK115_6 : checkTagLabels models6 tags115_6 = true := by decide +kernel

theorem valueTagged115_0 : bTagged0 host115 tags115_4 tags115_5 tags115_6 = -19825188483686400000000000 := by decide +kernel
theorem valueTagged115_1 : bTagged1 host115 tags115_4 tags115_5 tags115_6 = 125413687296000000000000 := by decide +kernel
theorem valueTagged115_2 : bTagged2 host115 tags115_4 tags115_5 tags115_6 = -334743066432000000000000 := by decide +kernel
theorem valueTagged115_3 : bTagged3 host115 tags115_4 tags115_5 tags115_6 = 0 := by decide +kernel
theorem valueTagged115_4 : bTagged4 host115 tags115_4 tags115_5 tags115_6 = 0 := by decide +kernel
theorem valueTagged115_5 : bTagged5 host115 tags115_4 tags115_5 tags115_6 = 9440692896456751469548800 := by decide +kernel
theorem valueTagged115_6 : bTagged6 host115 tags115_4 tags115_5 tags115_6 = 9291571252674761818425600 := by decide +kernel
theorem valueTagged115_7 : bTagged7 host115 tags115_4 tags115_5 tags115_6 = -4801835204052675408806400 := by decide +kernel
theorem valueTagged115_8 : bTagged8 host115 tags115_4 tags115_5 tags115_6 = 0 := by decide +kernel
theorem valueTagged115_9 : bTagged9 host115 tags115_4 tags115_5 tags115_6 = 0 := by decide +kernel
theorem valueTagged115_10 : bTagged10 host115 tags115_4 tags115_5 tags115_6 = 0 := by decide +kernel
theorem valueTagged115_11 : bTagged11 host115 tags115_4 tags115_5 tags115_6 = 2744985268477852430319360 := by decide +kernel
theorem valueTagged115_12 : bTagged12 host115 tags115_4 tags115_5 tags115_6 = 0 := by decide +kernel
theorem valueTagged115_13 : bTagged13 host115 tags115_4 tags115_5 tags115_6 = 0 := by decide +kernel
theorem valueTagged115_14 : bTagged14 host115 tags115_4 tags115_5 tags115_6 = -3116932904318825255995200 := by decide +kernel
theorem valueTagged115_15 : bTagged15 host115 tags115_4 tags115_5 tags115_6 = 2077492934014309822435200 := by decide +kernel
theorem valueTagged115_16 : bTagged16 host115 tags115_4 tags115_5 tags115_6 = 0 := by decide +kernel
theorem valueTagged115_17 : bTagged17 host115 tags115_4 tags115_5 tags115_6 = 321394437061293618243840 := by decide +kernel
theorem valueTagged115_18 : bTagged18 host115 tags115_4 tags115_5 tags115_6 = -180875502445925543532480 := by decide +kernel
theorem valueTagged115_19 : bTagged19 host115 tags115_4 tags115_5 tags115_6 = 4199908997465228624535360 := by decide +kernel
end Erdos23Certificate103R1H8Core
