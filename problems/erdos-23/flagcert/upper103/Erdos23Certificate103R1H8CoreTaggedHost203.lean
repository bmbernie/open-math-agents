import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags203_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (3, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (11, [0, 1, 2, 6]),
  (13, [0, 1, 7, 2]),
  (3, [1, 0, 3, 4]),
  (3, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (11, [1, 0, 3, 7]),
  (12, [0, 4, 5, 1]),
  (3, [0, 1, 6, 4]),
  (3, [1, 0, 7, 4]),
  (3, [0, 1, 6, 5]),
  (3, [1, 0, 7, 5]),
  (13, [0, 1, 7, 6]),
  (3, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (13, [0, 2, 3, 6]),
  (3, [2, 0, 3, 7]),
  (12, [0, 4, 5, 2]),
  (3, [0, 2, 6, 4]),
  (1, [0, 2, 4, 7]),
  (3, [0, 2, 6, 5]),
  (1, [0, 2, 5, 7]),
  (3, [0, 2, 6, 7]),
  (1, [4, 5, 0, 3]),
  (1, [0, 6, 3, 4]),
  (0, [0, 3, 4, 7]),
  (1, [0, 6, 3, 5]),
  (0, [0, 3, 5, 7]),
  (1, [0, 6, 3, 7]),
  (12, [0, 4, 5, 6]),
  (1, [4, 5, 0, 7]),
  (1, [0, 6, 4, 7]),
  (1, [0, 6, 5, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (13, [1, 3, 2, 7]),
  (1, [4, 5, 1, 2]),
  (0, [1, 2, 4, 6]),
  (1, [1, 7, 2, 4]),
  (0, [1, 2, 5, 6]),
  (1, [1, 7, 2, 5]),
  (1, [1, 7, 2, 6]),
  (12, [1, 4, 5, 3]),
  (1, [1, 3, 4, 6]),
  (3, [1, 3, 7, 4]),
  (1, [1, 3, 5, 6]),
  (3, [1, 3, 7, 5]),
  (3, [1, 3, 7, 6]),
  (1, [4, 5, 1, 6]),
  (12, [1, 4, 5, 7]),
  (1, [1, 7, 4, 6]),
  (1, [1, 7, 5, 6]),
  (12, [2, 4, 5, 3]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (1, [4, 5, 2, 6]),
  (1, [4, 5, 2, 7]),
  (0, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (1, [4, 5, 3, 6]),
  (1, [4, 5, 3, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (1, [4, 5, 6, 7])
]
theorem tagsOK203_4 : checkFootprintTags host203 4 tags203_4 = true := by decide +kernel
theorem tagLabelsOK203_4 : checkTagLabels models4 tags203_4 = true := by decide +kernel

def tags203_5 : List (RootTag 8) := [
  (30, [0, 3, 1, 2, 4]),
  (30, [0, 3, 1, 2, 5]),
  (94, [0, 3, 1, 2, 6]),
  (94, [1, 2, 0, 3, 7]),
  (76, [0, 4, 5, 1, 2]),
  (11, [0, 1, 2, 6, 4]),
  (13, [0, 1, 7, 2, 4]),
  (11, [0, 1, 2, 6, 5]),
  (13, [0, 1, 7, 2, 5]),
  (77, [0, 1, 7, 2, 6]),
  (76, [1, 4, 5, 0, 3]),
  (13, [0, 1, 3, 6, 4]),
  (11, [1, 0, 3, 7, 4]),
  (13, [0, 1, 3, 6, 5]),
  (11, [1, 0, 3, 7, 5]),
  (77, [1, 0, 6, 3, 7]),
  (76, [0, 4, 5, 1, 6]),
  (76, [1, 4, 5, 0, 7]),
  (13, [0, 1, 7, 6, 4]),
  (13, [0, 1, 7, 6, 5]),
  (76, [2, 4, 5, 0, 3]),
  (13, [0, 2, 3, 6, 4]),
  (3, [2, 0, 3, 4, 7]),
  (13, [0, 2, 3, 6, 5]),
  (3, [2, 0, 3, 5, 7]),
  (13, [0, 2, 3, 6, 7]),
  (76, [0, 4, 5, 2, 6]),
  (12, [0, 4, 5, 2, 7]),
  (3, [0, 2, 6, 4, 7]),
  (3, [0, 2, 6, 5, 7]),
  (12, [0, 4, 5, 6, 3]),
  (1, [4, 5, 0, 3, 7]),
  (1, [0, 6, 3, 4, 7]),
  (1, [0, 6, 3, 5, 7]),
  (12, [0, 4, 5, 6, 7]),
  (76, [3, 4, 5, 1, 2]),
  (3, [3, 1, 2, 4, 6]),
  (13, [1, 3, 2, 7, 4]),
  (3, [3, 1, 2, 5, 6]),
  (13, [1, 3, 2, 7, 5]),
  (13, [1, 3, 2, 7, 6]),
  (1, [4, 5, 1, 2, 6]),
  (12, [1, 4, 5, 7, 2]),
  (1, [1, 7, 2, 4, 6]),
  (1, [1, 7, 2, 5, 6]),
  (12, [1, 4, 5, 3, 6]),
  (76, [1, 4, 5, 3, 7]),
  (3, [1, 3, 7, 4, 6]),
  (3, [1, 3, 7, 5, 6]),
  (12, [1, 4, 5, 7, 6]),
  (12, [2, 4, 5, 3, 6]),
  (12, [2, 4, 5, 3, 7]),
  (1, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (1, [4, 5, 2, 6, 7]),
  (1, [4, 5, 3, 6, 7])
]
theorem tagsOK203_5 : checkFootprintTags host203 5 tags203_5 = true := by decide +kernel
theorem tagLabelsOK203_5 : checkTagLabels models5 tags203_5 = true := by decide +kernel

def tags203_6 : List (RootTag 8) := [
  (3296, [0, 3, 4, 5, 1, 2]),
  (94, [0, 3, 1, 2, 6, 4]),
  (94, [1, 2, 0, 3, 7, 4]),
  (94, [0, 3, 1, 2, 6, 5]),
  (94, [1, 2, 0, 3, 7, 5]),
  (1197, [0, 1, 3, 2, 7, 6]),
  (1100, [0, 4, 5, 1, 2, 6]),
  (1185, [0, 1, 4, 5, 7, 2]),
  (77, [0, 1, 7, 2, 6, 4]),
  (77, [0, 1, 7, 2, 6, 5]),
  (1185, [0, 1, 4, 5, 3, 6]),
  (1100, [1, 4, 5, 0, 3, 7]),
  (77, [1, 0, 6, 3, 7, 4]),
  (77, [1, 0, 6, 3, 7, 5]),
  (1185, [0, 1, 4, 5, 7, 6]),
  (1185, [0, 2, 4, 5, 3, 6]),
  (76, [2, 4, 5, 0, 3, 7]),
  (13, [0, 2, 3, 6, 4, 7]),
  (13, [0, 2, 3, 6, 5, 7]),
  (76, [0, 4, 5, 2, 6, 7]),
  (12, [0, 4, 5, 6, 3, 7]),
  (76, [3, 4, 5, 1, 2, 6]),
  (1185, [1, 3, 4, 5, 2, 7]),
  (13, [1, 3, 2, 7, 4, 6]),
  (13, [1, 3, 2, 7, 5, 6]),
  (12, [1, 4, 5, 7, 2, 6]),
  (76, [1, 4, 5, 3, 7, 6]),
  (12, [2, 4, 5, 3, 6, 7])
]
theorem tagsOK203_6 : checkFootprintTags host203 6 tags203_6 = true := by decide +kernel
theorem tagLabelsOK203_6 : checkTagLabels models6 tags203_6 = true := by decide +kernel

theorem valueTagged203_0 : bTagged0 host203 tags203_4 tags203_5 tags203_6 = -10413657704217600000000000 := by decide +kernel
theorem valueTagged203_1 : bTagged1 host203 tags203_4 tags203_5 tags203_6 = 0 := by decide +kernel
theorem valueTagged203_2 : bTagged2 host203 tags203_4 tags203_5 tags203_6 = 961888092672000000000000 := by decide +kernel
theorem valueTagged203_3 : bTagged3 host203 tags203_4 tags203_5 tags203_6 = 0 := by decide +kernel
theorem valueTagged203_4 : bTagged4 host203 tags203_4 tags203_5 tags203_6 = 0 := by decide +kernel
theorem valueTagged203_5 : bTagged5 host203 tags203_4 tags203_5 tags203_6 = 0 := by decide +kernel
theorem valueTagged203_6 : bTagged6 host203 tags203_4 tags203_5 tags203_6 = -43398749450104689701721600 := by decide +kernel
theorem valueTagged203_7 : bTagged7 host203 tags203_4 tags203_5 tags203_6 = -4307536136205502616908800 := by decide +kernel
theorem valueTagged203_8 : bTagged8 host203 tags203_4 tags203_5 tags203_6 = 0 := by decide +kernel
theorem valueTagged203_9 : bTagged9 host203 tags203_4 tags203_5 tags203_6 = 11219537464973964852134400 := by decide +kernel
theorem valueTagged203_10 : bTagged10 host203 tags203_4 tags203_5 tags203_6 = 0 := by decide +kernel
theorem valueTagged203_11 : bTagged11 host203 tags203_4 tags203_5 tags203_6 = 13963249828453550456908800 := by decide +kernel
theorem valueTagged203_12 : bTagged12 host203 tags203_4 tags203_5 tags203_6 = 3430429984297385925350400 := by decide +kernel
theorem valueTagged203_13 : bTagged13 host203 tags203_4 tags203_5 tags203_6 = 0 := by decide +kernel
theorem valueTagged203_14 : bTagged14 host203 tags203_4 tags203_5 tags203_6 = 0 := by decide +kernel
theorem valueTagged203_15 : bTagged15 host203 tags203_4 tags203_5 tags203_6 = -1957975670691624523737600 := by decide +kernel
theorem valueTagged203_16 : bTagged16 host203 tags203_4 tags203_5 tags203_6 = 0 := by decide +kernel
theorem valueTagged203_17 : bTagged17 host203 tags203_4 tags203_5 tags203_6 = -151005405321756804689280 := by decide +kernel
theorem valueTagged203_18 : bTagged18 host203 tags203_4 tags203_5 tags203_6 = 37966236778378183142400 := by decide +kernel
theorem valueTagged203_19 : bTagged19 host203 tags203_4 tags203_5 tags203_6 = 130993589049289157829120 := by decide +kernel
end Erdos23Certificate103R1H8Core
