import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags333_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (30, [0, 5, 1, 2]),
  (13, [0, 1, 6, 2]),
  (13, [0, 1, 7, 2]),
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
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (11, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [2, 0, 5, 6]),
  (3, [2, 0, 5, 7]),
  (1, [0, 2, 6, 7]),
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
  (13, [1, 3, 2, 6]),
  (13, [1, 3, 2, 7]),
  (30, [1, 2, 4, 5]),
  (13, [1, 4, 2, 6]),
  (13, [1, 4, 2, 7]),
  (13, [1, 5, 2, 6]),
  (13, [1, 5, 2, 7]),
  (3, [1, 6, 7, 2]),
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
  (3, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (3, [2, 3, 5, 6]),
  (3, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK333_4 : checkFootprintTags host333 4 tags333_4 = true := by decide +kernel
theorem tagLabelsOK333_4 : checkTagLabels models4 tags333_4 = true := by decide +kernel

def tags333_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (94, [1, 2, 0, 3, 6]),
  (94, [1, 2, 0, 3, 7]),
  (222, [1, 2, 0, 4, 5]),
  (94, [1, 2, 0, 4, 6]),
  (94, [1, 2, 0, 4, 7]),
  (94, [1, 2, 0, 5, 6]),
  (94, [1, 2, 0, 5, 7]),
  (77, [1, 0, 2, 6, 7]),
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
  (11, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (11, [2, 0, 3, 5, 6]),
  (11, [2, 0, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (11, [2, 0, 4, 5, 6]),
  (11, [2, 0, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (3, [2, 0, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6]),
  (0, [0, 3, 4, 5, 7]),
  (0, [0, 3, 4, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
  (222, [1, 2, 3, 4, 5]),
  (94, [1, 2, 3, 4, 6]),
  (94, [1, 2, 3, 4, 7]),
  (94, [1, 2, 3, 5, 6]),
  (94, [1, 2, 3, 5, 7]),
  (77, [1, 3, 2, 6, 7]),
  (94, [1, 2, 4, 5, 6]),
  (94, [1, 2, 4, 5, 7]),
  (77, [1, 4, 2, 6, 7]),
  (77, [1, 5, 2, 6, 7]),
  (75, [1, 3, 4, 5, 6]),
  (75, [1, 3, 4, 5, 7]),
  (75, [1, 3, 4, 6, 7]),
  (75, [1, 3, 5, 6, 7]),
  (75, [1, 4, 5, 6, 7]),
  (11, [2, 3, 4, 5, 6]),
  (11, [2, 3, 4, 5, 7]),
  (3, [2, 3, 4, 6, 7]),
  (3, [2, 3, 5, 6, 7]),
  (3, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK333_5 : checkFootprintTags host333 5 tags333_5 = true := by decide +kernel
theorem tagLabelsOK333_5 : checkTagLabels models5 tags333_5 = true := by decide +kernel

def tags333_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (1246, [1, 2, 0, 3, 4, 6]),
  (1246, [1, 2, 0, 3, 4, 7]),
  (1246, [1, 2, 0, 3, 5, 6]),
  (1246, [1, 2, 0, 3, 5, 7]),
  (1118, [1, 2, 0, 3, 6, 7]),
  (1246, [1, 2, 0, 4, 5, 6]),
  (1246, [1, 2, 0, 4, 5, 7]),
  (1118, [1, 2, 0, 4, 6, 7]),
  (1118, [1, 2, 0, 5, 6, 7]),
  (1099, [1, 0, 3, 4, 5, 6]),
  (1099, [1, 0, 3, 4, 5, 7]),
  (1099, [1, 0, 3, 4, 6, 7]),
  (1099, [1, 0, 3, 5, 6, 7]),
  (1099, [1, 0, 4, 5, 6, 7]),
  (75, [2, 0, 3, 4, 5, 6]),
  (75, [2, 0, 3, 4, 5, 7]),
  (11, [2, 0, 3, 4, 6, 7]),
  (11, [2, 0, 3, 5, 6, 7]),
  (11, [2, 0, 4, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6, 7]),
  (1246, [1, 2, 3, 4, 5, 6]),
  (1246, [1, 2, 3, 4, 5, 7]),
  (1118, [1, 2, 3, 4, 6, 7]),
  (1118, [1, 2, 3, 5, 6, 7]),
  (1118, [1, 2, 4, 5, 6, 7]),
  (1099, [1, 3, 4, 5, 6, 7]),
  (11, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK333_6 : checkFootprintTags host333 6 tags333_6 = true := by decide +kernel
theorem tagLabelsOK333_6 : checkTagLabels models6 tags333_6 = true := by decide +kernel

theorem valueTagged333_0 : bTagged0 host333 tags333_4 tags333_5 tags333_6 = 3164501463552000000000000 := by decide +kernel
theorem valueTagged333_2 : bTagged2 host333 tags333_4 tags333_5 tags333_6 = -2695864871808000000000000 := by decide +kernel
theorem valueTagged333_3 : bTagged3 host333 tags333_4 tags333_5 tags333_6 = 5776421739415732481243520 := by decide +kernel
theorem valueTagged333_5 : bTagged5 host333 tags333_4 tags333_5 tags333_6 = -18876261793581410695948800 := by decide +kernel
theorem valueTagged333_6 : bTagged6 host333 tags333_4 tags333_5 tags333_6 = 0 := by decide +kernel
theorem valueTagged333_7 : bTagged7 host333 tags333_4 tags333_5 tags333_6 = 0 := by decide +kernel
theorem valueTagged333_8 : bTagged8 host333 tags333_4 tags333_5 tags333_6 = 2891558453109969296102400 := by decide +kernel
theorem valueTagged333_9 : bTagged9 host333 tags333_4 tags333_5 tags333_6 = 0 := by decide +kernel
theorem valueTagged333_10 : bTagged10 host333 tags333_4 tags333_5 tags333_6 = 10176771273984000000000000 := by decide +kernel
theorem valueTagged333_11 : bTagged11 host333 tags333_4 tags333_5 tags333_6 = 0 := by decide +kernel
theorem valueTagged333_12 : bTagged12 host333 tags333_4 tags333_5 tags333_6 = 0 := by decide +kernel
theorem valueTagged333_13 : bTagged13 host333 tags333_4 tags333_5 tags333_6 = 5615989700598359097868800 := by decide +kernel
theorem valueTagged333_14 : bTagged14 host333 tags333_4 tags333_5 tags333_6 = 0 := by decide +kernel
theorem valueTagged333_15 : bTagged15 host333 tags333_4 tags333_5 tags333_6 = 0 := by decide +kernel
theorem valueTagged333_16 : bTagged16 host333 tags333_4 tags333_5 tags333_6 = 1806879085286400000000000 := by decide +kernel
theorem valueTagged333_17 : bTagged17 host333 tags333_4 tags333_5 tags333_6 = 2015547541214396388480000 := by decide +kernel
theorem valueTagged333_18 : bTagged18 host333 tags333_4 tags333_5 tags333_6 = -1721709257399973622886400 := by decide +kernel
theorem valueTagged333_19 : bTagged19 host333 tags333_4 tags333_5 tags333_6 = -4470785138077553474695680 := by decide +kernel
end Erdos23Certificate103R1H8Core
