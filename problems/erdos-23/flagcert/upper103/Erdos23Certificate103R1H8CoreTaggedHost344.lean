import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags344_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (11, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (30, [0, 3, 1, 6]),
  (30, [0, 3, 1, 7]),
  (11, [1, 0, 4, 5]),
  (13, [0, 1, 4, 6]),
  (13, [0, 1, 4, 7]),
  (13, [0, 1, 5, 6]),
  (13, [0, 1, 5, 7]),
  (11, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (11, [2, 0, 3, 5]),
  (30, [0, 3, 2, 6]),
  (30, [0, 3, 2, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (13, [0, 2, 4, 7]),
  (13, [0, 2, 5, 6]),
  (13, [0, 2, 5, 7]),
  (11, [0, 2, 6, 7]),
  (0, [0, 3, 4, 5]),
  (3, [6, 0, 3, 4]),
  (3, [7, 0, 3, 4]),
  (3, [6, 0, 3, 5]),
  (3, [7, 0, 3, 5]),
  (30, [0, 3, 6, 7]),
  (1, [0, 6, 4, 5]),
  (1, [0, 7, 4, 5]),
  (3, [0, 6, 7, 4]),
  (3, [0, 6, 7, 5]),
  (30, [1, 2, 3, 4]),
  (30, [1, 2, 3, 5]),
  (11, [3, 1, 2, 6]),
  (11, [3, 1, 2, 7]),
  (30, [1, 2, 4, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (11, [1, 3, 4, 5]),
  (13, [1, 3, 6, 4]),
  (13, [1, 3, 7, 4]),
  (13, [1, 3, 6, 5]),
  (13, [1, 3, 7, 5]),
  (11, [3, 1, 6, 7]),
  (3, [1, 4, 5, 6]),
  (3, [1, 4, 5, 7]),
  (1, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (11, [2, 3, 4, 5]),
  (13, [2, 3, 6, 4]),
  (13, [2, 3, 7, 4]),
  (13, [2, 3, 6, 5]),
  (13, [2, 3, 7, 5]),
  (11, [3, 2, 6, 7]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [2, 5, 6, 7]),
  (1, [3, 6, 4, 5]),
  (1, [3, 7, 4, 5]),
  (3, [3, 6, 7, 4]),
  (3, [3, 6, 7, 5]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK344_4 : checkFootprintTags host344 4 tags344_4 = true := by decide +kernel
theorem tagLabelsOK344_4 : checkTagLabels models4 tags344_4 = true := by decide +kernel

def tags344_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (222, [0, 3, 1, 2, 6]),
  (222, [0, 3, 1, 2, 7]),
  (222, [1, 2, 0, 4, 5]),
  (94, [0, 4, 1, 2, 6]),
  (94, [0, 4, 1, 2, 7]),
  (94, [0, 5, 1, 2, 6]),
  (94, [0, 5, 1, 2, 7]),
  (75, [0, 1, 2, 6, 7]),
  (75, [1, 0, 3, 4, 5]),
  (94, [1, 6, 0, 3, 4]),
  (94, [1, 7, 0, 3, 4]),
  (94, [1, 6, 0, 3, 5]),
  (94, [1, 7, 0, 3, 5]),
  (222, [0, 3, 1, 6, 7]),
  (77, [1, 0, 6, 4, 5]),
  (77, [1, 0, 7, 4, 5]),
  (77, [0, 1, 4, 6, 7]),
  (77, [0, 1, 5, 6, 7]),
  (75, [2, 0, 3, 4, 5]),
  (94, [2, 6, 0, 3, 4]),
  (94, [2, 7, 0, 3, 4]),
  (94, [2, 6, 0, 3, 5]),
  (94, [2, 7, 0, 3, 5]),
  (222, [0, 3, 2, 6, 7]),
  (77, [2, 0, 6, 4, 5]),
  (77, [2, 0, 7, 4, 5]),
  (77, [0, 2, 4, 6, 7]),
  (77, [0, 2, 5, 6, 7]),
  (3, [6, 0, 3, 4, 5]),
  (3, [7, 0, 3, 4, 5]),
  (30, [0, 3, 6, 7, 4]),
  (30, [0, 3, 6, 7, 5]),
  (3, [0, 6, 7, 4, 5]),
  (222, [1, 2, 3, 4, 5]),
  (94, [3, 4, 1, 2, 6]),
  (94, [3, 4, 1, 2, 7]),
  (94, [3, 5, 1, 2, 6]),
  (94, [3, 5, 1, 2, 7]),
  (75, [3, 1, 2, 6, 7]),
  (30, [1, 2, 4, 5, 6]),
  (30, [1, 2, 4, 5, 7]),
  (3, [4, 1, 2, 6, 7]),
  (3, [5, 1, 2, 6, 7]),
  (77, [1, 3, 6, 4, 5]),
  (77, [1, 3, 7, 4, 5]),
  (77, [3, 1, 4, 6, 7]),
  (77, [3, 1, 5, 6, 7]),
  (3, [1, 4, 5, 6, 7]),
  (77, [2, 3, 6, 4, 5]),
  (77, [2, 3, 7, 4, 5]),
  (77, [3, 2, 4, 6, 7]),
  (77, [3, 2, 5, 6, 7]),
  (3, [2, 4, 5, 6, 7]),
  (3, [3, 6, 7, 4, 5])
]
theorem tagsOK344_5 : checkFootprintTags host344 5 tags344_5 = true := by decide +kernel
theorem tagLabelsOK344_5 : checkTagLabels models5 tags344_5 = true := by decide +kernel

def tags344_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (3576, [0, 3, 4, 1, 2, 6]),
  (3576, [0, 3, 4, 1, 2, 7]),
  (3576, [0, 3, 5, 1, 2, 6]),
  (3576, [0, 3, 5, 1, 2, 7]),
  (3294, [0, 3, 1, 2, 6, 7]),
  (3302, [1, 2, 0, 6, 4, 5]),
  (3302, [1, 2, 0, 7, 4, 5]),
  (1118, [0, 4, 1, 2, 6, 7]),
  (1118, [0, 5, 1, 2, 6, 7]),
  (1118, [1, 6, 0, 3, 4, 5]),
  (1118, [1, 7, 0, 3, 4, 5]),
  (3302, [0, 3, 1, 4, 6, 7]),
  (3302, [0, 3, 1, 5, 6, 7]),
  (1109, [0, 1, 4, 5, 6, 7]),
  (1118, [2, 6, 0, 3, 4, 5]),
  (1118, [2, 7, 0, 3, 4, 5]),
  (3302, [0, 3, 2, 4, 6, 7]),
  (3302, [0, 3, 2, 5, 6, 7]),
  (1109, [0, 2, 4, 5, 6, 7]),
  (30, [0, 3, 6, 7, 4, 5]),
  (3302, [1, 2, 3, 6, 4, 5]),
  (3302, [1, 2, 3, 7, 4, 5]),
  (1118, [3, 4, 1, 2, 6, 7]),
  (1118, [3, 5, 1, 2, 6, 7]),
  (30, [1, 2, 4, 5, 6, 7]),
  (1109, [1, 3, 6, 7, 4, 5]),
  (1109, [2, 3, 6, 7, 4, 5])
]
theorem tagsOK344_6 : checkFootprintTags host344 6 tags344_6 = true := by decide +kernel
theorem tagLabelsOK344_6 : checkTagLabels models6 tags344_6 = true := by decide +kernel

theorem valueTagged344_0 : bTagged0 host344 tags344_4 tags344_5 tags344_6 = 7594611878707200000000000 := by decide +kernel
theorem valueTagged344_1 : bTagged1 host344 tags344_4 tags344_5 tags344_6 = 0 := by decide +kernel
theorem valueTagged344_2 : bTagged2 host344 tags344_4 tags344_5 tags344_6 = 1627019768448000000000000 := by decide +kernel
theorem valueTagged344_3 : bTagged3 host344 tags344_4 tags344_5 tags344_6 = 287467733485324291240320 := by decide +kernel
theorem valueTagged344_4 : bTagged4 host344 tags344_4 tags344_5 tags344_6 = 0 := by decide +kernel
theorem valueTagged344_5 : bTagged5 host344 tags344_4 tags344_5 tags344_6 = 0 := by decide +kernel
theorem valueTagged344_6 : bTagged6 host344 tags344_4 tags344_5 tags344_6 = 0 := by decide +kernel
theorem valueTagged344_7 : bTagged7 host344 tags344_4 tags344_5 tags344_6 = 0 := by decide +kernel
theorem valueTagged344_8 : bTagged8 host344 tags344_4 tags344_5 tags344_6 = 16563221908394024435558400 := by decide +kernel
theorem valueTagged344_9 : bTagged9 host344 tags344_4 tags344_5 tags344_6 = 0 := by decide +kernel
theorem valueTagged344_10 : bTagged10 host344 tags344_4 tags344_5 tags344_6 = 0 := by decide +kernel
theorem valueTagged344_11 : bTagged11 host344 tags344_4 tags344_5 tags344_6 = 0 := by decide +kernel
theorem valueTagged344_12 : bTagged12 host344 tags344_4 tags344_5 tags344_6 = -21361818773051017331788800 := by decide +kernel
theorem valueTagged344_13 : bTagged13 host344 tags344_4 tags344_5 tags344_6 = 2931955822080000000000000 := by decide +kernel
theorem valueTagged344_14 : bTagged14 host344 tags344_4 tags344_5 tags344_6 = -11651606049118221963878400 := by decide +kernel
theorem valueTagged344_15 : bTagged15 host344 tags344_4 tags344_5 tags344_6 = 9005957458515704718950400 := by decide +kernel
theorem valueTagged344_16 : bTagged16 host344 tags344_4 tags344_5 tags344_6 = 0 := by decide +kernel
theorem valueTagged344_17 : bTagged17 host344 tags344_4 tags344_5 tags344_6 = -2183652691673269907727360 := by decide +kernel
theorem valueTagged344_18 : bTagged18 host344 tags344_4 tags344_5 tags344_6 = -2871423281583971795366400 := by decide +kernel
theorem valueTagged344_19 : bTagged19 host344 tags344_4 tags344_5 tags344_6 = 0 := by decide +kernel
end Erdos23Certificate103R1H8Core
