import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags247_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (13, [1, 3, 5, 0]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [0, 1, 4, 5]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (1, [0, 1, 5, 6]),
  (1, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (13, [2, 3, 5, 0]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [0, 2, 4, 5]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (12, [0, 3, 5, 4]),
  (1, [0, 4, 3, 6]),
  (1, [0, 4, 3, 7]),
  (1, [3, 5, 0, 6]),
  (1, [3, 5, 0, 7]),
  (0, [0, 3, 6, 7]),
  (1, [0, 4, 5, 6]),
  (1, [0, 4, 5, 7]),
  (1, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (11, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (3, [3, 1, 5, 4]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (3, [3, 1, 5, 6]),
  (3, [3, 1, 5, 7]),
  (1, [1, 3, 6, 7]),
  (0, [1, 4, 5, 6]),
  (0, [1, 4, 5, 7]),
  (0, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (3, [3, 2, 5, 4]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (3, [3, 2, 5, 6]),
  (3, [3, 2, 5, 7]),
  (1, [2, 3, 6, 7]),
  (0, [2, 4, 5, 6]),
  (0, [2, 4, 5, 7]),
  (0, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (1, [3, 5, 4, 6]),
  (1, [3, 5, 4, 7]),
  (0, [3, 4, 6, 7]),
  (1, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK247_4 : checkFootprintTags host247 4 tags247_4 = true := by decide +kernel
theorem tagLabelsOK247_4 : checkTagLabels models4 tags247_4 = true := by decide +kernel

def tags247_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [3, 0, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (11, [0, 1, 2, 4, 5]),
  (11, [0, 1, 2, 4, 6]),
  (11, [0, 1, 2, 4, 7]),
  (3, [0, 1, 2, 5, 6]),
  (3, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (86, [0, 3, 1, 5, 4]),
  (13, [0, 1, 3, 4, 6]),
  (13, [0, 1, 3, 4, 7]),
  (13, [1, 3, 5, 0, 6]),
  (13, [1, 3, 5, 0, 7]),
  (3, [1, 0, 3, 6, 7]),
  (3, [0, 1, 4, 5, 6]),
  (3, [0, 1, 4, 5, 7]),
  (3, [0, 1, 4, 6, 7]),
  (1, [0, 1, 5, 6, 7]),
  (86, [0, 3, 2, 5, 4]),
  (13, [0, 2, 3, 4, 6]),
  (13, [0, 2, 3, 4, 7]),
  (13, [2, 3, 5, 0, 6]),
  (13, [2, 3, 5, 0, 7]),
  (3, [2, 0, 3, 6, 7]),
  (3, [0, 2, 4, 5, 6]),
  (3, [0, 2, 4, 5, 7]),
  (3, [0, 2, 4, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (12, [0, 3, 5, 4, 6]),
  (12, [0, 3, 5, 4, 7]),
  (1, [0, 4, 3, 6, 7]),
  (1, [3, 5, 0, 6, 7]),
  (1, [0, 4, 5, 6, 7]),
  (11, [3, 1, 2, 5, 4]),
  (3, [3, 1, 2, 4, 6]),
  (3, [3, 1, 2, 4, 7]),
  (11, [3, 1, 2, 5, 6]),
  (11, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (0, [1, 2, 4, 5, 6]),
  (0, [1, 2, 4, 5, 7]),
  (0, [1, 2, 4, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (3, [3, 1, 5, 4, 6]),
  (3, [3, 1, 5, 4, 7]),
  (1, [1, 3, 4, 6, 7]),
  (3, [3, 1, 5, 6, 7]),
  (0, [1, 4, 5, 6, 7]),
  (3, [3, 2, 5, 4, 6]),
  (3, [3, 2, 5, 4, 7]),
  (1, [2, 3, 4, 6, 7]),
  (3, [3, 2, 5, 6, 7]),
  (0, [2, 4, 5, 6, 7]),
  (1, [3, 5, 4, 6, 7])
]
theorem tagsOK247_5 : checkFootprintTags host247 5 tags247_5 = true := by decide +kernel
theorem tagLabelsOK247_5 : checkTagLabels models5 tags247_5 = true := by decide +kernel

def tags247_6 : List (RootTag 8) := [
  (1182, [0, 3, 1, 2, 5, 4]),
  (94, [0, 3, 1, 2, 4, 6]),
  (94, [0, 3, 1, 2, 4, 7]),
  (94, [3, 0, 1, 2, 5, 6]),
  (94, [3, 0, 1, 2, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (11, [0, 1, 2, 4, 5, 6]),
  (11, [0, 1, 2, 4, 5, 7]),
  (11, [0, 1, 2, 4, 6, 7]),
  (3, [0, 1, 2, 5, 6, 7]),
  (86, [0, 3, 1, 5, 4, 6]),
  (86, [0, 3, 1, 5, 4, 7]),
  (13, [0, 1, 3, 4, 6, 7]),
  (13, [1, 3, 5, 0, 6, 7]),
  (3, [0, 1, 4, 5, 6, 7]),
  (86, [0, 3, 2, 5, 4, 6]),
  (86, [0, 3, 2, 5, 4, 7]),
  (13, [0, 2, 3, 4, 6, 7]),
  (13, [2, 3, 5, 0, 6, 7]),
  (3, [0, 2, 4, 5, 6, 7]),
  (12, [0, 3, 5, 4, 6, 7]),
  (11, [3, 1, 2, 5, 4, 6]),
  (11, [3, 1, 2, 5, 4, 7]),
  (3, [3, 1, 2, 4, 6, 7]),
  (11, [3, 1, 2, 5, 6, 7]),
  (0, [1, 2, 4, 5, 6, 7]),
  (3, [3, 1, 5, 4, 6, 7]),
  (3, [3, 2, 5, 4, 6, 7])
]
theorem tagsOK247_6 : checkFootprintTags host247 6 tags247_6 = true := by decide +kernel
theorem tagLabelsOK247_6 : checkTagLabels models6 tags247_6 = true := by decide +kernel

theorem valueTagged247_0 : bTagged0 host247 tags247_4 tags247_5 tags247_6 = -15890726960640000000000000 := by decide +kernel
theorem valueTagged247_2 : bTagged2 host247 tags247_4 tags247_5 tags247_6 = -334743066432000000000000 := by decide +kernel
theorem valueTagged247_3 : bTagged3 host247 tags247_4 tags247_5 tags247_6 = 0 := by decide +kernel
theorem valueTagged247_5 : bTagged5 host247 tags247_4 tags247_5 tags247_6 = -5336753441384094100358400 := by decide +kernel
theorem valueTagged247_6 : bTagged6 host247 tags247_4 tags247_5 tags247_6 = -90553312472207792601600 := by decide +kernel
theorem valueTagged247_7 : bTagged7 host247 tags247_4 tags247_5 tags247_6 = 8532942151815461804659200 := by decide +kernel
theorem valueTagged247_8 : bTagged8 host247 tags247_4 tags247_5 tags247_6 = 0 := by decide +kernel
theorem valueTagged247_9 : bTagged9 host247 tags247_4 tags247_5 tags247_6 = 121906222848000000000000 := by decide +kernel
theorem valueTagged247_10 : bTagged10 host247 tags247_4 tags247_5 tags247_6 = 0 := by decide +kernel
theorem valueTagged247_11 : bTagged11 host247 tags247_4 tags247_5 tags247_6 = 0 := by decide +kernel
theorem valueTagged247_12 : bTagged12 host247 tags247_4 tags247_5 tags247_6 = 0 := by decide +kernel
theorem valueTagged247_13 : bTagged13 host247 tags247_4 tags247_5 tags247_6 = 0 := by decide +kernel
theorem valueTagged247_14 : bTagged14 host247 tags247_4 tags247_5 tags247_6 = 0 := by decide +kernel
theorem valueTagged247_15 : bTagged15 host247 tags247_4 tags247_5 tags247_6 = 6508134073054037170627200 := by decide +kernel
theorem valueTagged247_16 : bTagged16 host247 tags247_4 tags247_5 tags247_6 = 0 := by decide +kernel
theorem valueTagged247_17 : bTagged17 host247 tags247_4 tags247_5 tags247_6 = 2084396252754735487180800 := by decide +kernel
theorem valueTagged247_18 : bTagged18 host247 tags247_4 tags247_5 tags247_6 = 2072834734296456135427200 := by decide +kernel
theorem valueTagged247_19 : bTagged19 host247 tags247_4 tags247_5 tags247_6 = 3432086692521950540703360 := by decide +kernel
end Erdos23Certificate103R1H8Core
