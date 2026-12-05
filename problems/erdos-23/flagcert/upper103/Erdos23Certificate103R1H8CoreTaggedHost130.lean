import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags130_4 : List (RootTag 8) := [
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
  (13, [0, 5, 6, 1]),
  (3, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (1, [0, 2, 3, 6]),
  (1, [0, 2, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 5, 6, 2]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (12, [0, 3, 4, 5]),
  (1, [3, 4, 0, 6]),
  (1, [3, 4, 0, 7]),
  (3, [5, 0, 6, 3]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (3, [5, 0, 6, 4]),
  (1, [0, 5, 4, 7]),
  (0, [0, 4, 6, 7]),
  (3, [5, 0, 6, 7]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (1, [1, 3, 2, 6]),
  (1, [1, 3, 2, 7]),
  (1, [2, 4, 1, 5]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (1, [5, 6, 1, 2]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (3, [3, 1, 4, 5]),
  (3, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (12, [1, 5, 6, 3]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (1, [5, 6, 1, 4]),
  (0, [1, 4, 5, 7]),
  (0, [1, 4, 6, 7]),
  (1, [5, 6, 1, 7]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (1, [5, 6, 2, 3]),
  (0, [2, 3, 5, 7]),
  (0, [2, 3, 6, 7]),
  (12, [2, 5, 6, 4]),
  (1, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [5, 6, 2, 7]),
  (12, [3, 5, 6, 4]),
  (1, [3, 4, 5, 7]),
  (1, [3, 4, 6, 7]),
  (1, [5, 6, 3, 7]),
  (1, [5, 6, 4, 7])
]
theorem tagsOK130_4 : checkFootprintTags host130 4 tags130_4 = true := by decide +kernel
theorem tagLabelsOK130_4 : checkTagLabels models4 tags130_4 = true := by decide +kernel

def tags130_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (13, [0, 1, 3, 2, 6]),
  (13, [0, 1, 3, 2, 7]),
  (77, [0, 2, 4, 1, 5]),
  (13, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (77, [0, 5, 6, 1, 2]),
  (11, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (86, [0, 3, 1, 4, 5]),
  (13, [1, 3, 4, 0, 6]),
  (13, [1, 3, 4, 0, 7]),
  (86, [1, 5, 0, 6, 3]),
  (13, [0, 1, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (13, [0, 5, 6, 1, 4]),
  (3, [0, 1, 5, 4, 7]),
  (1, [0, 1, 4, 6, 7]),
  (13, [0, 5, 6, 1, 7]),
  (86, [0, 4, 2, 3, 5]),
  (13, [2, 4, 3, 0, 6]),
  (13, [2, 4, 3, 0, 7]),
  (13, [0, 5, 6, 2, 3]),
  (3, [0, 2, 5, 3, 7]),
  (1, [0, 2, 3, 6, 7]),
  (86, [2, 5, 0, 6, 4]),
  (13, [0, 2, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (13, [0, 5, 6, 2, 7]),
  (76, [5, 3, 4, 0, 6]),
  (12, [0, 3, 4, 5, 7]),
  (1, [3, 4, 0, 6, 7]),
  (3, [5, 0, 6, 3, 7]),
  (3, [5, 0, 6, 4, 7]),
  (13, [3, 4, 2, 1, 5]),
  (13, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (12, [1, 5, 6, 3, 2]),
  (1, [1, 3, 2, 5, 7]),
  (1, [1, 3, 2, 6, 7]),
  (12, [2, 5, 6, 4, 1]),
  (1, [2, 4, 1, 5, 7]),
  (1, [2, 4, 1, 6, 7]),
  (1, [5, 6, 1, 2, 7]),
  (76, [3, 5, 6, 1, 4]),
  (3, [3, 1, 4, 5, 7]),
  (3, [3, 1, 4, 6, 7]),
  (12, [1, 5, 6, 3, 7]),
  (1, [5, 6, 1, 4, 7]),
  (76, [4, 5, 6, 2, 3]),
  (3, [4, 2, 3, 5, 7]),
  (3, [4, 2, 3, 6, 7]),
  (1, [5, 6, 2, 3, 7]),
  (12, [2, 5, 6, 4, 7]),
  (12, [3, 5, 6, 4, 7])
]
theorem tagsOK130_5 : checkFootprintTags host130 5 tags130_5 = true := by decide +kernel
theorem tagLabelsOK130_5 : checkTagLabels models5 tags130_5 = true := by decide +kernel

def tags130_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (236, [0, 3, 4, 2, 1, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (1187, [0, 1, 5, 6, 3, 2]),
  (77, [0, 1, 3, 2, 5, 7]),
  (13, [0, 1, 3, 2, 6, 7]),
  (1187, [0, 2, 5, 6, 4, 1]),
  (77, [0, 2, 4, 1, 5, 7]),
  (13, [0, 2, 4, 1, 6, 7]),
  (77, [0, 5, 6, 1, 2, 7]),
  (1196, [3, 5, 0, 1, 6, 4]),
  (86, [0, 3, 1, 4, 5, 7]),
  (13, [1, 3, 4, 0, 6, 7]),
  (86, [1, 5, 0, 6, 3, 7]),
  (13, [0, 5, 6, 1, 4, 7]),
  (1196, [4, 5, 0, 2, 6, 3]),
  (86, [0, 4, 2, 3, 5, 7]),
  (13, [2, 4, 3, 0, 6, 7]),
  (13, [0, 5, 6, 2, 3, 7]),
  (86, [2, 5, 0, 6, 4, 7]),
  (76, [5, 3, 4, 0, 6, 7]),
  (1185, [3, 4, 5, 6, 2, 1]),
  (13, [3, 4, 2, 1, 5, 7]),
  (13, [3, 4, 2, 1, 6, 7]),
  (12, [1, 5, 6, 3, 2, 7]),
  (12, [2, 5, 6, 4, 1, 7]),
  (76, [3, 5, 6, 1, 4, 7]),
  (76, [4, 5, 6, 2, 3, 7])
]
theorem tagsOK130_6 : checkFootprintTags host130 6 tags130_6 = true := by decide +kernel
theorem tagLabelsOK130_6 : checkTagLabels models6 tags130_6 = true := by decide +kernel

theorem valueTagged130_0 : bTagged0 host130 tags130_4 tags130_5 tags130_6 = -13381211795212800000000000 := by decide +kernel
theorem valueTagged130_1 : bTagged1 host130 tags130_4 tags130_5 tags130_6 = 0 := by decide +kernel
theorem valueTagged130_2 : bTagged2 host130 tags130_4 tags130_5 tags130_6 = 371121192384000000000000 := by decide +kernel
theorem valueTagged130_3 : bTagged3 host130 tags130_4 tags130_5 tags130_6 = 0 := by decide +kernel
theorem valueTagged130_4 : bTagged4 host130 tags130_4 tags130_5 tags130_6 = 0 := by decide +kernel
theorem valueTagged130_5 : bTagged5 host130 tags130_4 tags130_5 tags130_6 = 0 := by decide +kernel
theorem valueTagged130_6 : bTagged6 host130 tags130_4 tags130_5 tags130_6 = 8977390239355273981728000 := by decide +kernel
theorem valueTagged130_7 : bTagged7 host130 tags130_4 tags130_5 tags130_6 = 1934641156620272463417600 := by decide +kernel
theorem valueTagged130_8 : bTagged8 host130 tags130_4 tags130_5 tags130_6 = 0 := by decide +kernel
theorem valueTagged130_9 : bTagged9 host130 tags130_4 tags130_5 tags130_6 = -1067947855042054838832000 := by decide +kernel
theorem valueTagged130_10 : bTagged10 host130 tags130_4 tags130_5 tags130_6 = -541393798821522069772800 := by decide +kernel
theorem valueTagged130_11 : bTagged11 host130 tags130_4 tags130_5 tags130_6 = 6002422993813975132619520 := by decide +kernel
theorem valueTagged130_12 : bTagged12 host130 tags130_4 tags130_5 tags130_6 = 0 := by decide +kernel
theorem valueTagged130_13 : bTagged13 host130 tags130_4 tags130_5 tags130_6 = 0 := by decide +kernel
theorem valueTagged130_14 : bTagged14 host130 tags130_4 tags130_5 tags130_6 = 0 := by decide +kernel
theorem valueTagged130_15 : bTagged15 host130 tags130_4 tags130_5 tags130_6 = -4457912917499935243430400 := by decide +kernel
theorem valueTagged130_16 : bTagged16 host130 tags130_4 tags130_5 tags130_6 = 0 := by decide +kernel
theorem valueTagged130_17 : bTagged17 host130 tags130_4 tags130_5 tags130_6 = 645666323716984944913920 := by decide +kernel
theorem valueTagged130_18 : bTagged18 host130 tags130_4 tags130_5 tags130_6 = 197859485824326857416320 := by decide +kernel
theorem valueTagged130_19 : bTagged19 host130 tags130_4 tags130_5 tags130_6 = 1261174567111755527520000 := by decide +kernel
end Erdos23Certificate103R1H8Core
