import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags320_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (13, [0, 1, 5, 2]),
  (13, [0, 2, 6, 1]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (3, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [2, 0, 4, 5]),
  (11, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [2, 0, 6, 5]),
  (1, [0, 2, 5, 7]),
  (3, [2, 0, 6, 7]),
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
  (13, [1, 3, 2, 5]),
  (13, [2, 3, 1, 6]),
  (3, [3, 1, 2, 7]),
  (13, [1, 4, 2, 5]),
  (13, [2, 4, 1, 6]),
  (3, [4, 1, 2, 7]),
  (12, [1, 2, 6, 5]),
  (1, [1, 5, 2, 7]),
  (1, [2, 6, 1, 7]),
  (11, [1, 3, 4, 5]),
  (3, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (3, [1, 4, 5, 6]),
  (3, [1, 4, 5, 7]),
  (1, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (3, [2, 3, 4, 5]),
  (11, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (3, [2, 3, 6, 5]),
  (1, [2, 3, 5, 7]),
  (3, [2, 3, 6, 7]),
  (3, [2, 4, 6, 5]),
  (1, [2, 4, 5, 7]),
  (3, [2, 4, 6, 7]),
  (1, [2, 6, 5, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK320_4 : checkFootprintTags host320 4 tags320_4 = true := by decide +kernel
theorem tagLabelsOK320_4 : checkTagLabels models4 tags320_4 = true := by decide +kernel

def tags320_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [2, 1, 0, 3, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [1, 2, 0, 4, 5]),
  (94, [2, 1, 0, 4, 6]),
  (30, [0, 4, 1, 2, 7]),
  (86, [1, 2, 0, 6, 5]),
  (13, [0, 1, 5, 2, 7]),
  (13, [0, 2, 6, 1, 7]),
  (75, [1, 0, 3, 4, 5]),
  (11, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (11, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (11, [1, 0, 4, 5, 6]),
  (11, [1, 0, 4, 5, 7]),
  (3, [1, 0, 4, 6, 7]),
  (3, [1, 0, 5, 6, 7]),
  (11, [2, 0, 3, 4, 5]),
  (75, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (11, [2, 0, 3, 6, 5]),
  (3, [2, 0, 3, 5, 7]),
  (11, [2, 0, 3, 6, 7]),
  (11, [2, 0, 4, 6, 5]),
  (3, [2, 0, 4, 5, 7]),
  (11, [2, 0, 4, 6, 7]),
  (3, [2, 0, 6, 5, 7]),
  (0, [0, 3, 4, 5, 6]),
  (0, [0, 3, 4, 5, 7]),
  (0, [0, 3, 4, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
  (94, [1, 2, 3, 4, 5]),
  (94, [2, 1, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (86, [1, 2, 3, 6, 5]),
  (13, [1, 3, 2, 5, 7]),
  (13, [2, 3, 1, 6, 7]),
  (86, [1, 2, 4, 6, 5]),
  (13, [1, 4, 2, 5, 7]),
  (13, [2, 4, 1, 6, 7]),
  (12, [1, 2, 6, 5, 7]),
  (11, [1, 3, 4, 5, 6]),
  (11, [1, 3, 4, 5, 7]),
  (3, [1, 3, 4, 6, 7]),
  (3, [1, 3, 5, 6, 7]),
  (3, [1, 4, 5, 6, 7]),
  (11, [2, 3, 4, 6, 5]),
  (3, [2, 3, 4, 5, 7]),
  (11, [2, 3, 4, 6, 7]),
  (3, [2, 3, 6, 5, 7]),
  (3, [2, 4, 6, 5, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK320_5 : checkFootprintTags host320 5 tags320_5 = true := by decide +kernel
theorem tagLabelsOK320_5 : checkTagLabels models5 tags320_5 = true := by decide +kernel

def tags320_6 : List (RootTag 8) := [
  (1246, [1, 2, 0, 3, 4, 5]),
  (1246, [2, 1, 0, 3, 4, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (1182, [1, 2, 0, 3, 6, 5]),
  (94, [1, 2, 0, 3, 5, 7]),
  (94, [2, 1, 0, 3, 6, 7]),
  (1182, [1, 2, 0, 4, 6, 5]),
  (94, [1, 2, 0, 4, 5, 7]),
  (94, [2, 1, 0, 4, 6, 7]),
  (86, [1, 2, 0, 6, 5, 7]),
  (75, [1, 0, 3, 4, 5, 6]),
  (75, [1, 0, 3, 4, 5, 7]),
  (11, [1, 0, 3, 4, 6, 7]),
  (11, [1, 0, 3, 5, 6, 7]),
  (11, [1, 0, 4, 5, 6, 7]),
  (75, [2, 0, 3, 4, 6, 5]),
  (11, [2, 0, 3, 4, 5, 7]),
  (75, [2, 0, 3, 4, 6, 7]),
  (11, [2, 0, 3, 6, 5, 7]),
  (11, [2, 0, 4, 6, 5, 7]),
  (0, [0, 3, 4, 5, 6, 7]),
  (1182, [1, 2, 3, 4, 6, 5]),
  (94, [1, 2, 3, 4, 5, 7]),
  (94, [2, 1, 3, 4, 6, 7]),
  (86, [1, 2, 3, 6, 5, 7]),
  (86, [1, 2, 4, 6, 5, 7]),
  (11, [1, 3, 4, 5, 6, 7]),
  (11, [2, 3, 4, 6, 5, 7])
]
theorem tagsOK320_6 : checkFootprintTags host320 6 tags320_6 = true := by decide +kernel
theorem tagLabelsOK320_6 : checkTagLabels models6 tags320_6 = true := by decide +kernel

theorem valueTagged320_0 : bTagged0 host320 tags320_4 tags320_5 tags320_6 = -2420464036608000000000000 := by decide +kernel
theorem valueTagged320_2 : bTagged2 host320 tags320_4 tags320_5 tags320_6 = 141737599008000000000000 := by decide +kernel
theorem valueTagged320_3 : bTagged3 host320 tags320_4 tags320_5 tags320_6 = 1722939820342496660577120 := by decide +kernel
theorem valueTagged320_5 : bTagged5 host320 tags320_4 tags320_5 tags320_6 = -14721508818698254716038400 := by decide +kernel
theorem valueTagged320_6 : bTagged6 host320 tags320_4 tags320_5 tags320_6 = 0 := by decide +kernel
theorem valueTagged320_7 : bTagged7 host320 tags320_4 tags320_5 tags320_6 = 13171276155330410743353600 := by decide +kernel
theorem valueTagged320_8 : bTagged8 host320 tags320_4 tags320_5 tags320_6 = 0 := by decide +kernel
theorem valueTagged320_9 : bTagged9 host320 tags320_4 tags320_5 tags320_6 = 294083053056000000000000 := by decide +kernel
theorem valueTagged320_10 : bTagged10 host320 tags320_4 tags320_5 tags320_6 = 1477884172607048914387200 := by decide +kernel
theorem valueTagged320_11 : bTagged11 host320 tags320_4 tags320_5 tags320_6 = 0 := by decide +kernel
theorem valueTagged320_12 : bTagged12 host320 tags320_4 tags320_5 tags320_6 = 0 := by decide +kernel
theorem valueTagged320_13 : bTagged13 host320 tags320_4 tags320_5 tags320_6 = 0 := by decide +kernel
theorem valueTagged320_14 : bTagged14 host320 tags320_4 tags320_5 tags320_6 = 0 := by decide +kernel
theorem valueTagged320_15 : bTagged15 host320 tags320_4 tags320_5 tags320_6 = 0 := by decide +kernel
theorem valueTagged320_16 : bTagged16 host320 tags320_4 tags320_5 tags320_6 = 0 := by decide +kernel
theorem valueTagged320_17 : bTagged17 host320 tags320_4 tags320_5 tags320_6 = 0 := by decide +kernel
theorem valueTagged320_18 : bTagged18 host320 tags320_4 tags320_5 tags320_6 = 2540017240934035961001600 := by decide +kernel
theorem valueTagged320_19 : bTagged19 host320 tags320_4 tags320_5 tags320_6 = 185313389942630733406080 := by decide +kernel
end Erdos23Certificate103R1H8Core
