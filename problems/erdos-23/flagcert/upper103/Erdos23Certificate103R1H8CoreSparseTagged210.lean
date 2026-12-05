import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags210_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (3, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [0, 1, 4, 5]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (1, [0, 1, 5, 6]),
  (1, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [0, 2, 4, 5]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [0, 4, 3, 5]),
  (1, [0, 4, 3, 6]),
  (1, [0, 4, 3, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (1, [0, 4, 5, 6]),
  (1, [0, 4, 5, 7]),
  (1, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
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
theorem tagsOK210_4 : checkFootprintTags host210 4 tags210_4 = true := by decide +kernel
theorem tagLabelsOK210_4 : checkTagLabels models4 tags210_4 = true := by decide +kernel

def tags210_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (30, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (11, [0, 1, 2, 4, 5]),
  (11, [0, 1, 2, 4, 6]),
  (11, [0, 1, 2, 4, 7]),
  (3, [0, 1, 2, 5, 6]),
  (3, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (13, [0, 1, 3, 4, 5]),
  (13, [0, 1, 3, 4, 6]),
  (13, [0, 1, 3, 4, 7]),
  (3, [1, 0, 3, 5, 6]),
  (3, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (3, [0, 1, 4, 5, 6]),
  (3, [0, 1, 4, 5, 7]),
  (3, [0, 1, 4, 6, 7]),
  (1, [0, 1, 5, 6, 7]),
  (13, [0, 2, 3, 4, 5]),
  (13, [0, 2, 3, 4, 6]),
  (13, [0, 2, 3, 4, 7]),
  (3, [2, 0, 3, 5, 6]),
  (3, [2, 0, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (3, [0, 2, 4, 5, 6]),
  (3, [0, 2, 4, 5, 7]),
  (3, [0, 2, 4, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (1, [0, 4, 3, 5, 6]),
  (1, [0, 4, 3, 5, 7]),
  (1, [0, 4, 3, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (1, [0, 4, 5, 6, 7]),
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
theorem tagsOK210_5 : checkFootprintTags host210 5 tags210_5 = true := by decide +kernel
theorem tagLabelsOK210_5 : checkTagLabels models5 tags210_5 = true := by decide +kernel

def tags210_6 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4, 5]),
  (94, [0, 3, 1, 2, 4, 6]),
  (94, [0, 3, 1, 2, 4, 7]),
  (30, [0, 3, 1, 2, 5, 6]),
  (30, [0, 3, 1, 2, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (11, [0, 1, 2, 4, 5, 6]),
  (11, [0, 1, 2, 4, 5, 7]),
  (11, [0, 1, 2, 4, 6, 7]),
  (3, [0, 1, 2, 5, 6, 7]),
  (13, [0, 1, 3, 4, 5, 6]),
  (13, [0, 1, 3, 4, 5, 7]),
  (13, [0, 1, 3, 4, 6, 7]),
  (3, [1, 0, 3, 5, 6, 7]),
  (3, [0, 1, 4, 5, 6, 7]),
  (13, [0, 2, 3, 4, 5, 6]),
  (13, [0, 2, 3, 4, 5, 7]),
  (13, [0, 2, 3, 4, 6, 7]),
  (3, [2, 0, 3, 5, 6, 7]),
  (3, [0, 2, 4, 5, 6, 7]),
  (1, [0, 4, 3, 5, 6, 7]),
  (3, [3, 1, 2, 4, 5, 6]),
  (3, [3, 1, 2, 4, 5, 7]),
  (3, [3, 1, 2, 4, 6, 7]),
  (3, [3, 1, 2, 5, 6, 7]),
  (0, [1, 2, 4, 5, 6, 7]),
  (1, [1, 3, 4, 5, 6, 7]),
  (1, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK210_6 : checkFootprintTags host210 6 tags210_6 = true := by decide +kernel
theorem tagLabelsOK210_6 : checkTagLabels models6 tags210_6 = true := by decide +kernel

theorem valueTagged210_0 : bTagged0 host210 tags210_4 tags210_5 tags210_6 = -21711158771328000000000000 := by decide +kernel
theorem valueTagged210_2 : bTagged2 host210 tags210_4 tags210_5 tags210_6 = 0 := by decide +kernel
theorem valueTagged210_3 : bTagged3 host210 tags210_4 tags210_5 tags210_6 = 0 := by decide +kernel
theorem valueTagged210_5 : bTagged5 host210 tags210_4 tags210_5 tags210_6 = -1394373497182968940329600 := by decide +kernel
theorem valueTagged210_6 : bTagged6 host210 tags210_4 tags210_5 tags210_6 = 2706749345420635358073600 := by decide +kernel
theorem valueTagged210_7 : bTagged7 host210 tags210_4 tags210_5 tags210_6 = 8245552533686886430137600 := by decide +kernel
theorem valueTagged210_8 : bTagged8 host210 tags210_4 tags210_5 tags210_6 = 0 := by decide +kernel
theorem valueTagged210_9 : bTagged9 host210 tags210_4 tags210_5 tags210_6 = 0 := by decide +kernel
theorem valueTagged210_10 : bTagged10 host210 tags210_4 tags210_5 tags210_6 = 0 := by decide +kernel
theorem valueTagged210_11 : bTagged11 host210 tags210_4 tags210_5 tags210_6 = 0 := by decide +kernel
theorem valueTagged210_12 : bTagged12 host210 tags210_4 tags210_5 tags210_6 = 0 := by decide +kernel
theorem valueTagged210_13 : bTagged13 host210 tags210_4 tags210_5 tags210_6 = 0 := by decide +kernel
theorem valueTagged210_14 : bTagged14 host210 tags210_4 tags210_5 tags210_6 = 3505542034412685043584000 := by decide +kernel
theorem valueTagged210_15 : bTagged15 host210 tags210_4 tags210_5 tags210_6 = -1769081049152029545523200 := by decide +kernel
theorem valueTagged210_16 : bTagged16 host210 tags210_4 tags210_5 tags210_6 = 0 := by decide +kernel
theorem valueTagged210_17 : bTagged17 host210 tags210_4 tags210_5 tags210_6 = 28598141617346760560640 := by decide +kernel
theorem valueTagged210_18 : bTagged18 host210 tags210_4 tags210_5 tags210_6 = 6289323469245998095636800 := by decide +kernel
theorem valueTagged210_19 : bTagged19 host210 tags210_4 tags210_5 tags210_6 = 4028606253496529983209600 := by decide +kernel
end Erdos23Certificate103R1H8Core
