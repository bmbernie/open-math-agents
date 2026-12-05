import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags331_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (13, [0, 1, 4, 6]),
  (3, [1, 0, 4, 7]),
  (13, [0, 1, 5, 6]),
  (3, [1, 0, 5, 7]),
  (13, [0, 6, 7, 1]),
  (11, [2, 0, 3, 4]),
  (11, [2, 0, 3, 5]),
  (13, [0, 2, 3, 6]),
  (3, [2, 0, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 2, 5, 6]),
  (3, [2, 0, 5, 7]),
  (13, [0, 6, 7, 2]),
  (0, [0, 3, 4, 5]),
  (1, [0, 6, 3, 4]),
  (0, [0, 3, 4, 7]),
  (1, [0, 6, 3, 5]),
  (0, [0, 3, 5, 7]),
  (3, [6, 0, 7, 3]),
  (1, [0, 6, 4, 5]),
  (0, [0, 4, 5, 7]),
  (3, [6, 0, 7, 4]),
  (3, [6, 0, 7, 5]),
  (30, [1, 2, 3, 4]),
  (30, [1, 2, 3, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (30, [1, 2, 4, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (1, [6, 7, 1, 2]),
  (11, [1, 3, 4, 5]),
  (3, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (12, [1, 6, 7, 3]),
  (3, [1, 4, 5, 6]),
  (3, [1, 4, 5, 7]),
  (12, [1, 6, 7, 4]),
  (12, [1, 6, 7, 5]),
  (11, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (3, [2, 3, 5, 6]),
  (3, [2, 3, 5, 7]),
  (12, [2, 6, 7, 3]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (12, [2, 6, 7, 4]),
  (12, [2, 6, 7, 5]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (1, [6, 7, 3, 4]),
  (1, [6, 7, 3, 5]),
  (1, [6, 7, 4, 5])
]
theorem tagsOK331_4 : checkFootprintTags host331 4 tags331_4 = true := by decide +kernel
theorem tagLabelsOK331_4 : checkTagLabels models4 tags331_4 = true := by decide +kernel

def tags331_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (94, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (222, [1, 2, 0, 4, 5]),
  (94, [0, 4, 1, 2, 6]),
  (30, [0, 4, 1, 2, 7]),
  (94, [0, 5, 1, 2, 6]),
  (30, [0, 5, 1, 2, 7]),
  (77, [0, 6, 7, 1, 2]),
  (75, [1, 0, 3, 4, 5]),
  (77, [1, 0, 6, 3, 4]),
  (11, [1, 0, 3, 4, 7]),
  (77, [1, 0, 6, 3, 5]),
  (11, [1, 0, 3, 5, 7]),
  (86, [1, 6, 0, 7, 3]),
  (77, [1, 0, 6, 4, 5]),
  (11, [1, 0, 4, 5, 7]),
  (86, [1, 6, 0, 7, 4]),
  (86, [1, 6, 0, 7, 5]),
  (75, [2, 0, 3, 4, 5]),
  (77, [2, 0, 6, 3, 4]),
  (11, [2, 0, 3, 4, 7]),
  (77, [2, 0, 6, 3, 5]),
  (11, [2, 0, 3, 5, 7]),
  (86, [2, 6, 0, 7, 3]),
  (77, [2, 0, 6, 4, 5]),
  (11, [2, 0, 4, 5, 7]),
  (86, [2, 6, 0, 7, 4]),
  (86, [2, 6, 0, 7, 5]),
  (1, [0, 6, 3, 4, 5]),
  (0, [0, 3, 4, 5, 7]),
  (3, [6, 0, 7, 3, 4]),
  (3, [6, 0, 7, 3, 5]),
  (3, [6, 0, 7, 4, 5]),
  (222, [1, 2, 3, 4, 5]),
  (30, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (30, [1, 2, 3, 5, 6]),
  (30, [1, 2, 3, 5, 7]),
  (76, [3, 6, 7, 1, 2]),
  (30, [1, 2, 4, 5, 6]),
  (30, [1, 2, 4, 5, 7]),
  (76, [4, 6, 7, 1, 2]),
  (76, [5, 6, 7, 1, 2]),
  (11, [1, 3, 4, 5, 6]),
  (11, [1, 3, 4, 5, 7]),
  (76, [1, 6, 7, 3, 4]),
  (76, [1, 6, 7, 3, 5]),
  (76, [1, 6, 7, 4, 5]),
  (11, [2, 3, 4, 5, 6]),
  (11, [2, 3, 4, 5, 7]),
  (76, [2, 6, 7, 3, 4]),
  (76, [2, 6, 7, 3, 5]),
  (76, [2, 6, 7, 4, 5]),
  (1, [6, 7, 3, 4, 5])
]
theorem tagsOK331_5 : checkFootprintTags host331 5 tags331_5 = true := by decide +kernel
theorem tagLabelsOK331_5 : checkTagLabels models5 tags331_5 = true := by decide +kernel

def tags331_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (3302, [1, 2, 0, 6, 3, 4]),
  (222, [1, 2, 0, 3, 4, 7]),
  (3302, [1, 2, 0, 6, 3, 5]),
  (222, [1, 2, 0, 3, 5, 7]),
  (3298, [0, 3, 6, 7, 1, 2]),
  (3302, [1, 2, 0, 6, 4, 5]),
  (222, [1, 2, 0, 4, 5, 7]),
  (3298, [0, 4, 6, 7, 1, 2]),
  (3298, [0, 5, 6, 7, 1, 2]),
  (1101, [1, 0, 6, 3, 4, 5]),
  (75, [1, 0, 3, 4, 5, 7]),
  (1110, [1, 6, 0, 7, 3, 4]),
  (1110, [1, 6, 0, 7, 3, 5]),
  (1110, [1, 6, 0, 7, 4, 5]),
  (1101, [2, 0, 6, 3, 4, 5]),
  (75, [2, 0, 3, 4, 5, 7]),
  (1110, [2, 6, 0, 7, 3, 4]),
  (1110, [2, 6, 0, 7, 3, 5]),
  (1110, [2, 6, 0, 7, 4, 5]),
  (3, [6, 0, 7, 3, 4, 5]),
  (222, [1, 2, 3, 4, 5, 6]),
  (222, [1, 2, 3, 4, 5, 7]),
  (3296, [1, 2, 6, 7, 3, 4]),
  (3296, [1, 2, 6, 7, 3, 5]),
  (3296, [1, 2, 6, 7, 4, 5]),
  (1100, [1, 6, 7, 3, 4, 5]),
  (1100, [2, 6, 7, 3, 4, 5])
]
theorem tagsOK331_6 : checkFootprintTags host331 6 tags331_6 = true := by decide +kernel
theorem tagLabelsOK331_6 : checkTagLabels models6 tags331_6 = true := by decide +kernel

theorem valueTagged331_0 : bTagged0 host331 tags331_4 tags331_5 tags331_6 = 2921073408345600000000000 := by decide +kernel
theorem valueTagged331_1 : bTagged1 host331 tags331_4 tags331_5 tags331_6 = 239826173952000000000000 := by decide +kernel
theorem valueTagged331_2 : bTagged2 host331 tags331_4 tags331_5 tags331_6 = -932925865536000000000000 := by decide +kernel
theorem valueTagged331_3 : bTagged3 host331 tags331_4 tags331_5 tags331_6 = -76203792106316283185280 := by decide +kernel
theorem valueTagged331_4 : bTagged4 host331 tags331_4 tags331_5 tags331_6 = 0 := by decide +kernel
theorem valueTagged331_5 : bTagged5 host331 tags331_4 tags331_5 tags331_6 = 3009533102725024873382400 := by decide +kernel
theorem valueTagged331_6 : bTagged6 host331 tags331_4 tags331_5 tags331_6 = 0 := by decide +kernel
theorem valueTagged331_7 : bTagged7 host331 tags331_4 tags331_5 tags331_6 = -4610569354807164061824000 := by decide +kernel
theorem valueTagged331_8 : bTagged8 host331 tags331_4 tags331_5 tags331_6 = 0 := by decide +kernel
theorem valueTagged331_9 : bTagged9 host331 tags331_4 tags331_5 tags331_6 = 0 := by decide +kernel
theorem valueTagged331_10 : bTagged10 host331 tags331_4 tags331_5 tags331_6 = -1004868534815650668787200 := by decide +kernel
theorem valueTagged331_11 : bTagged11 host331 tags331_4 tags331_5 tags331_6 = 0 := by decide +kernel
theorem valueTagged331_12 : bTagged12 host331 tags331_4 tags331_5 tags331_6 = 2039446786366288352534400 := by decide +kernel
theorem valueTagged331_13 : bTagged13 host331 tags331_4 tags331_5 tags331_6 = 559830043584000000000000 := by decide +kernel
theorem valueTagged331_14 : bTagged14 host331 tags331_4 tags331_5 tags331_6 = 0 := by decide +kernel
theorem valueTagged331_15 : bTagged15 host331 tags331_4 tags331_5 tags331_6 = -3581344278402466511750400 := by decide +kernel
theorem valueTagged331_16 : bTagged16 host331 tags331_4 tags331_5 tags331_6 = -654874475941348060492800 := by decide +kernel
theorem valueTagged331_17 : bTagged17 host331 tags331_4 tags331_5 tags331_6 = -1132833752172414618007680 := by decide +kernel
theorem valueTagged331_18 : bTagged18 host331 tags331_4 tags331_5 tags331_6 = 1991502500552169225906240 := by decide +kernel
theorem valueTagged331_19 : bTagged19 host331 tags331_4 tags331_5 tags331_6 = 1174233612123754613761920 := by decide +kernel
end Erdos23Certificate103R1H8Core
