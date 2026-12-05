import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags267_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (11, [0, 1, 2, 6]),
  (13, [0, 1, 7, 2]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (11, [1, 0, 3, 7]),
  (30, [0, 5, 1, 4]),
  (11, [0, 1, 4, 6]),
  (13, [0, 1, 7, 4]),
  (13, [0, 1, 5, 6]),
  (11, [1, 0, 5, 7]),
  (30, [0, 7, 1, 6]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (13, [0, 2, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (11, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (3, [0, 2, 6, 5]),
  (1, [0, 2, 5, 7]),
  (13, [0, 6, 7, 2]),
  (3, [4, 0, 5, 3]),
  (3, [0, 4, 6, 3]),
  (1, [0, 4, 3, 7]),
  (1, [0, 6, 3, 5]),
  (0, [0, 3, 5, 7]),
  (3, [6, 0, 7, 3]),
  (13, [0, 4, 5, 6]),
  (3, [4, 0, 5, 7]),
  (13, [0, 6, 7, 4]),
  (3, [6, 0, 7, 5]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (3, [3, 1, 2, 6]),
  (13, [1, 3, 2, 7]),
  (3, [5, 1, 4, 2]),
  (0, [1, 2, 4, 6]),
  (1, [1, 7, 2, 4]),
  (1, [1, 5, 2, 6]),
  (3, [1, 5, 7, 2]),
  (3, [7, 1, 6, 2]),
  (13, [1, 5, 4, 3]),
  (1, [1, 3, 4, 6]),
  (3, [1, 3, 7, 4]),
  (3, [1, 3, 5, 6]),
  (11, [1, 3, 5, 7]),
  (13, [1, 7, 6, 3]),
  (3, [5, 1, 4, 6]),
  (13, [1, 5, 4, 7]),
  (3, [7, 1, 6, 4]),
  (13, [1, 7, 6, 5]),
  (12, [2, 4, 5, 3]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (12, [2, 6, 7, 3]),
  (1, [4, 5, 2, 6]),
  (1, [4, 5, 2, 7]),
  (1, [6, 7, 2, 4]),
  (1, [6, 7, 2, 5]),
  (1, [4, 5, 3, 6]),
  (1, [4, 5, 3, 7]),
  (1, [6, 7, 3, 4]),
  (1, [6, 7, 3, 5]),
  (12, [4, 6, 7, 5])
]
theorem tagsOK267_4 : checkFootprintTags host267 4 tags267_4 = true := by decide +kernel
theorem tagLabelsOK267_4 : checkTagLabels models4 tags267_4 = true := by decide +kernel

def tags267_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [0, 3, 1, 2, 6]),
  (94, [1, 2, 0, 3, 7]),
  (94, [0, 5, 1, 4, 2]),
  (75, [0, 1, 2, 4, 6]),
  (77, [0, 1, 7, 2, 4]),
  (77, [0, 1, 5, 2, 6]),
  (77, [1, 0, 2, 5, 7]),
  (94, [0, 7, 1, 6, 2]),
  (94, [1, 4, 0, 5, 3]),
  (77, [0, 1, 3, 4, 6]),
  (77, [1, 0, 4, 3, 7]),
  (77, [1, 0, 6, 3, 5]),
  (75, [1, 0, 3, 5, 7]),
  (94, [1, 6, 0, 7, 3]),
  (94, [0, 5, 1, 4, 6]),
  (94, [1, 4, 0, 5, 7]),
  (94, [0, 7, 1, 6, 4]),
  (94, [1, 6, 0, 7, 5]),
  (86, [2, 4, 0, 5, 3]),
  (77, [0, 2, 3, 4, 6]),
  (13, [0, 2, 3, 4, 7]),
  (13, [0, 2, 3, 6, 5]),
  (3, [2, 0, 3, 5, 7]),
  (86, [2, 6, 0, 7, 3]),
  (77, [0, 4, 5, 2, 6]),
  (13, [0, 4, 5, 2, 7]),
  (77, [0, 6, 7, 2, 4]),
  (13, [0, 6, 7, 2, 5]),
  (13, [0, 4, 5, 6, 3]),
  (3, [4, 0, 5, 3, 7]),
  (13, [0, 6, 7, 4, 3]),
  (3, [6, 0, 7, 3, 5]),
  (86, [4, 6, 0, 7, 5]),
  (86, [3, 5, 1, 4, 2]),
  (3, [3, 1, 2, 4, 6]),
  (13, [1, 3, 2, 7, 4]),
  (13, [1, 3, 2, 5, 6]),
  (77, [1, 3, 2, 5, 7]),
  (86, [3, 7, 1, 6, 2]),
  (3, [5, 1, 4, 2, 6]),
  (13, [1, 5, 4, 7, 2]),
  (3, [7, 1, 6, 2, 4]),
  (13, [1, 7, 6, 5, 2]),
  (13, [1, 5, 4, 3, 6]),
  (77, [1, 5, 4, 3, 7]),
  (13, [1, 7, 6, 3, 4]),
  (77, [1, 7, 6, 3, 5]),
  (86, [5, 7, 1, 6, 4]),
  (12, [2, 4, 5, 3, 6]),
  (12, [2, 4, 5, 3, 7]),
  (12, [2, 6, 7, 3, 4]),
  (12, [2, 6, 7, 3, 5]),
  (12, [4, 6, 7, 5, 2]),
  (12, [4, 6, 7, 5, 3])
]
theorem tagsOK267_5 : checkFootprintTags host267 5 tags267_5 = true := by decide +kernel
theorem tagLabelsOK267_5 : checkTagLabels models5 tags267_5 = true := by decide +kernel

def tags267_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (1118, [0, 3, 1, 2, 4, 6]),
  (1197, [0, 1, 3, 2, 7, 4]),
  (1197, [0, 1, 3, 2, 5, 6]),
  (1118, [1, 2, 0, 3, 5, 7]),
  (3448, [0, 3, 7, 1, 6, 2]),
  (1118, [0, 5, 1, 4, 2, 6]),
  (1197, [0, 1, 5, 4, 7, 2]),
  (1118, [0, 7, 1, 6, 2, 4]),
  (1197, [0, 1, 7, 6, 5, 2]),
  (1197, [0, 1, 5, 4, 3, 6]),
  (1118, [1, 4, 0, 5, 3, 7]),
  (1197, [0, 1, 7, 6, 3, 4]),
  (1118, [1, 6, 0, 7, 3, 5]),
  (3448, [0, 5, 7, 1, 6, 4]),
  (1187, [0, 2, 4, 5, 3, 6]),
  (86, [2, 4, 0, 5, 3, 7]),
  (1187, [0, 2, 6, 7, 3, 4]),
  (86, [2, 6, 0, 7, 3, 5]),
  (1187, [0, 4, 6, 7, 5, 2]),
  (86, [4, 6, 0, 7, 5, 3]),
  (86, [3, 5, 1, 4, 2, 6]),
  (1187, [1, 3, 5, 4, 2, 7]),
  (86, [3, 7, 1, 6, 2, 4]),
  (1187, [1, 3, 7, 6, 2, 5]),
  (86, [5, 7, 1, 6, 4, 2]),
  (1187, [1, 5, 7, 6, 4, 3]),
  (1184, [2, 4, 6, 7, 5, 3])
]
theorem tagsOK267_6 : checkFootprintTags host267 6 tags267_6 = true := by decide +kernel
theorem tagLabelsOK267_6 : checkTagLabels models6 tags267_6 = true := by decide +kernel

theorem valueTagged267_0 : bTagged0 host267 tags267_4 tags267_5 tags267_6 = 5386809312460800000000000 := by decide +kernel
theorem valueTagged267_1 : bTagged1 host267 tags267_4 tags267_5 tags267_6 = 0 := by decide +kernel
theorem valueTagged267_2 : bTagged2 host267 tags267_4 tags267_5 tags267_6 = 1938175198848000000000000 := by decide +kernel
theorem valueTagged267_3 : bTagged3 host267 tags267_4 tags267_5 tags267_6 = 0 := by decide +kernel
theorem valueTagged267_4 : bTagged4 host267 tags267_4 tags267_5 tags267_6 = 0 := by decide +kernel
theorem valueTagged267_5 : bTagged5 host267 tags267_4 tags267_5 tags267_6 = 0 := by decide +kernel
theorem valueTagged267_6 : bTagged6 host267 tags267_4 tags267_5 tags267_6 = 0 := by decide +kernel
theorem valueTagged267_7 : bTagged7 host267 tags267_4 tags267_5 tags267_6 = -5891880471692991622675200 := by decide +kernel
theorem valueTagged267_8 : bTagged8 host267 tags267_4 tags267_5 tags267_6 = 10705814859118043581401600 := by decide +kernel
theorem valueTagged267_9 : bTagged9 host267 tags267_4 tags267_5 tags267_6 = -24594190555251878778240000 := by decide +kernel
theorem valueTagged267_10 : bTagged10 host267 tags267_4 tags267_5 tags267_6 = 0 := by decide +kernel
theorem valueTagged267_11 : bTagged11 host267 tags267_4 tags267_5 tags267_6 = -12662993260495807002662400 := by decide +kernel
theorem valueTagged267_12 : bTagged12 host267 tags267_4 tags267_5 tags267_6 = 0 := by decide +kernel
theorem valueTagged267_13 : bTagged13 host267 tags267_4 tags267_5 tags267_6 = 0 := by decide +kernel
theorem valueTagged267_14 : bTagged14 host267 tags267_4 tags267_5 tags267_6 = 14125815522526524834700800 := by decide +kernel
theorem valueTagged267_15 : bTagged15 host267 tags267_4 tags267_5 tags267_6 = 0 := by decide +kernel
theorem valueTagged267_16 : bTagged16 host267 tags267_4 tags267_5 tags267_6 = 9920074349991451137062400 := by decide +kernel
theorem valueTagged267_17 : bTagged17 host267 tags267_4 tags267_5 tags267_6 = 1639491930971842238092800 := by decide +kernel
theorem valueTagged267_18 : bTagged18 host267 tags267_4 tags267_5 tags267_6 = -733305768411135062629440 := by decide +kernel
theorem valueTagged267_19 : bTagged19 host267 tags267_4 tags267_5 tags267_6 = 107996114850702186113280 := by decide +kernel
end Erdos23Certificate103R1H8Core
