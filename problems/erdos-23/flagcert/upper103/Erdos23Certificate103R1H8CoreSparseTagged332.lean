import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags332_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (30, [0, 5, 1, 2]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (11, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (11, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [1, 0, 6, 7]),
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
  (3, [3, 1, 2, 7]),
  (30, [1, 2, 4, 5]),
  (13, [1, 4, 2, 6]),
  (3, [4, 1, 2, 7]),
  (13, [1, 5, 2, 6]),
  (3, [5, 1, 2, 7]),
  (1, [1, 6, 2, 7]),
  (11, [1, 3, 4, 5]),
  (11, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (11, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (11, [1, 4, 5, 6]),
  (3, [1, 4, 5, 7]),
  (3, [1, 4, 6, 7]),
  (3, [1, 5, 6, 7]),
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
theorem tagsOK332_4 : checkFootprintTags host332 4 tags332_4 = true := by decide +kernel
theorem tagLabelsOK332_4 : checkTagLabels models4 tags332_4 = true := by decide +kernel

def tags332_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (94, [1, 2, 0, 3, 6]),
  (30, [0, 3, 1, 2, 7]),
  (222, [1, 2, 0, 4, 5]),
  (94, [1, 2, 0, 4, 6]),
  (30, [0, 4, 1, 2, 7]),
  (94, [1, 2, 0, 5, 6]),
  (30, [0, 5, 1, 2, 7]),
  (13, [0, 1, 6, 2, 7]),
  (75, [1, 0, 3, 4, 5]),
  (75, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (75, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (11, [1, 0, 3, 6, 7]),
  (75, [1, 0, 4, 5, 6]),
  (11, [1, 0, 4, 5, 7]),
  (11, [1, 0, 4, 6, 7]),
  (11, [1, 0, 5, 6, 7]),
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
  (30, [1, 2, 3, 4, 7]),
  (94, [1, 2, 3, 5, 6]),
  (30, [1, 2, 3, 5, 7]),
  (13, [1, 3, 2, 6, 7]),
  (94, [1, 2, 4, 5, 6]),
  (30, [1, 2, 4, 5, 7]),
  (13, [1, 4, 2, 6, 7]),
  (13, [1, 5, 2, 6, 7]),
  (75, [1, 3, 4, 5, 6]),
  (11, [1, 3, 4, 5, 7]),
  (11, [1, 3, 4, 6, 7]),
  (11, [1, 3, 5, 6, 7]),
  (11, [1, 4, 5, 6, 7]),
  (11, [2, 3, 4, 5, 6]),
  (11, [2, 3, 4, 5, 7]),
  (3, [2, 3, 4, 6, 7]),
  (3, [2, 3, 5, 6, 7]),
  (3, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK332_5 : checkFootprintTags host332 5 tags332_5 = true := by decide +kernel
theorem tagLabelsOK332_5 : checkTagLabels models5 tags332_5 = true := by decide +kernel

def tags332_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (1246, [1, 2, 0, 3, 4, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (1246, [1, 2, 0, 3, 5, 6]),
  (222, [1, 2, 0, 3, 5, 7]),
  (94, [1, 2, 0, 3, 6, 7]),
  (1246, [1, 2, 0, 4, 5, 6]),
  (222, [1, 2, 0, 4, 5, 7]),
  (94, [1, 2, 0, 4, 6, 7]),
  (94, [1, 2, 0, 5, 6, 7]),
  (1099, [1, 0, 3, 4, 5, 6]),
  (75, [1, 0, 3, 4, 5, 7]),
  (75, [1, 0, 3, 4, 6, 7]),
  (75, [1, 0, 3, 5, 6, 7]),
  (75, [1, 0, 4, 5, 6, 7]),
  (75, [2, 0, 3, 4, 5, 6]),
  (75, [2, 0, 3, 4, 5, 7]),
  (11, [2, 0, 3, 4, 6, 7]),
  (11, [2, 0, 3, 5, 6, 7]),
  (11, [2, 0, 4, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6, 7]),
  (1246, [1, 2, 3, 4, 5, 6]),
  (222, [1, 2, 3, 4, 5, 7]),
  (94, [1, 2, 3, 4, 6, 7]),
  (94, [1, 2, 3, 5, 6, 7]),
  (94, [1, 2, 4, 5, 6, 7]),
  (75, [1, 3, 4, 5, 6, 7]),
  (11, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK332_6 : checkFootprintTags host332 6 tags332_6 = true := by decide +kernel
theorem tagLabelsOK332_6 : checkTagLabels models6 tags332_6 = true := by decide +kernel

theorem valueTagged332_0 : bTagged0 host332 tags332_4 tags332_5 tags332_6 = 2221891477862400000000000 := by decide +kernel
theorem valueTagged332_2 : bTagged2 host332 tags332_4 tags332_5 tags332_6 = 985712706432000000000000 := by decide +kernel
theorem valueTagged332_3 : bTagged3 host332 tags332_4 tags332_5 tags332_6 = 6214567400123869813656960 := by decide +kernel
theorem valueTagged332_5 : bTagged5 host332 tags332_4 tags332_5 tags332_6 = -15607796638101168754627200 := by decide +kernel
theorem valueTagged332_6 : bTagged6 host332 tags332_4 tags332_5 tags332_6 = 0 := by decide +kernel
theorem valueTagged332_7 : bTagged7 host332 tags332_4 tags332_5 tags332_6 = 11259387106572739193740800 := by decide +kernel
theorem valueTagged332_8 : bTagged8 host332 tags332_4 tags332_5 tags332_6 = 0 := by decide +kernel
theorem valueTagged332_9 : bTagged9 host332 tags332_4 tags332_5 tags332_6 = 0 := by decide +kernel
theorem valueTagged332_10 : bTagged10 host332 tags332_4 tags332_5 tags332_6 = -3449487960406149179558400 := by decide +kernel
theorem valueTagged332_11 : bTagged11 host332 tags332_4 tags332_5 tags332_6 = 0 := by decide +kernel
theorem valueTagged332_12 : bTagged12 host332 tags332_4 tags332_5 tags332_6 = 0 := by decide +kernel
theorem valueTagged332_13 : bTagged13 host332 tags332_4 tags332_5 tags332_6 = 621993488727325239417600 := by decide +kernel
theorem valueTagged332_14 : bTagged14 host332 tags332_4 tags332_5 tags332_6 = 0 := by decide +kernel
theorem valueTagged332_15 : bTagged15 host332 tags332_4 tags332_5 tags332_6 = 0 := by decide +kernel
theorem valueTagged332_16 : bTagged16 host332 tags332_4 tags332_5 tags332_6 = -939987538444800000000000 := by decide +kernel
theorem valueTagged332_17 : bTagged17 host332 tags332_4 tags332_5 tags332_6 = 0 := by decide +kernel
theorem valueTagged332_18 : bTagged18 host332 tags332_4 tags332_5 tags332_6 = 1599916057398189154828800 := by decide +kernel
theorem valueTagged332_19 : bTagged19 host332 tags332_4 tags332_5 tags332_6 = 130902980288174839958400 := by decide +kernel
end Erdos23Certificate103R1H8Core
