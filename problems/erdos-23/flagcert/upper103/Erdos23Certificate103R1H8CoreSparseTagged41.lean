import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags41_4 : List (RootTag 8) := [
  (11, [0, 1, 2, 3]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [0, 1, 3, 4]),
  (13, [0, 1, 5, 3]),
  (3, [0, 1, 3, 6]),
  (3, [0, 1, 3, 7]),
  (13, [0, 1, 5, 4]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
  (11, [0, 2, 3, 4]),
  (3, [0, 2, 3, 5]),
  (3, [0, 2, 3, 6]),
  (3, [0, 2, 3, 7]),
  (3, [0, 2, 4, 5]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (3, [0, 3, 4, 5]),
  (3, [0, 3, 4, 6]),
  (3, [0, 3, 4, 7]),
  (1, [0, 3, 5, 6]),
  (1, [0, 3, 5, 7]),
  (1, [0, 3, 6, 7]),
  (1, [0, 4, 5, 6]),
  (1, [0, 4, 5, 7]),
  (1, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (0, [1, 2, 3, 4]),
  (1, [1, 5, 2, 3]),
  (0, [1, 2, 3, 6]),
  (0, [1, 2, 3, 7]),
  (1, [1, 5, 2, 4]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (1, [1, 5, 2, 6]),
  (1, [1, 5, 2, 7]),
  (0, [1, 2, 6, 7]),
  (1, [1, 5, 3, 4]),
  (0, [1, 3, 4, 6]),
  (0, [1, 3, 4, 7]),
  (1, [1, 5, 3, 6]),
  (1, [1, 5, 3, 7]),
  (0, [1, 3, 6, 7]),
  (1, [1, 5, 4, 6]),
  (1, [1, 5, 4, 7]),
  (0, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (0, [2, 3, 4, 5]),
  (0, [2, 3, 4, 6]),
  (0, [2, 3, 4, 7]),
  (0, [2, 3, 5, 6]),
  (0, [2, 3, 5, 7]),
  (0, [2, 3, 6, 7]),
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
theorem tagsOK41_4 : checkFootprintTags host41 4 tags41_4 = true := by decide +kernel
theorem tagLabelsOK41_4 : checkTagLabels models4 tags41_4 = true := by decide +kernel

def tags41_5 : List (RootTag 8) := [
  (75, [0, 1, 2, 3, 4]),
  (77, [0, 1, 5, 2, 3]),
  (11, [0, 1, 2, 3, 6]),
  (11, [0, 1, 2, 3, 7]),
  (77, [0, 1, 5, 2, 4]),
  (11, [0, 1, 2, 4, 6]),
  (11, [0, 1, 2, 4, 7]),
  (13, [0, 1, 5, 2, 6]),
  (13, [0, 1, 5, 2, 7]),
  (3, [0, 1, 2, 6, 7]),
  (77, [0, 1, 5, 3, 4]),
  (11, [0, 1, 3, 4, 6]),
  (11, [0, 1, 3, 4, 7]),
  (13, [0, 1, 5, 3, 6]),
  (13, [0, 1, 5, 3, 7]),
  (3, [0, 1, 3, 6, 7]),
  (13, [0, 1, 5, 4, 6]),
  (13, [0, 1, 5, 4, 7]),
  (3, [0, 1, 4, 6, 7]),
  (3, [1, 0, 5, 6, 7]),
  (11, [0, 2, 3, 4, 5]),
  (11, [0, 2, 3, 4, 6]),
  (11, [0, 2, 3, 4, 7]),
  (3, [0, 2, 3, 5, 6]),
  (3, [0, 2, 3, 5, 7]),
  (3, [0, 2, 3, 6, 7]),
  (3, [0, 2, 4, 5, 6]),
  (3, [0, 2, 4, 5, 7]),
  (3, [0, 2, 4, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (3, [0, 3, 4, 5, 6]),
  (3, [0, 3, 4, 5, 7]),
  (3, [0, 3, 4, 6, 7]),
  (1, [0, 3, 5, 6, 7]),
  (1, [0, 4, 5, 6, 7]),
  (1, [1, 5, 2, 3, 4]),
  (0, [1, 2, 3, 4, 6]),
  (0, [1, 2, 3, 4, 7]),
  (1, [1, 5, 2, 3, 6]),
  (1, [1, 5, 2, 3, 7]),
  (0, [1, 2, 3, 6, 7]),
  (1, [1, 5, 2, 4, 6]),
  (1, [1, 5, 2, 4, 7]),
  (0, [1, 2, 4, 6, 7]),
  (1, [1, 5, 2, 6, 7]),
  (1, [1, 5, 3, 4, 6]),
  (1, [1, 5, 3, 4, 7]),
  (0, [1, 3, 4, 6, 7]),
  (1, [1, 5, 3, 6, 7]),
  (1, [1, 5, 4, 6, 7]),
  (0, [2, 3, 4, 5, 6]),
  (0, [2, 3, 4, 5, 7]),
  (0, [2, 3, 4, 6, 7]),
  (0, [2, 3, 5, 6, 7]),
  (0, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK41_5 : checkFootprintTags host41 5 tags41_5 = true := by decide +kernel
theorem tagLabelsOK41_5 : checkTagLabels models5 tags41_5 = true := by decide +kernel

def tags41_6 : List (RootTag 8) := [
  (1101, [0, 1, 5, 2, 3, 4]),
  (75, [0, 1, 2, 3, 4, 6]),
  (75, [0, 1, 2, 3, 4, 7]),
  (77, [0, 1, 5, 2, 3, 6]),
  (77, [0, 1, 5, 2, 3, 7]),
  (11, [0, 1, 2, 3, 6, 7]),
  (77, [0, 1, 5, 2, 4, 6]),
  (77, [0, 1, 5, 2, 4, 7]),
  (11, [0, 1, 2, 4, 6, 7]),
  (13, [0, 1, 5, 2, 6, 7]),
  (77, [0, 1, 5, 3, 4, 6]),
  (77, [0, 1, 5, 3, 4, 7]),
  (11, [0, 1, 3, 4, 6, 7]),
  (13, [0, 1, 5, 3, 6, 7]),
  (13, [0, 1, 5, 4, 6, 7]),
  (11, [0, 2, 3, 4, 5, 6]),
  (11, [0, 2, 3, 4, 5, 7]),
  (11, [0, 2, 3, 4, 6, 7]),
  (3, [0, 2, 3, 5, 6, 7]),
  (3, [0, 2, 4, 5, 6, 7]),
  (3, [0, 3, 4, 5, 6, 7]),
  (1, [1, 5, 2, 3, 4, 6]),
  (1, [1, 5, 2, 3, 4, 7]),
  (0, [1, 2, 3, 4, 6, 7]),
  (1, [1, 5, 2, 3, 6, 7]),
  (1, [1, 5, 2, 4, 6, 7]),
  (1, [1, 5, 3, 4, 6, 7]),
  (0, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK41_6 : checkFootprintTags host41 6 tags41_6 = true := by decide +kernel
theorem tagLabelsOK41_6 : checkTagLabels models6 tags41_6 = true := by decide +kernel

theorem valueTagged41_0 : bTagged0 host41 tags41_4 tags41_5 tags41_6 = -19059005165760000000000000 := by decide +kernel
theorem valueTagged41_2 : bTagged2 host41 tags41_4 tags41_5 tags41_6 = 822416926752000000000000 := by decide +kernel
theorem valueTagged41_3 : bTagged3 host41 tags41_4 tags41_5 tags41_6 = 0 := by decide +kernel
theorem valueTagged41_5 : bTagged5 host41 tags41_4 tags41_5 tags41_6 = -2513218856537204419161600 := by decide +kernel
theorem valueTagged41_6 : bTagged6 host41 tags41_4 tags41_5 tags41_6 = 20276837740766015265369600 := by decide +kernel
theorem valueTagged41_7 : bTagged7 host41 tags41_4 tags41_5 tags41_6 = -1131750779841639432288000 := by decide +kernel
theorem valueTagged41_8 : bTagged8 host41 tags41_4 tags41_5 tags41_6 = 0 := by decide +kernel
theorem valueTagged41_9 : bTagged9 host41 tags41_4 tags41_5 tags41_6 = 0 := by decide +kernel
theorem valueTagged41_10 : bTagged10 host41 tags41_4 tags41_5 tags41_6 = 0 := by decide +kernel
theorem valueTagged41_11 : bTagged11 host41 tags41_4 tags41_5 tags41_6 = 0 := by decide +kernel
theorem valueTagged41_12 : bTagged12 host41 tags41_4 tags41_5 tags41_6 = 0 := by decide +kernel
theorem valueTagged41_13 : bTagged13 host41 tags41_4 tags41_5 tags41_6 = 0 := by decide +kernel
theorem valueTagged41_14 : bTagged14 host41 tags41_4 tags41_5 tags41_6 = -4231679664932899455729600 := by decide +kernel
theorem valueTagged41_15 : bTagged15 host41 tags41_4 tags41_5 tags41_6 = 0 := by decide +kernel
theorem valueTagged41_16 : bTagged16 host41 tags41_4 tags41_5 tags41_6 = 0 := by decide +kernel
theorem valueTagged41_17 : bTagged17 host41 tags41_4 tags41_5 tags41_6 = 58435241905635025572480 := by decide +kernel
theorem valueTagged41_18 : bTagged18 host41 tags41_4 tags41_5 tags41_6 = 1088430747565725598680000 := by decide +kernel
theorem valueTagged41_19 : bTagged19 host41 tags41_4 tags41_5 tags41_6 = 6312752041555169192719680 := by decide +kernel
end Erdos23Certificate103R1H8Core
