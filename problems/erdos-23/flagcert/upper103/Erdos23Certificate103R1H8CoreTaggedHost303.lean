import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags303_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (13, [0, 1, 4, 5]),
  (11, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (13, [0, 1, 6, 5]),
  (3, [0, 1, 5, 7]),
  (3, [1, 0, 6, 7]),
  (11, [2, 0, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [0, 5, 3, 4]),
  (0, [0, 3, 4, 6]),
  (0, [0, 3, 4, 7]),
  (1, [0, 5, 3, 6]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (1, [0, 5, 4, 6]),
  (1, [0, 5, 4, 7]),
  (0, [0, 4, 6, 7]),
  (1, [0, 5, 6, 7]),
  (30, [1, 2, 3, 4]),
  (3, [3, 1, 2, 5]),
  (13, [1, 3, 2, 6]),
  (3, [3, 1, 2, 7]),
  (3, [4, 1, 2, 5]),
  (13, [1, 4, 2, 6]),
  (3, [4, 1, 2, 7]),
  (1, [1, 6, 2, 5]),
  (0, [1, 2, 5, 7]),
  (1, [1, 6, 2, 7]),
  (3, [1, 3, 4, 5]),
  (11, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (3, [1, 3, 6, 5]),
  (1, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (3, [1, 4, 6, 5]),
  (1, [1, 4, 5, 7]),
  (3, [1, 4, 6, 7]),
  (1, [1, 6, 5, 7]),
  (3, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (1, [2, 4, 5, 6]),
  (1, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK303_4 : checkFootprintTags host303 4 tags303_4 = true := by decide +kernel
theorem tagLabelsOK303_4 : checkTagLabels models4 tags303_4 = true := by decide +kernel

def tags303_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [1, 2, 0, 3, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [0, 4, 1, 2, 5]),
  (94, [1, 2, 0, 4, 6]),
  (30, [0, 4, 1, 2, 7]),
  (77, [0, 1, 6, 2, 5]),
  (11, [0, 1, 2, 5, 7]),
  (13, [0, 1, 6, 2, 7]),
  (77, [1, 0, 5, 3, 4]),
  (75, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (77, [1, 0, 5, 3, 6]),
  (13, [0, 1, 3, 5, 7]),
  (11, [1, 0, 3, 6, 7]),
  (77, [1, 0, 5, 4, 6]),
  (13, [0, 1, 4, 5, 7]),
  (11, [1, 0, 4, 6, 7]),
  (13, [0, 1, 6, 5, 7]),
  (77, [2, 0, 5, 3, 4]),
  (11, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (13, [0, 2, 3, 5, 6]),
  (13, [0, 2, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (13, [0, 2, 4, 5, 6]),
  (13, [0, 2, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (3, [0, 2, 5, 6, 7]),
  (1, [0, 5, 3, 4, 6]),
  (1, [0, 5, 3, 4, 7]),
  (0, [0, 3, 4, 6, 7]),
  (1, [0, 5, 3, 6, 7]),
  (1, [0, 5, 4, 6, 7]),
  (30, [1, 2, 3, 4, 5]),
  (94, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (13, [1, 3, 2, 6, 5]),
  (3, [3, 1, 2, 5, 7]),
  (13, [1, 3, 2, 6, 7]),
  (13, [1, 4, 2, 6, 5]),
  (3, [4, 1, 2, 5, 7]),
  (13, [1, 4, 2, 6, 7]),
  (1, [1, 6, 2, 5, 7]),
  (11, [1, 3, 4, 6, 5]),
  (3, [1, 3, 4, 5, 7]),
  (11, [1, 3, 4, 6, 7]),
  (3, [1, 3, 6, 5, 7]),
  (3, [1, 4, 6, 5, 7]),
  (3, [2, 3, 4, 5, 6]),
  (3, [2, 3, 4, 5, 7]),
  (3, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (1, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK303_5 : checkFootprintTags host303 5 tags303_5 = true := by decide +kernel
theorem tagLabelsOK303_5 : checkTagLabels models5 tags303_5 = true := by decide +kernel

def tags303_6 : List (RootTag 8) := [
  (3302, [1, 2, 0, 5, 3, 4]),
  (1246, [1, 2, 0, 3, 4, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (1197, [0, 1, 3, 2, 6, 5]),
  (94, [0, 3, 1, 2, 5, 7]),
  (94, [1, 2, 0, 3, 6, 7]),
  (1197, [0, 1, 4, 2, 6, 5]),
  (94, [0, 4, 1, 2, 5, 7]),
  (94, [1, 2, 0, 4, 6, 7]),
  (77, [0, 1, 6, 2, 5, 7]),
  (1101, [1, 0, 5, 3, 4, 6]),
  (77, [1, 0, 5, 3, 4, 7]),
  (75, [1, 0, 3, 4, 6, 7]),
  (77, [1, 0, 5, 3, 6, 7]),
  (77, [1, 0, 5, 4, 6, 7]),
  (77, [2, 0, 5, 3, 4, 6]),
  (77, [2, 0, 5, 3, 4, 7]),
  (11, [2, 0, 3, 4, 6, 7]),
  (13, [0, 2, 3, 5, 6, 7]),
  (13, [0, 2, 4, 5, 6, 7]),
  (1, [0, 5, 3, 4, 6, 7]),
  (94, [1, 2, 3, 4, 6, 5]),
  (30, [1, 2, 3, 4, 5, 7]),
  (94, [1, 2, 3, 4, 6, 7]),
  (13, [1, 3, 2, 6, 5, 7]),
  (13, [1, 4, 2, 6, 5, 7]),
  (11, [1, 3, 4, 6, 5, 7]),
  (3, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK303_6 : checkFootprintTags host303 6 tags303_6 = true := by decide +kernel
theorem tagLabelsOK303_6 : checkTagLabels models6 tags303_6 = true := by decide +kernel

theorem valueTagged303_0 : bTagged0 host303 tags303_4 tags303_5 tags303_6 = 847962301017600000000000 := by decide +kernel
theorem valueTagged303_1 : bTagged1 host303 tags303_4 tags303_5 tags303_6 = -92410085376000000000000 := by decide +kernel
theorem valueTagged303_2 : bTagged2 host303 tags303_4 tags303_5 tags303_6 = 644276076192000000000000 := by decide +kernel
theorem valueTagged303_3 : bTagged3 host303 tags303_4 tags303_5 tags303_6 = 1768115799949172091342240 := by decide +kernel
theorem valueTagged303_4 : bTagged4 host303 tags303_4 tags303_5 tags303_6 = 0 := by decide +kernel
theorem valueTagged303_5 : bTagged5 host303 tags303_4 tags303_5 tags303_6 = -2153742752344651663305600 := by decide +kernel
theorem valueTagged303_6 : bTagged6 host303 tags303_4 tags303_5 tags303_6 = -3866610581095065754406400 := by decide +kernel
theorem valueTagged303_7 : bTagged7 host303 tags303_4 tags303_5 tags303_6 = 5184758545775902017734400 := by decide +kernel
theorem valueTagged303_8 : bTagged8 host303 tags303_4 tags303_5 tags303_6 = 0 := by decide +kernel
theorem valueTagged303_9 : bTagged9 host303 tags303_4 tags303_5 tags303_6 = 0 := by decide +kernel
theorem valueTagged303_10 : bTagged10 host303 tags303_4 tags303_5 tags303_6 = -114438170118926467526400 := by decide +kernel
theorem valueTagged303_11 : bTagged11 host303 tags303_4 tags303_5 tags303_6 = -4387951532180886566918400 := by decide +kernel
theorem valueTagged303_12 : bTagged12 host303 tags303_4 tags303_5 tags303_6 = -1515690116125361595619200 := by decide +kernel
theorem valueTagged303_13 : bTagged13 host303 tags303_4 tags303_5 tags303_6 = 0 := by decide +kernel
theorem valueTagged303_14 : bTagged14 host303 tags303_4 tags303_5 tags303_6 = 2717754411704224865728800 := by decide +kernel
theorem valueTagged303_15 : bTagged15 host303 tags303_4 tags303_5 tags303_6 = 1052670923338278619094400 := by decide +kernel
theorem valueTagged303_16 : bTagged16 host303 tags303_4 tags303_5 tags303_6 = 0 := by decide +kernel
theorem valueTagged303_17 : bTagged17 host303 tags303_4 tags303_5 tags303_6 = 166148136999806863912320 := by decide +kernel
theorem valueTagged303_18 : bTagged18 host303 tags303_4 tags303_5 tags303_6 = -916171061190784505620800 := by decide +kernel
theorem valueTagged303_19 : bTagged19 host303 tags303_4 tags303_5 tags303_6 = 607015018706939719674240 := by decide +kernel
end Erdos23Certificate103R1H8Core
