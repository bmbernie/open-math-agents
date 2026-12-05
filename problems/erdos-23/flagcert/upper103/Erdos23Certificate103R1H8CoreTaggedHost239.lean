import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags239_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (13, [0, 2, 6, 1]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (13, [0, 1, 5, 4]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [0, 2, 4, 5]),
  (13, [0, 2, 6, 4]),
  (3, [0, 2, 4, 7]),
  (3, [2, 0, 6, 5]),
  (1, [0, 2, 5, 7]),
  (3, [2, 0, 6, 7]),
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
  (13, [1, 3, 2, 5]),
  (13, [2, 3, 1, 6]),
  (3, [3, 1, 2, 7]),
  (1, [1, 5, 2, 4]),
  (1, [2, 6, 1, 4]),
  (0, [1, 2, 4, 7]),
  (12, [1, 2, 6, 5]),
  (1, [1, 5, 2, 7]),
  (1, [2, 6, 1, 7]),
  (3, [1, 3, 5, 4]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (1, [1, 5, 4, 6]),
  (1, [1, 5, 4, 7]),
  (0, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (1, [2, 3, 4, 5]),
  (3, [2, 3, 6, 4]),
  (1, [2, 3, 4, 7]),
  (3, [2, 3, 6, 5]),
  (1, [2, 3, 5, 7]),
  (3, [2, 3, 6, 7]),
  (1, [2, 6, 4, 5]),
  (0, [2, 4, 5, 7]),
  (1, [2, 6, 4, 7]),
  (1, [2, 6, 5, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK239_4 : checkFootprintTags host239 4 tags239_4 = true := by decide +kernel
theorem tagLabelsOK239_4 : checkTagLabels models4 tags239_4 = true := by decide +kernel

def tags239_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [2, 1, 0, 3, 6]),
  (30, [0, 3, 1, 2, 7]),
  (77, [0, 1, 5, 2, 4]),
  (77, [0, 2, 6, 1, 4]),
  (11, [0, 1, 2, 4, 7]),
  (86, [1, 2, 0, 6, 5]),
  (13, [0, 1, 5, 2, 7]),
  (13, [0, 2, 6, 1, 7]),
  (77, [1, 0, 4, 3, 5]),
  (13, [0, 1, 3, 4, 6]),
  (13, [0, 1, 3, 4, 7]),
  (11, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (13, [0, 1, 5, 4, 6]),
  (13, [0, 1, 5, 4, 7]),
  (3, [0, 1, 4, 6, 7]),
  (3, [1, 0, 5, 6, 7]),
  (13, [0, 2, 3, 4, 5]),
  (77, [2, 0, 4, 3, 6]),
  (13, [0, 2, 3, 4, 7]),
  (11, [2, 0, 3, 6, 5]),
  (3, [2, 0, 3, 5, 7]),
  (11, [2, 0, 3, 6, 7]),
  (13, [0, 2, 6, 4, 5]),
  (3, [0, 2, 4, 5, 7]),
  (13, [0, 2, 6, 4, 7]),
  (3, [2, 0, 6, 5, 7]),
  (1, [0, 4, 3, 5, 6]),
  (1, [0, 4, 3, 5, 7]),
  (1, [0, 4, 3, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (1, [0, 4, 5, 6, 7]),
  (13, [1, 3, 2, 5, 4]),
  (13, [2, 3, 1, 6, 4]),
  (3, [3, 1, 2, 4, 7]),
  (86, [1, 2, 3, 6, 5]),
  (13, [1, 3, 2, 5, 7]),
  (13, [2, 3, 1, 6, 7]),
  (12, [1, 2, 6, 5, 4]),
  (1, [1, 5, 2, 4, 7]),
  (1, [2, 6, 1, 4, 7]),
  (12, [1, 2, 6, 5, 7]),
  (3, [1, 3, 5, 4, 6]),
  (3, [1, 3, 5, 4, 7]),
  (1, [1, 3, 4, 6, 7]),
  (3, [1, 3, 5, 6, 7]),
  (1, [1, 5, 4, 6, 7]),
  (3, [2, 3, 6, 4, 5]),
  (1, [2, 3, 4, 5, 7]),
  (3, [2, 3, 6, 4, 7]),
  (3, [2, 3, 6, 5, 7]),
  (1, [2, 6, 4, 5, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK239_5 : checkFootprintTags host239 5 tags239_5 = true := by decide +kernel
theorem tagLabelsOK239_5 : checkTagLabels models5 tags239_5 = true := by decide +kernel

def tags239_6 : List (RootTag 8) := [
  (1197, [0, 1, 3, 2, 5, 4]),
  (1197, [0, 2, 3, 1, 6, 4]),
  (94, [0, 3, 1, 2, 4, 7]),
  (1182, [1, 2, 0, 3, 6, 5]),
  (94, [1, 2, 0, 3, 5, 7]),
  (94, [2, 1, 0, 3, 6, 7]),
  (1187, [0, 1, 2, 6, 5, 4]),
  (77, [0, 1, 5, 2, 4, 7]),
  (77, [0, 2, 6, 1, 4, 7]),
  (86, [1, 2, 0, 6, 5, 7]),
  (77, [1, 0, 4, 3, 5, 6]),
  (77, [1, 0, 4, 3, 5, 7]),
  (13, [0, 1, 3, 4, 6, 7]),
  (11, [1, 0, 3, 5, 6, 7]),
  (13, [0, 1, 5, 4, 6, 7]),
  (77, [2, 0, 4, 3, 6, 5]),
  (13, [0, 2, 3, 4, 5, 7]),
  (77, [2, 0, 4, 3, 6, 7]),
  (11, [2, 0, 3, 6, 5, 7]),
  (13, [0, 2, 6, 4, 5, 7]),
  (1, [0, 4, 3, 5, 6, 7]),
  (86, [1, 2, 3, 6, 5, 4]),
  (13, [1, 3, 2, 5, 4, 7]),
  (13, [2, 3, 1, 6, 4, 7]),
  (86, [1, 2, 3, 6, 5, 7]),
  (12, [1, 2, 6, 5, 4, 7]),
  (3, [1, 3, 5, 4, 6, 7]),
  (3, [2, 3, 6, 4, 5, 7])
]
theorem tagsOK239_6 : checkFootprintTags host239 6 tags239_6 = true := by decide +kernel
theorem tagLabelsOK239_6 : checkTagLabels models6 tags239_6 = true := by decide +kernel

theorem valueTagged239_0 : bTagged0 host239 tags239_4 tags239_5 tags239_6 = -8754249574886400000000000 := by decide +kernel
theorem valueTagged239_1 : bTagged1 host239 tags239_4 tags239_5 tags239_6 = -4400480256000000000000 := by decide +kernel
theorem valueTagged239_2 : bTagged2 host239 tags239_4 tags239_5 tags239_6 = -177128618112000000000000 := by decide +kernel
theorem valueTagged239_3 : bTagged3 host239 tags239_4 tags239_5 tags239_6 = 0 := by decide +kernel
theorem valueTagged239_4 : bTagged4 host239 tags239_4 tags239_5 tags239_6 = 0 := by decide +kernel
theorem valueTagged239_5 : bTagged5 host239 tags239_4 tags239_5 tags239_6 = 254334644926129516780800 := by decide +kernel
theorem valueTagged239_6 : bTagged6 host239 tags239_4 tags239_5 tags239_6 = 5170950349232022821145600 := by decide +kernel
theorem valueTagged239_7 : bTagged7 host239 tags239_4 tags239_5 tags239_6 = -506125508280144140534400 := by decide +kernel
theorem valueTagged239_8 : bTagged8 host239 tags239_4 tags239_5 tags239_6 = 0 := by decide +kernel
theorem valueTagged239_9 : bTagged9 host239 tags239_4 tags239_5 tags239_6 = -533518149357656704454400 := by decide +kernel
theorem valueTagged239_10 : bTagged10 host239 tags239_4 tags239_5 tags239_6 = 0 := by decide +kernel
theorem valueTagged239_11 : bTagged11 host239 tags239_4 tags239_5 tags239_6 = -3933778640729082466809600 := by decide +kernel
theorem valueTagged239_12 : bTagged12 host239 tags239_4 tags239_5 tags239_6 = 0 := by decide +kernel
theorem valueTagged239_13 : bTagged13 host239 tags239_4 tags239_5 tags239_6 = 0 := by decide +kernel
theorem valueTagged239_14 : bTagged14 host239 tags239_4 tags239_5 tags239_6 = 4256250383843050803993600 := by decide +kernel
theorem valueTagged239_15 : bTagged15 host239 tags239_4 tags239_5 tags239_6 = 2300974161292865464430400 := by decide +kernel
theorem valueTagged239_16 : bTagged16 host239 tags239_4 tags239_5 tags239_6 = 0 := by decide +kernel
theorem valueTagged239_17 : bTagged17 host239 tags239_4 tags239_5 tags239_6 = -376728536551150416623040 := by decide +kernel
theorem valueTagged239_18 : bTagged18 host239 tags239_4 tags239_5 tags239_6 = 96410085558570570672000 := by decide +kernel
theorem valueTagged239_19 : bTagged19 host239 tags239_4 tags239_5 tags239_6 = 2148739917270747720414720 := by decide +kernel
end Erdos23Certificate103R1H8Core
