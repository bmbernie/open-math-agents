import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags223_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (13, [1, 3, 6, 0]),
  (3, [1, 0, 3, 7]),
  (11, [0, 1, 4, 5]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (3, [0, 1, 5, 6]),
  (3, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (13, [2, 3, 6, 0]),
  (3, [2, 0, 3, 7]),
  (11, [0, 2, 4, 5]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (3, [0, 4, 5, 3]),
  (12, [0, 3, 6, 4]),
  (1, [0, 4, 3, 7]),
  (12, [0, 3, 6, 5]),
  (1, [0, 5, 3, 7]),
  (1, [3, 6, 0, 7]),
  (3, [0, 4, 5, 6]),
  (3, [0, 4, 5, 7]),
  (1, [0, 4, 6, 7]),
  (1, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (11, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (1, [1, 3, 4, 5]),
  (3, [3, 1, 6, 4]),
  (1, [1, 3, 4, 7]),
  (3, [3, 1, 6, 5]),
  (1, [1, 3, 5, 7]),
  (3, [3, 1, 6, 7]),
  (0, [1, 4, 5, 6]),
  (0, [1, 4, 5, 7]),
  (0, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (1, [2, 3, 4, 5]),
  (3, [3, 2, 6, 4]),
  (1, [2, 3, 4, 7]),
  (3, [3, 2, 6, 5]),
  (1, [2, 3, 5, 7]),
  (3, [3, 2, 6, 7]),
  (0, [2, 4, 5, 6]),
  (0, [2, 4, 5, 7]),
  (0, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (1, [3, 6, 4, 5]),
  (0, [3, 4, 5, 7]),
  (1, [3, 6, 4, 7]),
  (1, [3, 6, 5, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK223_4 : checkFootprintTags host223 4 tags223_4 = true := by decide +kernel
theorem tagLabelsOK223_4 : checkTagLabels models4 tags223_4 = true := by decide +kernel

def tags223_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [3, 0, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (75, [0, 1, 2, 4, 5]),
  (11, [0, 1, 2, 4, 6]),
  (11, [0, 1, 2, 4, 7]),
  (11, [0, 1, 2, 5, 6]),
  (11, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (77, [0, 1, 3, 4, 5]),
  (86, [0, 3, 1, 6, 4]),
  (13, [0, 1, 3, 4, 7]),
  (86, [0, 3, 1, 6, 5]),
  (13, [0, 1, 3, 5, 7]),
  (13, [1, 3, 6, 0, 7]),
  (11, [0, 1, 4, 5, 6]),
  (11, [0, 1, 4, 5, 7]),
  (3, [0, 1, 4, 6, 7]),
  (3, [0, 1, 5, 6, 7]),
  (77, [0, 2, 3, 4, 5]),
  (86, [0, 3, 2, 6, 4]),
  (13, [0, 2, 3, 4, 7]),
  (86, [0, 3, 2, 6, 5]),
  (13, [0, 2, 3, 5, 7]),
  (13, [2, 3, 6, 0, 7]),
  (11, [0, 2, 4, 5, 6]),
  (11, [0, 2, 4, 5, 7]),
  (3, [0, 2, 4, 6, 7]),
  (3, [0, 2, 5, 6, 7]),
  (76, [0, 3, 6, 4, 5]),
  (3, [0, 4, 5, 3, 7]),
  (12, [0, 3, 6, 4, 7]),
  (12, [0, 3, 6, 5, 7]),
  (3, [0, 4, 5, 6, 7]),
  (3, [3, 1, 2, 4, 5]),
  (11, [3, 1, 2, 6, 4]),
  (3, [3, 1, 2, 4, 7]),
  (11, [3, 1, 2, 6, 5]),
  (3, [3, 1, 2, 5, 7]),
  (11, [3, 1, 2, 6, 7]),
  (0, [1, 2, 4, 5, 6]),
  (0, [1, 2, 4, 5, 7]),
  (0, [1, 2, 4, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (3, [3, 1, 6, 4, 5]),
  (1, [1, 3, 4, 5, 7]),
  (3, [3, 1, 6, 4, 7]),
  (3, [3, 1, 6, 5, 7]),
  (0, [1, 4, 5, 6, 7]),
  (3, [3, 2, 6, 4, 5]),
  (1, [2, 3, 4, 5, 7]),
  (3, [3, 2, 6, 4, 7]),
  (3, [3, 2, 6, 5, 7]),
  (0, [2, 4, 5, 6, 7]),
  (1, [3, 6, 4, 5, 7])
]
theorem tagsOK223_5 : checkFootprintTags host223 5 tags223_5 = true := by decide +kernel
theorem tagLabelsOK223_5 : checkTagLabels models5 tags223_5 = true := by decide +kernel

def tags223_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (1182, [0, 3, 1, 2, 6, 4]),
  (94, [0, 3, 1, 2, 4, 7]),
  (1182, [0, 3, 1, 2, 6, 5]),
  (94, [0, 3, 1, 2, 5, 7]),
  (94, [3, 0, 1, 2, 6, 7]),
  (75, [0, 1, 2, 4, 5, 6]),
  (75, [0, 1, 2, 4, 5, 7]),
  (11, [0, 1, 2, 4, 6, 7]),
  (11, [0, 1, 2, 5, 6, 7]),
  (1110, [0, 3, 1, 6, 4, 5]),
  (77, [0, 1, 3, 4, 5, 7]),
  (86, [0, 3, 1, 6, 4, 7]),
  (86, [0, 3, 1, 6, 5, 7]),
  (11, [0, 1, 4, 5, 6, 7]),
  (1110, [0, 3, 2, 6, 4, 5]),
  (77, [0, 2, 3, 4, 5, 7]),
  (86, [0, 3, 2, 6, 4, 7]),
  (86, [0, 3, 2, 6, 5, 7]),
  (11, [0, 2, 4, 5, 6, 7]),
  (76, [0, 3, 6, 4, 5, 7]),
  (11, [3, 1, 2, 6, 4, 5]),
  (3, [3, 1, 2, 4, 5, 7]),
  (11, [3, 1, 2, 6, 4, 7]),
  (11, [3, 1, 2, 6, 5, 7]),
  (0, [1, 2, 4, 5, 6, 7]),
  (3, [3, 1, 6, 4, 5, 7]),
  (3, [3, 2, 6, 4, 5, 7])
]
theorem tagsOK223_6 : checkFootprintTags host223 6 tags223_6 = true := by decide +kernel
theorem tagLabelsOK223_6 : checkTagLabels models6 tags223_6 = true := by decide +kernel

theorem valueTagged223_0 : bTagged0 host223 tags223_4 tags223_5 tags223_6 = -8448362161459200000000000 := by decide +kernel
theorem valueTagged223_2 : bTagged2 host223 tags223_4 tags223_5 tags223_6 = 251516439840000000000000 := by decide +kernel
theorem valueTagged223_3 : bTagged3 host223 tags223_4 tags223_5 tags223_6 = 0 := by decide +kernel
theorem valueTagged223_5 : bTagged5 host223 tags223_4 tags223_5 tags223_6 = -3715709631160266229996800 := by decide +kernel
theorem valueTagged223_6 : bTagged6 host223 tags223_4 tags223_5 tags223_6 = 5635576484508407481446400 := by decide +kernel
theorem valueTagged223_7 : bTagged7 host223 tags223_4 tags223_5 tags223_6 = 1261743534019799442028800 := by decide +kernel
theorem valueTagged223_8 : bTagged8 host223 tags223_4 tags223_5 tags223_6 = 545918155993911067718400 := by decide +kernel
theorem valueTagged223_9 : bTagged9 host223 tags223_4 tags223_5 tags223_6 = 265766681050055837740800 := by decide +kernel
theorem valueTagged223_10 : bTagged10 host223 tags223_4 tags223_5 tags223_6 = 0 := by decide +kernel
theorem valueTagged223_11 : bTagged11 host223 tags223_4 tags223_5 tags223_6 = 0 := by decide +kernel
theorem valueTagged223_12 : bTagged12 host223 tags223_4 tags223_5 tags223_6 = 0 := by decide +kernel
theorem valueTagged223_13 : bTagged13 host223 tags223_4 tags223_5 tags223_6 = 0 := by decide +kernel
theorem valueTagged223_14 : bTagged14 host223 tags223_4 tags223_5 tags223_6 = 0 := by decide +kernel
theorem valueTagged223_15 : bTagged15 host223 tags223_4 tags223_5 tags223_6 = 0 := by decide +kernel
theorem valueTagged223_16 : bTagged16 host223 tags223_4 tags223_5 tags223_6 = 827177403839595217344000 := by decide +kernel
theorem valueTagged223_17 : bTagged17 host223 tags223_4 tags223_5 tags223_6 = 705224253270287407714560 := by decide +kernel
theorem valueTagged223_18 : bTagged18 host223 tags223_4 tags223_5 tags223_6 = 1794683714982236203515840 := by decide +kernel
theorem valueTagged223_19 : bTagged19 host223 tags223_4 tags223_5 tags223_6 = 2621945436053949472005120 := by decide +kernel
end Erdos23Certificate103R1H8Core
