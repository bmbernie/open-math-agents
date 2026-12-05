import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags302_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (11, [0, 1, 2, 5]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (13, [0, 1, 3, 5]),
  (13, [0, 1, 3, 6]),
  (3, [1, 0, 3, 7]),
  (13, [0, 1, 4, 5]),
  (13, [0, 1, 4, 6]),
  (3, [1, 0, 4, 7]),
  (11, [0, 1, 5, 6]),
  (13, [0, 5, 7, 1]),
  (3, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (13, [0, 2, 3, 5]),
  (13, [0, 2, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 2, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (11, [0, 2, 5, 6]),
  (13, [0, 5, 7, 2]),
  (3, [0, 2, 6, 7]),
  (1, [0, 5, 3, 4]),
  (1, [0, 6, 3, 4]),
  (0, [0, 3, 4, 7]),
  (3, [0, 5, 6, 3]),
  (3, [5, 0, 7, 3]),
  (1, [0, 6, 3, 7]),
  (3, [0, 5, 6, 4]),
  (3, [5, 0, 7, 4]),
  (1, [0, 6, 4, 7]),
  (13, [0, 5, 7, 6]),
  (30, [1, 2, 3, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (3, [4, 1, 2, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (0, [1, 2, 5, 6]),
  (1, [5, 7, 1, 2]),
  (0, [1, 2, 6, 7]),
  (3, [1, 3, 4, 5]),
  (3, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (1, [1, 3, 5, 6]),
  (12, [1, 5, 7, 3]),
  (1, [1, 3, 6, 7]),
  (1, [1, 4, 5, 6]),
  (12, [1, 5, 7, 4]),
  (1, [1, 4, 6, 7]),
  (1, [5, 7, 1, 6]),
  (3, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (12, [2, 5, 7, 3]),
  (1, [2, 3, 6, 7]),
  (1, [2, 4, 5, 6]),
  (12, [2, 5, 7, 4]),
  (1, [2, 4, 6, 7]),
  (1, [5, 7, 2, 6]),
  (0, [3, 4, 5, 6]),
  (1, [5, 7, 3, 4]),
  (0, [3, 4, 6, 7]),
  (1, [5, 7, 3, 6]),
  (1, [5, 7, 4, 6])
]
theorem tagsOK302_4 : checkFootprintTags host302 4 tags302_4 = true := by decide +kernel
theorem tagLabelsOK302_4 : checkTagLabels models4 tags302_4 = true := by decide +kernel

def tags302_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [0, 4, 1, 2, 5]),
  (94, [0, 4, 1, 2, 6]),
  (30, [0, 4, 1, 2, 7]),
  (75, [0, 1, 2, 5, 6]),
  (77, [0, 5, 7, 1, 2]),
  (11, [0, 1, 2, 6, 7]),
  (77, [1, 0, 5, 3, 4]),
  (77, [1, 0, 6, 3, 4]),
  (11, [1, 0, 3, 4, 7]),
  (77, [0, 1, 3, 5, 6]),
  (86, [1, 5, 0, 7, 3]),
  (13, [0, 1, 3, 6, 7]),
  (77, [0, 1, 4, 5, 6]),
  (86, [1, 5, 0, 7, 4]),
  (13, [0, 1, 4, 6, 7]),
  (77, [0, 5, 7, 1, 6]),
  (77, [2, 0, 5, 3, 4]),
  (77, [2, 0, 6, 3, 4]),
  (11, [2, 0, 3, 4, 7]),
  (77, [0, 2, 3, 5, 6]),
  (86, [2, 5, 0, 7, 3]),
  (13, [0, 2, 3, 6, 7]),
  (77, [0, 2, 4, 5, 6]),
  (86, [2, 5, 0, 7, 4]),
  (13, [0, 2, 4, 6, 7]),
  (77, [0, 5, 7, 2, 6]),
  (3, [0, 5, 6, 3, 4]),
  (3, [5, 0, 7, 3, 4]),
  (1, [0, 6, 3, 4, 7]),
  (13, [0, 5, 7, 6, 3]),
  (13, [0, 5, 7, 6, 4]),
  (30, [1, 2, 3, 4, 5]),
  (30, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (3, [3, 1, 2, 5, 6]),
  (76, [3, 5, 7, 1, 2]),
  (3, [3, 1, 2, 6, 7]),
  (3, [4, 1, 2, 5, 6]),
  (76, [4, 5, 7, 1, 2]),
  (3, [4, 1, 2, 6, 7]),
  (1, [5, 7, 1, 2, 6]),
  (3, [1, 3, 4, 5, 6]),
  (76, [1, 5, 7, 3, 4]),
  (3, [1, 3, 4, 6, 7]),
  (12, [1, 5, 7, 3, 6]),
  (12, [1, 5, 7, 4, 6]),
  (3, [2, 3, 4, 5, 6]),
  (76, [2, 5, 7, 3, 4]),
  (3, [2, 3, 4, 6, 7]),
  (12, [2, 5, 7, 3, 6]),
  (12, [2, 5, 7, 4, 6]),
  (1, [5, 7, 3, 4, 6])
]
theorem tagsOK302_5 : checkFootprintTags host302 5 tags302_5 = true := by decide +kernel
theorem tagLabelsOK302_5 : checkTagLabels models5 tags302_5 = true := by decide +kernel

def tags302_6 : List (RootTag 8) := [
  (3302, [1, 2, 0, 5, 3, 4]),
  (3302, [1, 2, 0, 6, 3, 4]),
  (222, [1, 2, 0, 3, 4, 7]),
  (1118, [0, 3, 1, 2, 5, 6]),
  (3298, [0, 3, 5, 7, 1, 2]),
  (94, [0, 3, 1, 2, 6, 7]),
  (1118, [0, 4, 1, 2, 5, 6]),
  (3298, [0, 4, 5, 7, 1, 2]),
  (94, [0, 4, 1, 2, 6, 7]),
  (1101, [0, 5, 7, 1, 2, 6]),
  (1109, [0, 1, 3, 4, 5, 6]),
  (1110, [1, 5, 0, 7, 3, 4]),
  (77, [1, 0, 6, 3, 4, 7]),
  (1187, [0, 1, 5, 7, 3, 6]),
  (1187, [0, 1, 5, 7, 4, 6]),
  (1109, [0, 2, 3, 4, 5, 6]),
  (1110, [2, 5, 0, 7, 3, 4]),
  (77, [2, 0, 6, 3, 4, 7]),
  (1187, [0, 2, 5, 7, 3, 6]),
  (1187, [0, 2, 5, 7, 4, 6]),
  (13, [0, 5, 7, 6, 3, 4]),
  (30, [1, 2, 3, 4, 5, 6]),
  (3296, [1, 2, 5, 7, 3, 4]),
  (30, [1, 2, 3, 4, 6, 7]),
  (76, [3, 5, 7, 1, 2, 6]),
  (76, [4, 5, 7, 1, 2, 6]),
  (76, [1, 5, 7, 3, 4, 6]),
  (76, [2, 5, 7, 3, 4, 6])
]
theorem tagsOK302_6 : checkFootprintTags host302 6 tags302_6 = true := by decide +kernel
theorem tagLabelsOK302_6 : checkTagLabels models6 tags302_6 = true := by decide +kernel

theorem valueTagged302_0 : bTagged0 host302 tags302_4 tags302_5 tags302_6 = 3829922239680000000000000 := by decide +kernel
theorem valueTagged302_1 : bTagged1 host302 tags302_4 tags302_5 tags302_6 = 0 := by decide +kernel
theorem valueTagged302_2 : bTagged2 host302 tags302_4 tags302_5 tags302_6 = 629035615008000000000000 := by decide +kernel
theorem valueTagged302_3 : bTagged3 host302 tags302_4 tags302_5 tags302_6 = 547935072883614532462080 := by decide +kernel
theorem valueTagged302_4 : bTagged4 host302 tags302_4 tags302_5 tags302_6 = 0 := by decide +kernel
theorem valueTagged302_5 : bTagged5 host302 tags302_4 tags302_5 tags302_6 = 0 := by decide +kernel
theorem valueTagged302_6 : bTagged6 host302 tags302_4 tags302_5 tags302_6 = 2794549914428188965753600 := by decide +kernel
theorem valueTagged302_7 : bTagged7 host302 tags302_4 tags302_5 tags302_6 = -7144538946152763027744000 := by decide +kernel
theorem valueTagged302_8 : bTagged8 host302 tags302_4 tags302_5 tags302_6 = -11892343321374526269792000 := by decide +kernel
theorem valueTagged302_9 : bTagged9 host302 tags302_4 tags302_5 tags302_6 = 14689376664758727454080000 := by decide +kernel
theorem valueTagged302_10 : bTagged10 host302 tags302_4 tags302_5 tags302_6 = -1217715881064392244787200 := by decide +kernel
theorem valueTagged302_11 : bTagged11 host302 tags302_4 tags302_5 tags302_6 = 0 := by decide +kernel
theorem valueTagged302_12 : bTagged12 host302 tags302_4 tags302_5 tags302_6 = -1384659645613252613510400 := by decide +kernel
theorem valueTagged302_13 : bTagged13 host302 tags302_4 tags302_5 tags302_6 = 0 := by decide +kernel
theorem valueTagged302_14 : bTagged14 host302 tags302_4 tags302_5 tags302_6 = 0 := by decide +kernel
theorem valueTagged302_15 : bTagged15 host302 tags302_4 tags302_5 tags302_6 = -424975422287937138652800 := by decide +kernel
theorem valueTagged302_16 : bTagged16 host302 tags302_4 tags302_5 tags302_6 = -712618979464766291558400 := by decide +kernel
theorem valueTagged302_17 : bTagged17 host302 tags302_4 tags302_5 tags302_6 = 887300799840996556521600 := by decide +kernel
theorem valueTagged302_18 : bTagged18 host302 tags302_4 tags302_5 tags302_6 = -874497815219147951729280 := by decide +kernel
theorem valueTagged302_19 : bTagged19 host302 tags302_4 tags302_5 tags302_6 = 214995240303964683003840 := by decide +kernel
end Erdos23Certificate103R1H8Core
