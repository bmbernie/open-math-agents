import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags330_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (13, [1, 3, 7, 0]),
  (11, [1, 0, 4, 5]),
  (13, [0, 1, 4, 6]),
  (3, [1, 0, 4, 7]),
  (13, [0, 1, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (11, [2, 0, 3, 5]),
  (13, [0, 2, 3, 6]),
  (13, [2, 3, 7, 0]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 2, 5, 6]),
  (3, [2, 0, 5, 7]),
  (3, [0, 2, 6, 7]),
  (0, [0, 3, 4, 5]),
  (1, [0, 6, 3, 4]),
  (1, [3, 7, 0, 4]),
  (1, [0, 6, 3, 5]),
  (1, [3, 7, 0, 5]),
  (12, [0, 3, 7, 6]),
  (1, [0, 6, 4, 5]),
  (0, [0, 4, 5, 7]),
  (1, [0, 6, 4, 7]),
  (1, [0, 6, 5, 7]),
  (30, [1, 2, 3, 4]),
  (30, [1, 2, 3, 5]),
  (3, [3, 1, 2, 6]),
  (11, [3, 1, 2, 7]),
  (30, [1, 2, 4, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (11, [1, 3, 4, 5]),
  (3, [1, 3, 4, 6]),
  (13, [1, 3, 7, 4]),
  (3, [1, 3, 5, 6]),
  (13, [1, 3, 7, 5]),
  (3, [3, 1, 7, 6]),
  (3, [1, 4, 5, 6]),
  (3, [1, 4, 5, 7]),
  (1, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (11, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (13, [2, 3, 7, 4]),
  (3, [2, 3, 5, 6]),
  (13, [2, 3, 7, 5]),
  (3, [3, 2, 7, 6]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (1, [3, 7, 4, 5]),
  (1, [3, 7, 4, 6]),
  (1, [3, 7, 5, 6]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK330_4 : checkFootprintTags host330 4 tags330_4 = true := by decide +kernel
theorem tagLabelsOK330_4 : checkTagLabels models4 tags330_4 = true := by decide +kernel

def tags330_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (94, [0, 3, 1, 2, 6]),
  (94, [3, 0, 1, 2, 7]),
  (222, [1, 2, 0, 4, 5]),
  (94, [0, 4, 1, 2, 6]),
  (30, [0, 4, 1, 2, 7]),
  (94, [0, 5, 1, 2, 6]),
  (30, [0, 5, 1, 2, 7]),
  (11, [0, 1, 2, 6, 7]),
  (75, [1, 0, 3, 4, 5]),
  (77, [1, 0, 6, 3, 4]),
  (77, [1, 3, 7, 0, 4]),
  (77, [1, 0, 6, 3, 5]),
  (77, [1, 3, 7, 0, 5]),
  (86, [0, 3, 1, 7, 6]),
  (77, [1, 0, 6, 4, 5]),
  (11, [1, 0, 4, 5, 7]),
  (13, [0, 1, 4, 6, 7]),
  (13, [0, 1, 5, 6, 7]),
  (75, [2, 0, 3, 4, 5]),
  (77, [2, 0, 6, 3, 4]),
  (77, [2, 3, 7, 0, 4]),
  (77, [2, 0, 6, 3, 5]),
  (77, [2, 3, 7, 0, 5]),
  (86, [0, 3, 2, 7, 6]),
  (77, [2, 0, 6, 4, 5]),
  (11, [2, 0, 4, 5, 7]),
  (13, [0, 2, 4, 6, 7]),
  (13, [0, 2, 5, 6, 7]),
  (1, [0, 6, 3, 4, 5]),
  (1, [3, 7, 0, 4, 5]),
  (12, [0, 3, 7, 6, 4]),
  (12, [0, 3, 7, 6, 5]),
  (1, [0, 6, 4, 5, 7]),
  (222, [1, 2, 3, 4, 5]),
  (30, [1, 2, 3, 4, 6]),
  (94, [3, 4, 1, 2, 7]),
  (30, [1, 2, 3, 5, 6]),
  (94, [3, 5, 1, 2, 7]),
  (11, [3, 1, 2, 7, 6]),
  (30, [1, 2, 4, 5, 6]),
  (30, [1, 2, 4, 5, 7]),
  (3, [4, 1, 2, 6, 7]),
  (3, [5, 1, 2, 6, 7]),
  (11, [1, 3, 4, 5, 6]),
  (77, [1, 3, 7, 4, 5]),
  (13, [1, 3, 7, 4, 6]),
  (13, [1, 3, 7, 5, 6]),
  (3, [1, 4, 5, 6, 7]),
  (11, [2, 3, 4, 5, 6]),
  (77, [2, 3, 7, 4, 5]),
  (13, [2, 3, 7, 4, 6]),
  (13, [2, 3, 7, 5, 6]),
  (3, [2, 4, 5, 6, 7]),
  (1, [3, 7, 4, 5, 6])
]
theorem tagsOK330_5 : checkFootprintTags host330 5 tags330_5 = true := by decide +kernel
theorem tagLabelsOK330_5 : checkTagLabels models5 tags330_5 = true := by decide +kernel

def tags330_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (3302, [1, 2, 0, 6, 3, 4]),
  (3302, [1, 2, 3, 7, 0, 4]),
  (3302, [1, 2, 0, 6, 3, 5]),
  (3302, [1, 2, 3, 7, 0, 5]),
  (1182, [0, 3, 1, 2, 7, 6]),
  (3302, [1, 2, 0, 6, 4, 5]),
  (222, [1, 2, 0, 4, 5, 7]),
  (94, [0, 4, 1, 2, 6, 7]),
  (94, [0, 5, 1, 2, 6, 7]),
  (1101, [1, 0, 6, 3, 4, 5]),
  (1101, [1, 3, 7, 0, 4, 5]),
  (1187, [1, 0, 3, 7, 6, 4]),
  (1187, [1, 0, 3, 7, 6, 5]),
  (77, [1, 0, 6, 4, 5, 7]),
  (1101, [2, 0, 6, 3, 4, 5]),
  (1101, [2, 3, 7, 0, 4, 5]),
  (1187, [2, 0, 3, 7, 6, 4]),
  (1187, [2, 0, 3, 7, 6, 5]),
  (77, [2, 0, 6, 4, 5, 7]),
  (12, [0, 3, 7, 6, 4, 5]),
  (222, [1, 2, 3, 4, 5, 6]),
  (3302, [1, 2, 3, 7, 4, 5]),
  (94, [3, 4, 1, 2, 7, 6]),
  (94, [3, 5, 1, 2, 7, 6]),
  (30, [1, 2, 4, 5, 6, 7]),
  (77, [1, 3, 7, 4, 5, 6]),
  (77, [2, 3, 7, 4, 5, 6])
]
theorem tagsOK330_6 : checkFootprintTags host330 6 tags330_6 = true := by decide +kernel
theorem tagLabelsOK330_6 : checkTagLabels models6 tags330_6 = true := by decide +kernel

theorem valueTagged330_0 : bTagged0 host330 tags330_4 tags330_5 tags330_6 = 9497726822246400000000000 := by decide +kernel
theorem valueTagged330_1 : bTagged1 host330 tags330_4 tags330_5 tags330_6 = 0 := by decide +kernel
theorem valueTagged330_2 : bTagged2 host330 tags330_4 tags330_5 tags330_6 = 1346745745152000000000000 := by decide +kernel
theorem valueTagged330_3 : bTagged3 host330 tags330_4 tags330_5 tags330_6 = 3406362207743022247810560 := by decide +kernel
theorem valueTagged330_4 : bTagged4 host330 tags330_4 tags330_5 tags330_6 = 0 := by decide +kernel
theorem valueTagged330_5 : bTagged5 host330 tags330_4 tags330_5 tags330_6 = 0 := by decide +kernel
theorem valueTagged330_6 : bTagged6 host330 tags330_4 tags330_5 tags330_6 = -11578725601749952614950400 := by decide +kernel
theorem valueTagged330_7 : bTagged7 host330 tags330_4 tags330_5 tags330_6 = 2676692283993121111027200 := by decide +kernel
theorem valueTagged330_8 : bTagged8 host330 tags330_4 tags330_5 tags330_6 = 0 := by decide +kernel
theorem valueTagged330_9 : bTagged9 host330 tags330_4 tags330_5 tags330_6 = -22224593658771814063219200 := by decide +kernel
theorem valueTagged330_10 : bTagged10 host330 tags330_4 tags330_5 tags330_6 = -3108917156171773718016000 := by decide +kernel
theorem valueTagged330_11 : bTagged11 host330 tags330_4 tags330_5 tags330_6 = 0 := by decide +kernel
theorem valueTagged330_12 : bTagged12 host330 tags330_4 tags330_5 tags330_6 = 6332762955191310374342400 := by decide +kernel
theorem valueTagged330_13 : bTagged13 host330 tags330_4 tags330_5 tags330_6 = 480506202432000000000000 := by decide +kernel
theorem valueTagged330_14 : bTagged14 host330 tags330_4 tags330_5 tags330_6 = 0 := by decide +kernel
theorem valueTagged330_15 : bTagged15 host330 tags330_4 tags330_5 tags330_6 = 16857620853391092459628800 := by decide +kernel
theorem valueTagged330_16 : bTagged16 host330 tags330_4 tags330_5 tags330_6 = 0 := by decide +kernel
theorem valueTagged330_17 : bTagged17 host330 tags330_4 tags330_5 tags330_6 = -703373188102932465874560 := by decide +kernel
theorem valueTagged330_18 : bTagged18 host330 tags330_4 tags330_5 tags330_6 = -1338811795547536929907200 := by decide +kernel
theorem valueTagged330_19 : bTagged19 host330 tags330_4 tags330_5 tags330_6 = -1702341572776201113621120 := by decide +kernel
end Erdos23Certificate103R1H8Core
