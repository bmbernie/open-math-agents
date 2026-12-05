import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags345_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (30, [0, 3, 1, 6]),
  (3, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (13, [0, 1, 4, 6]),
  (13, [1, 4, 7, 0]),
  (13, [0, 1, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (11, [2, 0, 3, 5]),
  (30, [0, 3, 2, 6]),
  (3, [2, 0, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (13, [2, 4, 7, 0]),
  (13, [0, 2, 5, 6]),
  (3, [2, 0, 5, 7]),
  (3, [0, 2, 6, 7]),
  (0, [0, 3, 4, 5]),
  (3, [6, 0, 3, 4]),
  (1, [4, 7, 0, 3]),
  (3, [6, 0, 3, 5]),
  (0, [0, 3, 5, 7]),
  (3, [6, 0, 3, 7]),
  (1, [0, 6, 4, 5]),
  (1, [4, 7, 0, 5]),
  (12, [0, 4, 7, 6]),
  (1, [0, 6, 5, 7]),
  (30, [1, 2, 3, 4]),
  (30, [1, 2, 3, 5]),
  (11, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (30, [1, 2, 4, 5]),
  (3, [4, 1, 2, 6]),
  (11, [4, 1, 2, 7]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (11, [1, 3, 4, 5]),
  (13, [1, 3, 6, 4]),
  (13, [1, 4, 7, 3]),
  (13, [1, 3, 6, 5]),
  (3, [1, 3, 5, 7]),
  (3, [3, 1, 6, 7]),
  (3, [1, 4, 5, 6]),
  (13, [1, 4, 7, 5]),
  (3, [4, 1, 7, 6]),
  (1, [1, 5, 6, 7]),
  (11, [2, 3, 4, 5]),
  (13, [2, 3, 6, 4]),
  (13, [2, 4, 7, 3]),
  (13, [2, 3, 6, 5]),
  (3, [2, 3, 5, 7]),
  (3, [3, 2, 6, 7]),
  (3, [2, 4, 5, 6]),
  (13, [2, 4, 7, 5]),
  (3, [4, 2, 7, 6]),
  (1, [2, 5, 6, 7]),
  (1, [3, 6, 4, 5]),
  (1, [4, 7, 3, 5]),
  (12, [3, 4, 7, 6]),
  (1, [3, 6, 5, 7]),
  (1, [4, 7, 5, 6])
]
theorem tagsOK345_4 : checkFootprintTags host345 4 tags345_4 = true := by decide +kernel
theorem tagLabelsOK345_4 : checkTagLabels models4 tags345_4 = true := by decide +kernel

def tags345_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (222, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (222, [1, 2, 0, 4, 5]),
  (94, [0, 4, 1, 2, 6]),
  (94, [4, 0, 1, 2, 7]),
  (94, [0, 5, 1, 2, 6]),
  (30, [0, 5, 1, 2, 7]),
  (11, [0, 1, 2, 6, 7]),
  (75, [1, 0, 3, 4, 5]),
  (94, [1, 6, 0, 3, 4]),
  (77, [1, 4, 7, 0, 3]),
  (94, [1, 6, 0, 3, 5]),
  (11, [1, 0, 3, 5, 7]),
  (30, [0, 3, 1, 6, 7]),
  (77, [1, 0, 6, 4, 5]),
  (77, [1, 4, 7, 0, 5]),
  (86, [0, 4, 1, 7, 6]),
  (13, [0, 1, 5, 6, 7]),
  (75, [2, 0, 3, 4, 5]),
  (94, [2, 6, 0, 3, 4]),
  (77, [2, 4, 7, 0, 3]),
  (94, [2, 6, 0, 3, 5]),
  (11, [2, 0, 3, 5, 7]),
  (30, [0, 3, 2, 6, 7]),
  (77, [2, 0, 6, 4, 5]),
  (77, [2, 4, 7, 0, 5]),
  (86, [0, 4, 2, 7, 6]),
  (13, [0, 2, 5, 6, 7]),
  (3, [6, 0, 3, 4, 5]),
  (1, [4, 7, 0, 3, 5]),
  (76, [6, 4, 7, 0, 3]),
  (3, [6, 0, 3, 5, 7]),
  (12, [0, 4, 7, 6, 5]),
  (222, [1, 2, 3, 4, 5]),
  (94, [3, 4, 1, 2, 6]),
  (94, [4, 3, 1, 2, 7]),
  (94, [3, 5, 1, 2, 6]),
  (30, [1, 2, 3, 5, 7]),
  (11, [3, 1, 2, 6, 7]),
  (30, [1, 2, 4, 5, 6]),
  (94, [4, 5, 1, 2, 7]),
  (11, [4, 1, 2, 7, 6]),
  (3, [5, 1, 2, 6, 7]),
  (77, [1, 3, 6, 4, 5]),
  (77, [1, 4, 7, 3, 5]),
  (86, [3, 4, 1, 7, 6]),
  (13, [1, 3, 6, 5, 7]),
  (13, [1, 4, 7, 5, 6]),
  (77, [2, 3, 6, 4, 5]),
  (77, [2, 4, 7, 3, 5]),
  (86, [3, 4, 2, 7, 6]),
  (13, [2, 3, 6, 5, 7]),
  (13, [2, 4, 7, 5, 6]),
  (12, [3, 4, 7, 6, 5])
]
theorem tagsOK345_5 : checkFootprintTags host345 5 tags345_5 = true := by decide +kernel
theorem tagLabelsOK345_5 : checkTagLabels models5 tags345_5 = true := by decide +kernel

def tags345_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (3576, [0, 3, 4, 1, 2, 6]),
  (3302, [1, 2, 4, 7, 0, 3]),
  (3576, [0, 3, 5, 1, 2, 6]),
  (222, [1, 2, 0, 3, 5, 7]),
  (222, [0, 3, 1, 2, 6, 7]),
  (3302, [1, 2, 0, 6, 4, 5]),
  (3302, [1, 2, 4, 7, 0, 5]),
  (1182, [0, 4, 1, 2, 7, 6]),
  (94, [0, 5, 1, 2, 6, 7]),
  (1118, [1, 6, 0, 3, 4, 5]),
  (1101, [1, 4, 7, 0, 3, 5]),
  (3298, [1, 6, 4, 7, 0, 3]),
  (94, [1, 6, 0, 3, 5, 7]),
  (1187, [1, 0, 4, 7, 6, 5]),
  (1118, [2, 6, 0, 3, 4, 5]),
  (1101, [2, 4, 7, 0, 3, 5]),
  (3298, [2, 6, 4, 7, 0, 3]),
  (94, [2, 6, 0, 3, 5, 7]),
  (1187, [2, 0, 4, 7, 6, 5]),
  (76, [6, 4, 7, 0, 3, 5]),
  (3302, [1, 2, 3, 6, 4, 5]),
  (3302, [1, 2, 4, 7, 3, 5]),
  (1182, [3, 4, 1, 2, 7, 6]),
  (94, [3, 5, 1, 2, 6, 7]),
  (94, [4, 5, 1, 2, 7, 6]),
  (1187, [1, 3, 4, 7, 6, 5]),
  (1187, [2, 3, 4, 7, 6, 5])
]
theorem tagsOK345_6 : checkFootprintTags host345 6 tags345_6 = true := by decide +kernel
theorem tagLabelsOK345_6 : checkTagLabels models6 tags345_6 = true := by decide +kernel

theorem valueTagged345_0 : bTagged0 host345 tags345_4 tags345_5 tags345_6 = 8540583690470400000000000 := by decide +kernel
theorem valueTagged345_1 : bTagged1 host345 tags345_4 tags345_5 tags345_6 = 0 := by decide +kernel
theorem valueTagged345_2 : bTagged2 host345 tags345_4 tags345_5 tags345_6 = 933176289792000000000000 := by decide +kernel
theorem valueTagged345_3 : bTagged3 host345 tags345_4 tags345_5 tags345_6 = 1746988694986473557430240 := by decide +kernel
theorem valueTagged345_4 : bTagged4 host345 tags345_4 tags345_5 tags345_6 = 0 := by decide +kernel
theorem valueTagged345_5 : bTagged5 host345 tags345_4 tags345_5 tags345_6 = 0 := by decide +kernel
theorem valueTagged345_6 : bTagged6 host345 tags345_4 tags345_5 tags345_6 = 9354967963050853509004800 := by decide +kernel
theorem valueTagged345_7 : bTagged7 host345 tags345_4 tags345_5 tags345_6 = 11968625454312443569632000 := by decide +kernel
theorem valueTagged345_8 : bTagged8 host345 tags345_4 tags345_5 tags345_6 = 124138209177278565811200 := by decide +kernel
theorem valueTagged345_9 : bTagged9 host345 tags345_4 tags345_5 tags345_6 = -21129716953345923311097600 := by decide +kernel
theorem valueTagged345_10 : bTagged10 host345 tags345_4 tags345_5 tags345_6 = -2801625019377562154908800 := by decide +kernel
theorem valueTagged345_11 : bTagged11 host345 tags345_4 tags345_5 tags345_6 = 0 := by decide +kernel
theorem valueTagged345_12 : bTagged12 host345 tags345_4 tags345_5 tags345_6 = -4894125823528565901840000 := by decide +kernel
theorem valueTagged345_13 : bTagged13 host345 tags345_4 tags345_5 tags345_6 = -212070183552000000000000 := by decide +kernel
theorem valueTagged345_14 : bTagged14 host345 tags345_4 tags345_5 tags345_6 = -3532151192996724701788800 := by decide +kernel
theorem valueTagged345_15 : bTagged15 host345 tags345_4 tags345_5 tags345_6 = 0 := by decide +kernel
theorem valueTagged345_16 : bTagged16 host345 tags345_4 tags345_5 tags345_6 = 0 := by decide +kernel
theorem valueTagged345_17 : bTagged17 host345 tags345_4 tags345_5 tags345_6 = -1126294001774890872320640 := by decide +kernel
theorem valueTagged345_18 : bTagged18 host345 tags345_4 tags345_5 tags345_6 = 1555688081989435669290240 := by decide +kernel
theorem valueTagged345_19 : bTagged19 host345 tags345_4 tags345_5 tags345_6 = -586479051245495265568320 := by decide +kernel
end Erdos23Certificate103R1H8Core
