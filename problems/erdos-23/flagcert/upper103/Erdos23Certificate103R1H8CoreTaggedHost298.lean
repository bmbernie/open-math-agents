import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags298_4 : List (RootTag 8) := [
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
  (3, [0, 1, 5, 7]),
  (3, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (13, [0, 2, 3, 5]),
  (13, [0, 2, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 2, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (11, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (3, [0, 2, 6, 7]),
  (1, [0, 5, 3, 4]),
  (1, [0, 6, 3, 4]),
  (0, [0, 3, 4, 7]),
  (3, [0, 5, 6, 3]),
  (1, [0, 5, 3, 7]),
  (1, [0, 6, 3, 7]),
  (3, [0, 5, 6, 4]),
  (1, [0, 5, 4, 7]),
  (1, [0, 6, 4, 7]),
  (3, [0, 5, 6, 7]),
  (30, [1, 2, 3, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (3, [4, 1, 2, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (3, [1, 3, 4, 5]),
  (3, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (1, [1, 4, 5, 6]),
  (1, [1, 4, 5, 7]),
  (1, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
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
theorem tagsOK298_4 : checkFootprintTags host298 4 tags298_4 = true := by decide +kernel
theorem tagLabelsOK298_4 : checkTagLabels models4 tags298_4 = true := by decide +kernel

def tags298_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [0, 4, 1, 2, 5]),
  (94, [0, 4, 1, 2, 6]),
  (30, [0, 4, 1, 2, 7]),
  (75, [0, 1, 2, 5, 6]),
  (11, [0, 1, 2, 5, 7]),
  (11, [0, 1, 2, 6, 7]),
  (77, [1, 0, 5, 3, 4]),
  (77, [1, 0, 6, 3, 4]),
  (11, [1, 0, 3, 4, 7]),
  (77, [0, 1, 3, 5, 6]),
  (13, [0, 1, 3, 5, 7]),
  (13, [0, 1, 3, 6, 7]),
  (77, [0, 1, 4, 5, 6]),
  (13, [0, 1, 4, 5, 7]),
  (13, [0, 1, 4, 6, 7]),
  (11, [0, 1, 5, 6, 7]),
  (77, [2, 0, 5, 3, 4]),
  (77, [2, 0, 6, 3, 4]),
  (11, [2, 0, 3, 4, 7]),
  (77, [0, 2, 3, 5, 6]),
  (13, [0, 2, 3, 5, 7]),
  (13, [0, 2, 3, 6, 7]),
  (77, [0, 2, 4, 5, 6]),
  (13, [0, 2, 4, 5, 7]),
  (13, [0, 2, 4, 6, 7]),
  (11, [0, 2, 5, 6, 7]),
  (3, [0, 5, 6, 3, 4]),
  (1, [0, 5, 3, 4, 7]),
  (1, [0, 6, 3, 4, 7]),
  (3, [0, 5, 6, 3, 7]),
  (3, [0, 5, 6, 4, 7]),
  (30, [1, 2, 3, 4, 5]),
  (30, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (3, [3, 1, 2, 5, 6]),
  (3, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (3, [4, 1, 2, 5, 6]),
  (3, [4, 1, 2, 5, 7]),
  (3, [4, 1, 2, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (3, [1, 3, 4, 5, 6]),
  (3, [1, 3, 4, 5, 7]),
  (3, [1, 3, 4, 6, 7]),
  (1, [1, 3, 5, 6, 7]),
  (1, [1, 4, 5, 6, 7]),
  (3, [2, 3, 4, 5, 6]),
  (3, [2, 3, 4, 5, 7]),
  (3, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (1, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK298_5 : checkFootprintTags host298 5 tags298_5 = true := by decide +kernel
theorem tagLabelsOK298_5 : checkTagLabels models5 tags298_5 = true := by decide +kernel

def tags298_6 : List (RootTag 8) := [
  (3302, [1, 2, 0, 5, 3, 4]),
  (3302, [1, 2, 0, 6, 3, 4]),
  (222, [1, 2, 0, 3, 4, 7]),
  (1118, [0, 3, 1, 2, 5, 6]),
  (94, [0, 3, 1, 2, 5, 7]),
  (94, [0, 3, 1, 2, 6, 7]),
  (1118, [0, 4, 1, 2, 5, 6]),
  (94, [0, 4, 1, 2, 5, 7]),
  (94, [0, 4, 1, 2, 6, 7]),
  (75, [0, 1, 2, 5, 6, 7]),
  (1109, [0, 1, 3, 4, 5, 6]),
  (77, [1, 0, 5, 3, 4, 7]),
  (77, [1, 0, 6, 3, 4, 7]),
  (77, [0, 1, 3, 5, 6, 7]),
  (77, [0, 1, 4, 5, 6, 7]),
  (1109, [0, 2, 3, 4, 5, 6]),
  (77, [2, 0, 5, 3, 4, 7]),
  (77, [2, 0, 6, 3, 4, 7]),
  (77, [0, 2, 3, 5, 6, 7]),
  (77, [0, 2, 4, 5, 6, 7]),
  (3, [0, 5, 6, 3, 4, 7]),
  (30, [1, 2, 3, 4, 5, 6]),
  (30, [1, 2, 3, 4, 5, 7]),
  (30, [1, 2, 3, 4, 6, 7]),
  (3, [3, 1, 2, 5, 6, 7]),
  (3, [4, 1, 2, 5, 6, 7]),
  (3, [1, 3, 4, 5, 6, 7]),
  (3, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK298_6 : checkFootprintTags host298 6 tags298_6 = true := by decide +kernel
theorem tagLabelsOK298_6 : checkTagLabels models6 tags298_6 = true := by decide +kernel

theorem valueTagged298_0 : bTagged0 host298 tags298_4 tags298_5 tags298_6 = 818729285760000000000000 := by decide +kernel
theorem valueTagged298_1 : bTagged1 host298 tags298_4 tags298_5 tags298_6 = -92410085376000000000000 := by decide +kernel
theorem valueTagged298_2 : bTagged2 host298 tags298_4 tags298_5 tags298_6 = 644276076192000000000000 := by decide +kernel
theorem valueTagged298_3 : bTagged3 host298 tags298_4 tags298_5 tags298_6 = 1848526581043614532462080 := by decide +kernel
theorem valueTagged298_4 : bTagged4 host298 tags298_4 tags298_5 tags298_6 = 0 := by decide +kernel
theorem valueTagged298_5 : bTagged5 host298 tags298_4 tags298_5 tags298_6 = -3983941512562732110259200 := by decide +kernel
theorem valueTagged298_6 : bTagged6 host298 tags298_4 tags298_5 tags298_6 = 11322467122728043427328000 := by decide +kernel
theorem valueTagged298_7 : bTagged7 host298 tags298_4 tags298_5 tags298_6 = -11247136270213470007334400 := by decide +kernel
theorem valueTagged298_8 : bTagged8 host298 tags298_4 tags298_5 tags298_6 = -5797454361675119187206400 := by decide +kernel
theorem valueTagged298_9 : bTagged9 host298 tags298_4 tags298_5 tags298_6 = 0 := by decide +kernel
theorem valueTagged298_10 : bTagged10 host298 tags298_4 tags298_5 tags298_6 = -1117782373593475667347200 := by decide +kernel
theorem valueTagged298_11 : bTagged11 host298 tags298_4 tags298_5 tags298_6 = 0 := by decide +kernel
theorem valueTagged298_12 : bTagged12 host298 tags298_4 tags298_5 tags298_6 = 2351416717491867715449600 := by decide +kernel
theorem valueTagged298_13 : bTagged13 host298 tags298_4 tags298_5 tags298_6 = 0 := by decide +kernel
theorem valueTagged298_14 : bTagged14 host298 tags298_4 tags298_5 tags298_6 = 0 := by decide +kernel
theorem valueTagged298_15 : bTagged15 host298 tags298_4 tags298_5 tags298_6 = 3390892828402758582700800 := by decide +kernel
theorem valueTagged298_16 : bTagged16 host298 tags298_4 tags298_5 tags298_6 = 0 := by decide +kernel
theorem valueTagged298_17 : bTagged17 host298 tags298_4 tags298_5 tags298_6 = 265250060011851868149120 := by decide +kernel
theorem valueTagged298_18 : bTagged18 host298 tags298_4 tags298_5 tags298_6 = -492630932789355750801600 := by decide +kernel
theorem valueTagged298_19 : bTagged19 host298 tags298_4 tags298_5 tags298_6 = 2031572726606032419795840 := by decide +kernel
end Erdos23Certificate103R1H8Core
