import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags338_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (30, [0, 5, 1, 2]),
  (30, [0, 6, 1, 2]),
  (13, [0, 1, 7, 2]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (11, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (11, [1, 0, 4, 6]),
  (11, [1, 0, 4, 7]),
  (11, [1, 0, 5, 6]),
  (11, [1, 0, 5, 7]),
  (11, [1, 0, 6, 7]),
  (11, [2, 0, 3, 4]),
  (11, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (11, [2, 0, 4, 5]),
  (11, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (11, [2, 0, 5, 6]),
  (3, [2, 0, 5, 7]),
  (3, [2, 0, 6, 7]),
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
  (30, [1, 2, 3, 6]),
  (13, [1, 3, 2, 7]),
  (30, [1, 2, 4, 5]),
  (30, [1, 2, 4, 6]),
  (13, [1, 4, 2, 7]),
  (30, [1, 2, 5, 6]),
  (13, [1, 5, 2, 7]),
  (13, [1, 6, 2, 7]),
  (11, [1, 3, 4, 5]),
  (11, [1, 3, 4, 6]),
  (11, [1, 3, 4, 7]),
  (11, [1, 3, 5, 6]),
  (11, [1, 3, 5, 7]),
  (11, [1, 3, 6, 7]),
  (11, [1, 4, 5, 6]),
  (11, [1, 4, 5, 7]),
  (11, [1, 4, 6, 7]),
  (11, [1, 5, 6, 7]),
  (11, [2, 3, 4, 5]),
  (11, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (11, [2, 3, 5, 6]),
  (3, [2, 3, 5, 7]),
  (3, [2, 3, 6, 7]),
  (11, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (3, [2, 4, 6, 7]),
  (3, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK338_4 : checkFootprintTags host338 4 tags338_4 = true := by decide +kernel
theorem tagLabelsOK338_4 : checkTagLabels models4 tags338_4 = true := by decide +kernel

def tags338_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (222, [1, 2, 0, 3, 6]),
  (94, [1, 2, 0, 3, 7]),
  (222, [1, 2, 0, 4, 5]),
  (222, [1, 2, 0, 4, 6]),
  (94, [1, 2, 0, 4, 7]),
  (222, [1, 2, 0, 5, 6]),
  (94, [1, 2, 0, 5, 7]),
  (94, [1, 2, 0, 6, 7]),
  (75, [1, 0, 3, 4, 5]),
  (75, [1, 0, 3, 4, 6]),
  (75, [1, 0, 3, 4, 7]),
  (75, [1, 0, 3, 5, 6]),
  (75, [1, 0, 3, 5, 7]),
  (75, [1, 0, 3, 6, 7]),
  (75, [1, 0, 4, 5, 6]),
  (75, [1, 0, 4, 5, 7]),
  (75, [1, 0, 4, 6, 7]),
  (75, [1, 0, 5, 6, 7]),
  (75, [2, 0, 3, 4, 5]),
  (75, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (75, [2, 0, 3, 5, 6]),
  (11, [2, 0, 3, 5, 7]),
  (11, [2, 0, 3, 6, 7]),
  (75, [2, 0, 4, 5, 6]),
  (11, [2, 0, 4, 5, 7]),
  (11, [2, 0, 4, 6, 7]),
  (11, [2, 0, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6]),
  (0, [0, 3, 4, 5, 7]),
  (0, [0, 3, 4, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
  (222, [1, 2, 3, 4, 5]),
  (222, [1, 2, 3, 4, 6]),
  (94, [1, 2, 3, 4, 7]),
  (222, [1, 2, 3, 5, 6]),
  (94, [1, 2, 3, 5, 7]),
  (94, [1, 2, 3, 6, 7]),
  (222, [1, 2, 4, 5, 6]),
  (94, [1, 2, 4, 5, 7]),
  (94, [1, 2, 4, 6, 7]),
  (94, [1, 2, 5, 6, 7]),
  (75, [1, 3, 4, 5, 6]),
  (75, [1, 3, 4, 5, 7]),
  (75, [1, 3, 4, 6, 7]),
  (75, [1, 3, 5, 6, 7]),
  (75, [1, 4, 5, 6, 7]),
  (75, [2, 3, 4, 5, 6]),
  (11, [2, 3, 4, 5, 7]),
  (11, [2, 3, 4, 6, 7]),
  (11, [2, 3, 5, 6, 7]),
  (11, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK338_5 : checkFootprintTags host338 5 tags338_5 = true := by decide +kernel
theorem tagLabelsOK338_5 : checkTagLabels models5 tags338_5 = true := by decide +kernel

def tags338_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (3294, [1, 2, 0, 3, 4, 6]),
  (1246, [1, 2, 0, 3, 4, 7]),
  (3294, [1, 2, 0, 3, 5, 6]),
  (1246, [1, 2, 0, 3, 5, 7]),
  (1246, [1, 2, 0, 3, 6, 7]),
  (3294, [1, 2, 0, 4, 5, 6]),
  (1246, [1, 2, 0, 4, 5, 7]),
  (1246, [1, 2, 0, 4, 6, 7]),
  (1246, [1, 2, 0, 5, 6, 7]),
  (1099, [1, 0, 3, 4, 5, 6]),
  (1099, [1, 0, 3, 4, 5, 7]),
  (1099, [1, 0, 3, 4, 6, 7]),
  (1099, [1, 0, 3, 5, 6, 7]),
  (1099, [1, 0, 4, 5, 6, 7]),
  (1099, [2, 0, 3, 4, 5, 6]),
  (75, [2, 0, 3, 4, 5, 7]),
  (75, [2, 0, 3, 4, 6, 7]),
  (75, [2, 0, 3, 5, 6, 7]),
  (75, [2, 0, 4, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6, 7]),
  (3294, [1, 2, 3, 4, 5, 6]),
  (1246, [1, 2, 3, 4, 5, 7]),
  (1246, [1, 2, 3, 4, 6, 7]),
  (1246, [1, 2, 3, 5, 6, 7]),
  (1246, [1, 2, 4, 5, 6, 7]),
  (1099, [1, 3, 4, 5, 6, 7]),
  (75, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK338_6 : checkFootprintTags host338 6 tags338_6 = true := by decide +kernel
theorem tagLabelsOK338_6 : checkTagLabels models6 tags338_6 = true := by decide +kernel

theorem valueTagged338_0 : bTagged0 host338 tags338_4 tags338_5 tags338_6 = -2665689615360000000000000 := by decide +kernel
theorem valueTagged338_2 : bTagged2 host338 tags338_4 tags338_5 tags338_6 = -8342929834560000000000000 := by decide +kernel
theorem valueTagged338_3 : bTagged3 host338 tags338_4 tags338_5 tags338_6 = 13279708686059591627140800 := by decide +kernel
theorem valueTagged338_5 : bTagged5 host338 tags338_4 tags338_5 tags338_6 = -4844065318331054729328000 := by decide +kernel
theorem valueTagged338_6 : bTagged6 host338 tags338_4 tags338_5 tags338_6 = 0 := by decide +kernel
theorem valueTagged338_7 : bTagged7 host338 tags338_4 tags338_5 tags338_6 = 0 := by decide +kernel
theorem valueTagged338_8 : bTagged8 host338 tags338_4 tags338_5 tags338_6 = 0 := by decide +kernel
theorem valueTagged338_9 : bTagged9 host338 tags338_4 tags338_5 tags338_6 = 0 := by decide +kernel
theorem valueTagged338_10 : bTagged10 host338 tags338_4 tags338_5 tags338_6 = 11129529035520000000000000 := by decide +kernel
theorem valueTagged338_11 : bTagged11 host338 tags338_4 tags338_5 tags338_6 = 0 := by decide +kernel
theorem valueTagged338_12 : bTagged12 host338 tags338_4 tags338_5 tags338_6 = 0 := by decide +kernel
theorem valueTagged338_13 : bTagged13 host338 tags338_4 tags338_5 tags338_6 = 1452257985076626197088000 := by decide +kernel
theorem valueTagged338_14 : bTagged14 host338 tags338_4 tags338_5 tags338_6 = 0 := by decide +kernel
theorem valueTagged338_15 : bTagged15 host338 tags338_4 tags338_5 tags338_6 = 0 := by decide +kernel
theorem valueTagged338_16 : bTagged16 host338 tags338_4 tags338_5 tags338_6 = -5017413649248000000000000 := by decide +kernel
theorem valueTagged338_17 : bTagged17 host338 tags338_4 tags338_5 tags338_6 = 0 := by decide +kernel
theorem valueTagged338_18 : bTagged18 host338 tags338_4 tags338_5 tags338_6 = 0 := by decide +kernel
theorem valueTagged338_19 : bTagged19 host338 tags338_4 tags338_5 tags338_6 = -662503633065314622451200 := by decide +kernel
end Erdos23Certificate103R1H8Core
