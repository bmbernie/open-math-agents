import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags325_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (30, [0, 5, 1, 2]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (3, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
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
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (30, [1, 2, 4, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (11, [1, 3, 4, 5]),
  (3, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (3, [1, 4, 5, 6]),
  (3, [1, 4, 5, 7]),
  (1, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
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
theorem tagsOK325_4 : checkFootprintTags host325 4 tags325_4 = true := by decide +kernel
theorem tagLabelsOK325_4 : checkTagLabels models4 tags325_4 = true := by decide +kernel

def tags325_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (222, [1, 2, 0, 4, 5]),
  (30, [0, 4, 1, 2, 6]),
  (30, [0, 4, 1, 2, 7]),
  (30, [0, 5, 1, 2, 6]),
  (30, [0, 5, 1, 2, 7]),
  (3, [0, 1, 2, 6, 7]),
  (75, [1, 0, 3, 4, 5]),
  (11, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (11, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (11, [1, 0, 4, 5, 6]),
  (11, [1, 0, 4, 5, 7]),
  (3, [1, 0, 4, 6, 7]),
  (3, [1, 0, 5, 6, 7]),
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
  (30, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (30, [1, 2, 3, 5, 6]),
  (30, [1, 2, 3, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (30, [1, 2, 4, 5, 6]),
  (30, [1, 2, 4, 5, 7]),
  (3, [4, 1, 2, 6, 7]),
  (3, [5, 1, 2, 6, 7]),
  (11, [1, 3, 4, 5, 6]),
  (11, [1, 3, 4, 5, 7]),
  (3, [1, 3, 4, 6, 7]),
  (3, [1, 3, 5, 6, 7]),
  (3, [1, 4, 5, 6, 7]),
  (11, [2, 3, 4, 5, 6]),
  (11, [2, 3, 4, 5, 7]),
  (3, [2, 3, 4, 6, 7]),
  (3, [2, 3, 5, 6, 7]),
  (3, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK325_5 : checkFootprintTags host325 5 tags325_5 = true := by decide +kernel
theorem tagLabelsOK325_5 : checkTagLabels models5 tags325_5 = true := by decide +kernel

def tags325_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (222, [1, 2, 0, 3, 4, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (222, [1, 2, 0, 3, 5, 6]),
  (222, [1, 2, 0, 3, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (222, [1, 2, 0, 4, 5, 6]),
  (222, [1, 2, 0, 4, 5, 7]),
  (30, [0, 4, 1, 2, 6, 7]),
  (30, [0, 5, 1, 2, 6, 7]),
  (75, [1, 0, 3, 4, 5, 6]),
  (75, [1, 0, 3, 4, 5, 7]),
  (11, [1, 0, 3, 4, 6, 7]),
  (11, [1, 0, 3, 5, 6, 7]),
  (11, [1, 0, 4, 5, 6, 7]),
  (75, [2, 0, 3, 4, 5, 6]),
  (75, [2, 0, 3, 4, 5, 7]),
  (11, [2, 0, 3, 4, 6, 7]),
  (11, [2, 0, 3, 5, 6, 7]),
  (11, [2, 0, 4, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6, 7]),
  (222, [1, 2, 3, 4, 5, 6]),
  (222, [1, 2, 3, 4, 5, 7]),
  (30, [1, 2, 3, 4, 6, 7]),
  (30, [1, 2, 3, 5, 6, 7]),
  (30, [1, 2, 4, 5, 6, 7]),
  (11, [1, 3, 4, 5, 6, 7]),
  (11, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK325_6 : checkFootprintTags host325 6 tags325_6 = true := by decide +kernel
theorem tagLabelsOK325_6 : checkTagLabels models6 tags325_6 = true := by decide +kernel

theorem valueTagged325_0 : bTagged0 host325 tags325_4 tags325_5 tags325_6 = 2724902468812800000000000 := by decide +kernel
theorem valueTagged325_2 : bTagged2 host325 tags325_4 tags325_5 tags325_6 = 1288552152384000000000000 := by decide +kernel
theorem valueTagged325_3 : bTagged3 host325 tags325_4 tags325_5 tags325_6 = 6848187102282188789445120 := by decide +kernel
theorem valueTagged325_5 : bTagged5 host325 tags325_4 tags325_5 tags325_6 = -21552048084286121652979200 := by decide +kernel
theorem valueTagged325_6 : bTagged6 host325 tags325_4 tags325_5 tags325_6 = 0 := by decide +kernel
theorem valueTagged325_7 : bTagged7 host325 tags325_4 tags325_5 tags325_6 = 0 := by decide +kernel
theorem valueTagged325_8 : bTagged8 host325 tags325_4 tags325_5 tags325_6 = 0 := by decide +kernel
theorem valueTagged325_9 : bTagged9 host325 tags325_4 tags325_5 tags325_6 = 0 := by decide +kernel
theorem valueTagged325_10 : bTagged10 host325 tags325_4 tags325_5 tags325_6 = -28058107925227944863923200 := by decide +kernel
theorem valueTagged325_11 : bTagged11 host325 tags325_4 tags325_5 tags325_6 = 0 := by decide +kernel
theorem valueTagged325_12 : bTagged12 host325 tags325_4 tags325_5 tags325_6 = 0 := by decide +kernel
theorem valueTagged325_13 : bTagged13 host325 tags325_4 tags325_5 tags325_6 = 1865658974400000000000000 := by decide +kernel
theorem valueTagged325_14 : bTagged14 host325 tags325_4 tags325_5 tags325_6 = 0 := by decide +kernel
theorem valueTagged325_15 : bTagged15 host325 tags325_4 tags325_5 tags325_6 = 22591128951781895261836800 := by decide +kernel
theorem valueTagged325_16 : bTagged16 host325 tags325_4 tags325_5 tags325_6 = 0 := by decide +kernel
theorem valueTagged325_17 : bTagged17 host325 tags325_4 tags325_5 tags325_6 = 0 := by decide +kernel
theorem valueTagged325_18 : bTagged18 host325 tags325_4 tags325_5 tags325_6 = 8798391074539349093088000 := by decide +kernel
theorem valueTagged325_19 : bTagged19 host325 tags325_4 tags325_5 tags325_6 = 7884652634947683453096960 := by decide +kernel
end Erdos23Certificate103R1H8Core
