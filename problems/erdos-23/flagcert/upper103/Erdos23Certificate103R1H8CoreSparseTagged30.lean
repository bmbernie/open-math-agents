import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags30_4 : List (RootTag 8) := [
  (3, [0, 1, 2, 3]),
  (3, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (1, [0, 1, 3, 4]),
  (1, [0, 1, 3, 5]),
  (1, [0, 1, 3, 6]),
  (1, [0, 1, 3, 7]),
  (1, [0, 1, 4, 5]),
  (1, [0, 1, 4, 6]),
  (1, [0, 1, 4, 7]),
  (1, [0, 1, 5, 6]),
  (1, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (1, [0, 2, 3, 4]),
  (1, [0, 2, 3, 5]),
  (1, [0, 2, 3, 6]),
  (1, [0, 2, 3, 7]),
  (1, [0, 2, 4, 5]),
  (1, [0, 2, 4, 6]),
  (1, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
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
  (0, [1, 2, 3, 4]),
  (0, [1, 2, 3, 5]),
  (0, [1, 2, 3, 6]),
  (0, [1, 2, 3, 7]),
  (0, [1, 2, 4, 5]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (0, [1, 3, 4, 5]),
  (0, [1, 3, 4, 6]),
  (0, [1, 3, 4, 7]),
  (0, [1, 3, 5, 6]),
  (0, [1, 3, 5, 7]),
  (0, [1, 3, 6, 7]),
  (0, [1, 4, 5, 6]),
  (0, [1, 4, 5, 7]),
  (0, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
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
theorem tagsOK30_4 : checkFootprintTags host30 4 tags30_4 = true := by decide +kernel
theorem tagLabelsOK30_4 : checkTagLabels models4 tags30_4 = true := by decide +kernel

def tags30_5 : List (RootTag 8) := [
  (3, [0, 1, 2, 3, 4]),
  (3, [0, 1, 2, 3, 5]),
  (3, [0, 1, 2, 3, 6]),
  (3, [0, 1, 2, 3, 7]),
  (3, [0, 1, 2, 4, 5]),
  (3, [0, 1, 2, 4, 6]),
  (3, [0, 1, 2, 4, 7]),
  (3, [0, 1, 2, 5, 6]),
  (3, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (1, [0, 1, 3, 4, 5]),
  (1, [0, 1, 3, 4, 6]),
  (1, [0, 1, 3, 4, 7]),
  (1, [0, 1, 3, 5, 6]),
  (1, [0, 1, 3, 5, 7]),
  (1, [0, 1, 3, 6, 7]),
  (1, [0, 1, 4, 5, 6]),
  (1, [0, 1, 4, 5, 7]),
  (1, [0, 1, 4, 6, 7]),
  (1, [0, 1, 5, 6, 7]),
  (1, [0, 2, 3, 4, 5]),
  (1, [0, 2, 3, 4, 6]),
  (1, [0, 2, 3, 4, 7]),
  (1, [0, 2, 3, 5, 6]),
  (1, [0, 2, 3, 5, 7]),
  (1, [0, 2, 3, 6, 7]),
  (1, [0, 2, 4, 5, 6]),
  (1, [0, 2, 4, 5, 7]),
  (1, [0, 2, 4, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6]),
  (0, [0, 3, 4, 5, 7]),
  (0, [0, 3, 4, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
  (0, [1, 2, 3, 4, 5]),
  (0, [1, 2, 3, 4, 6]),
  (0, [1, 2, 3, 4, 7]),
  (0, [1, 2, 3, 5, 6]),
  (0, [1, 2, 3, 5, 7]),
  (0, [1, 2, 3, 6, 7]),
  (0, [1, 2, 4, 5, 6]),
  (0, [1, 2, 4, 5, 7]),
  (0, [1, 2, 4, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (0, [1, 3, 4, 5, 6]),
  (0, [1, 3, 4, 5, 7]),
  (0, [1, 3, 4, 6, 7]),
  (0, [1, 3, 5, 6, 7]),
  (0, [1, 4, 5, 6, 7]),
  (0, [2, 3, 4, 5, 6]),
  (0, [2, 3, 4, 5, 7]),
  (0, [2, 3, 4, 6, 7]),
  (0, [2, 3, 5, 6, 7]),
  (0, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK30_5 : checkFootprintTags host30 5 tags30_5 = true := by decide +kernel
theorem tagLabelsOK30_5 : checkTagLabels models5 tags30_5 = true := by decide +kernel

def tags30_6 : List (RootTag 8) := [
  (3, [0, 1, 2, 3, 4, 5]),
  (3, [0, 1, 2, 3, 4, 6]),
  (3, [0, 1, 2, 3, 4, 7]),
  (3, [0, 1, 2, 3, 5, 6]),
  (3, [0, 1, 2, 3, 5, 7]),
  (3, [0, 1, 2, 3, 6, 7]),
  (3, [0, 1, 2, 4, 5, 6]),
  (3, [0, 1, 2, 4, 5, 7]),
  (3, [0, 1, 2, 4, 6, 7]),
  (3, [0, 1, 2, 5, 6, 7]),
  (1, [0, 1, 3, 4, 5, 6]),
  (1, [0, 1, 3, 4, 5, 7]),
  (1, [0, 1, 3, 4, 6, 7]),
  (1, [0, 1, 3, 5, 6, 7]),
  (1, [0, 1, 4, 5, 6, 7]),
  (1, [0, 2, 3, 4, 5, 6]),
  (1, [0, 2, 3, 4, 5, 7]),
  (1, [0, 2, 3, 4, 6, 7]),
  (1, [0, 2, 3, 5, 6, 7]),
  (1, [0, 2, 4, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6, 7]),
  (0, [1, 2, 3, 4, 5, 6]),
  (0, [1, 2, 3, 4, 5, 7]),
  (0, [1, 2, 3, 4, 6, 7]),
  (0, [1, 2, 3, 5, 6, 7]),
  (0, [1, 2, 4, 5, 6, 7]),
  (0, [1, 3, 4, 5, 6, 7]),
  (0, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK30_6 : checkFootprintTags host30 6 tags30_6 = true := by decide +kernel
theorem tagLabelsOK30_6 : checkTagLabels models6 tags30_6 = true := by decide +kernel

theorem valueTagged30_0 : bTagged0 host30 tags30_4 tags30_5 tags30_6 = -34382577745152000000000000 := by decide +kernel
theorem valueTagged30_2 : bTagged2 host30 tags30_4 tags30_5 tags30_6 = 0 := by decide +kernel
theorem valueTagged30_3 : bTagged3 host30 tags30_4 tags30_5 tags30_6 = 0 := by decide +kernel
theorem valueTagged30_5 : bTagged5 host30 tags30_4 tags30_5 tags30_6 = 6879874645083284069184000 := by decide +kernel
theorem valueTagged30_6 : bTagged6 host30 tags30_4 tags30_5 tags30_6 = 0 := by decide +kernel
theorem valueTagged30_7 : bTagged7 host30 tags30_4 tags30_5 tags30_6 = 0 := by decide +kernel
theorem valueTagged30_8 : bTagged8 host30 tags30_4 tags30_5 tags30_6 = 0 := by decide +kernel
theorem valueTagged30_9 : bTagged9 host30 tags30_4 tags30_5 tags30_6 = 0 := by decide +kernel
theorem valueTagged30_10 : bTagged10 host30 tags30_4 tags30_5 tags30_6 = 0 := by decide +kernel
theorem valueTagged30_11 : bTagged11 host30 tags30_4 tags30_5 tags30_6 = 0 := by decide +kernel
theorem valueTagged30_12 : bTagged12 host30 tags30_4 tags30_5 tags30_6 = 0 := by decide +kernel
theorem valueTagged30_13 : bTagged13 host30 tags30_4 tags30_5 tags30_6 = 0 := by decide +kernel
theorem valueTagged30_14 : bTagged14 host30 tags30_4 tags30_5 tags30_6 = -1267591732036533910368000 := by decide +kernel
theorem valueTagged30_15 : bTagged15 host30 tags30_4 tags30_5 tags30_6 = 0 := by decide +kernel
theorem valueTagged30_16 : bTagged16 host30 tags30_4 tags30_5 tags30_6 = 0 := by decide +kernel
theorem valueTagged30_17 : bTagged17 host30 tags30_4 tags30_5 tags30_6 = 235639140694342552780800 := by decide +kernel
theorem valueTagged30_18 : bTagged18 host30 tags30_4 tags30_5 tags30_6 = 5960335047039178824960000 := by decide +kernel
theorem valueTagged30_19 : bTagged19 host30 tags30_4 tags30_5 tags30_6 = 0 := by decide +kernel
end Erdos23Certificate103R1H8Core
