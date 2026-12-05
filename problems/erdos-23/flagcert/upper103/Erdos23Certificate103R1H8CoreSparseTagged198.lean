import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags198_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (3, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (3, [1, 0, 3, 4]),
  (3, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (1, [0, 1, 4, 5]),
  (1, [0, 1, 4, 6]),
  (1, [0, 1, 4, 7]),
  (1, [0, 1, 5, 6]),
  (1, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (3, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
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
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (1, [1, 3, 4, 5]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (0, [1, 4, 5, 6]),
  (0, [1, 4, 5, 7]),
  (0, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (1, [2, 3, 4, 5]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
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
theorem tagsOK198_4 : checkFootprintTags host198 4 tags198_4 = true := by decide +kernel
theorem tagLabelsOK198_4 : checkTagLabels models4 tags198_4 = true := by decide +kernel

def tags198_5 : List (RootTag 8) := [
  (30, [0, 3, 1, 2, 4]),
  (30, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (3, [0, 1, 2, 4, 5]),
  (3, [0, 1, 2, 4, 6]),
  (3, [0, 1, 2, 4, 7]),
  (3, [0, 1, 2, 5, 6]),
  (3, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (3, [1, 0, 3, 4, 5]),
  (3, [1, 0, 3, 4, 6]),
  (3, [1, 0, 3, 4, 7]),
  (3, [1, 0, 3, 5, 6]),
  (3, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (1, [0, 1, 4, 5, 6]),
  (1, [0, 1, 4, 5, 7]),
  (1, [0, 1, 4, 6, 7]),
  (1, [0, 1, 5, 6, 7]),
  (3, [2, 0, 3, 4, 5]),
  (3, [2, 0, 3, 4, 6]),
  (3, [2, 0, 3, 4, 7]),
  (3, [2, 0, 3, 5, 6]),
  (3, [2, 0, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (1, [0, 2, 4, 5, 6]),
  (1, [0, 2, 4, 5, 7]),
  (1, [0, 2, 4, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6]),
  (0, [0, 3, 4, 5, 7]),
  (0, [0, 3, 4, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
  (3, [3, 1, 2, 4, 5]),
  (3, [3, 1, 2, 4, 6]),
  (3, [3, 1, 2, 4, 7]),
  (3, [3, 1, 2, 5, 6]),
  (3, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (0, [1, 2, 4, 5, 6]),
  (0, [1, 2, 4, 5, 7]),
  (0, [1, 2, 4, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (1, [1, 3, 4, 5, 6]),
  (1, [1, 3, 4, 5, 7]),
  (1, [1, 3, 4, 6, 7]),
  (1, [1, 3, 5, 6, 7]),
  (0, [1, 4, 5, 6, 7]),
  (1, [2, 3, 4, 5, 6]),
  (1, [2, 3, 4, 5, 7]),
  (1, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (0, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK198_5 : checkFootprintTags host198 5 tags198_5 = true := by decide +kernel
theorem tagLabelsOK198_5 : checkTagLabels models5 tags198_5 = true := by decide +kernel

def tags198_6 : List (RootTag 8) := [
  (30, [0, 3, 1, 2, 4, 5]),
  (30, [0, 3, 1, 2, 4, 6]),
  (30, [0, 3, 1, 2, 4, 7]),
  (30, [0, 3, 1, 2, 5, 6]),
  (30, [0, 3, 1, 2, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (3, [0, 1, 2, 4, 5, 6]),
  (3, [0, 1, 2, 4, 5, 7]),
  (3, [0, 1, 2, 4, 6, 7]),
  (3, [0, 1, 2, 5, 6, 7]),
  (3, [1, 0, 3, 4, 5, 6]),
  (3, [1, 0, 3, 4, 5, 7]),
  (3, [1, 0, 3, 4, 6, 7]),
  (3, [1, 0, 3, 5, 6, 7]),
  (1, [0, 1, 4, 5, 6, 7]),
  (3, [2, 0, 3, 4, 5, 6]),
  (3, [2, 0, 3, 4, 5, 7]),
  (3, [2, 0, 3, 4, 6, 7]),
  (3, [2, 0, 3, 5, 6, 7]),
  (1, [0, 2, 4, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6, 7]),
  (3, [3, 1, 2, 4, 5, 6]),
  (3, [3, 1, 2, 4, 5, 7]),
  (3, [3, 1, 2, 4, 6, 7]),
  (3, [3, 1, 2, 5, 6, 7]),
  (0, [1, 2, 4, 5, 6, 7]),
  (1, [1, 3, 4, 5, 6, 7]),
  (1, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK198_6 : checkFootprintTags host198 6 tags198_6 = true := by decide +kernel
theorem tagLabelsOK198_6 : checkTagLabels models6 tags198_6 = true := by decide +kernel

theorem valueTagged198_0 : bTagged0 host198 tags198_4 tags198_5 tags198_6 = -27713417971507200000000000 := by decide +kernel
theorem valueTagged198_2 : bTagged2 host198 tags198_4 tags198_5 tags198_6 = 0 := by decide +kernel
theorem valueTagged198_3 : bTagged3 host198 tags198_4 tags198_5 tags198_6 = 0 := by decide +kernel
theorem valueTagged198_5 : bTagged5 host198 tags198_4 tags198_5 tags198_6 = -18312085521188839862323200 := by decide +kernel
theorem valueTagged198_6 : bTagged6 host198 tags198_4 tags198_5 tags198_6 = 0 := by decide +kernel
theorem valueTagged198_7 : bTagged7 host198 tags198_4 tags198_5 tags198_6 = 0 := by decide +kernel
theorem valueTagged198_8 : bTagged8 host198 tags198_4 tags198_5 tags198_6 = 0 := by decide +kernel
theorem valueTagged198_9 : bTagged9 host198 tags198_4 tags198_5 tags198_6 = 0 := by decide +kernel
theorem valueTagged198_10 : bTagged10 host198 tags198_4 tags198_5 tags198_6 = 0 := by decide +kernel
theorem valueTagged198_11 : bTagged11 host198 tags198_4 tags198_5 tags198_6 = 0 := by decide +kernel
theorem valueTagged198_12 : bTagged12 host198 tags198_4 tags198_5 tags198_6 = 0 := by decide +kernel
theorem valueTagged198_13 : bTagged13 host198 tags198_4 tags198_5 tags198_6 = 0 := by decide +kernel
theorem valueTagged198_14 : bTagged14 host198 tags198_4 tags198_5 tags198_6 = 16714753116272861181004800 := by decide +kernel
theorem valueTagged198_15 : bTagged15 host198 tags198_4 tags198_5 tags198_6 = 5766768508381837774848000 := by decide +kernel
theorem valueTagged198_16 : bTagged16 host198 tags198_4 tags198_5 tags198_6 = 0 := by decide +kernel
theorem valueTagged198_17 : bTagged17 host198 tags198_4 tags198_5 tags198_6 = -3204692313443058717818880 := by decide +kernel
theorem valueTagged198_18 : bTagged18 host198 tags198_4 tags198_5 tags198_6 = 25013225972782341496166400 := by decide +kernel
theorem valueTagged198_19 : bTagged19 host198 tags198_4 tags198_5 tags198_6 = 0 := by decide +kernel
end Erdos23Certificate103R1H8Core
