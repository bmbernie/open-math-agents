import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags122_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [0, 1, 5, 4]),
  (3, [1, 0, 6, 4]),
  (1, [0, 1, 4, 7]),
  (13, [0, 1, 6, 5]),
  (3, [0, 1, 5, 7]),
  (3, [1, 0, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (1, [0, 2, 3, 6]),
  (1, [0, 2, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (12, [0, 3, 4, 5]),
  (1, [3, 4, 0, 6]),
  (1, [3, 4, 0, 7]),
  (1, [0, 5, 3, 6]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (1, [0, 5, 4, 6]),
  (1, [0, 5, 4, 7]),
  (0, [0, 4, 6, 7]),
  (1, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (3, [1, 3, 6, 2]),
  (1, [1, 3, 2, 7]),
  (1, [2, 4, 1, 5]),
  (12, [1, 2, 4, 6]),
  (1, [2, 4, 1, 7]),
  (1, [1, 6, 2, 5]),
  (0, [1, 2, 5, 7]),
  (1, [1, 6, 2, 7]),
  (3, [3, 1, 4, 5]),
  (13, [1, 3, 4, 6]),
  (3, [3, 1, 4, 7]),
  (3, [1, 3, 6, 5]),
  (1, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (1, [1, 6, 4, 5]),
  (0, [1, 4, 5, 7]),
  (1, [1, 6, 4, 7]),
  (1, [1, 6, 5, 7]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (0, [2, 3, 5, 6]),
  (0, [2, 3, 5, 7]),
  (0, [2, 3, 6, 7]),
  (1, [2, 4, 5, 6]),
  (1, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (1, [3, 4, 5, 6]),
  (1, [3, 4, 5, 7]),
  (1, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK122_4 : checkFootprintTags host122 4 tags122_4 = true := by decide +kernel
theorem tagLabelsOK122_4 : checkTagLabels models4 tags122_4 = true := by decide +kernel

def tags122_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (77, [1, 0, 2, 3, 6]),
  (13, [0, 1, 3, 2, 7]),
  (77, [0, 2, 4, 1, 5]),
  (86, [1, 2, 0, 4, 6]),
  (13, [0, 2, 4, 1, 7]),
  (77, [0, 1, 6, 2, 5]),
  (11, [0, 1, 2, 5, 7]),
  (13, [0, 1, 6, 2, 7]),
  (86, [0, 3, 1, 4, 5]),
  (77, [1, 3, 4, 0, 6]),
  (13, [1, 3, 4, 0, 7]),
  (77, [1, 0, 5, 3, 6]),
  (13, [0, 1, 3, 5, 7]),
  (11, [1, 0, 3, 6, 7]),
  (13, [0, 1, 6, 5, 4]),
  (3, [0, 1, 5, 4, 7]),
  (3, [1, 0, 6, 4, 7]),
  (13, [0, 1, 6, 5, 7]),
  (86, [0, 4, 2, 3, 5]),
  (13, [2, 4, 3, 0, 6]),
  (13, [2, 4, 3, 0, 7]),
  (3, [0, 2, 5, 3, 6]),
  (3, [0, 2, 5, 3, 7]),
  (1, [0, 2, 3, 6, 7]),
  (13, [0, 2, 4, 5, 6]),
  (13, [0, 2, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (3, [0, 2, 5, 6, 7]),
  (12, [0, 3, 4, 5, 6]),
  (12, [0, 3, 4, 5, 7]),
  (1, [3, 4, 0, 6, 7]),
  (1, [0, 5, 3, 6, 7]),
  (1, [0, 5, 4, 6, 7]),
  (13, [3, 4, 2, 1, 5]),
  (86, [1, 4, 3, 2, 6]),
  (13, [3, 4, 2, 1, 7]),
  (3, [1, 3, 6, 2, 5]),
  (1, [1, 3, 2, 5, 7]),
  (3, [1, 3, 6, 2, 7]),
  (12, [1, 2, 4, 6, 5]),
  (1, [2, 4, 1, 5, 7]),
  (12, [1, 2, 4, 6, 7]),
  (1, [1, 6, 2, 5, 7]),
  (13, [1, 3, 4, 6, 5]),
  (3, [3, 1, 4, 5, 7]),
  (13, [1, 3, 4, 6, 7]),
  (3, [1, 3, 6, 5, 7]),
  (1, [1, 6, 4, 5, 7]),
  (3, [4, 2, 3, 5, 6]),
  (3, [4, 2, 3, 5, 7]),
  (3, [4, 2, 3, 6, 7]),
  (0, [2, 3, 5, 6, 7]),
  (1, [2, 4, 5, 6, 7]),
  (1, [3, 4, 5, 6, 7])
]
theorem tagsOK122_5 : checkFootprintTags host122 5 tags122_5 = true := by decide +kernel
theorem tagLabelsOK122_5 : checkTagLabels models5 tags122_5 = true := by decide +kernel

def tags122_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (1260, [1, 2, 4, 3, 0, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (1109, [0, 1, 3, 6, 2, 5]),
  (77, [0, 1, 3, 2, 5, 7]),
  (77, [1, 0, 2, 3, 6, 7]),
  (1187, [0, 1, 2, 4, 6, 5]),
  (77, [0, 2, 4, 1, 5, 7]),
  (86, [1, 2, 0, 4, 6, 7]),
  (77, [0, 1, 6, 2, 5, 7]),
  (1187, [1, 0, 3, 4, 5, 6]),
  (86, [0, 3, 1, 4, 5, 7]),
  (77, [1, 3, 4, 0, 6, 7]),
  (77, [1, 0, 5, 3, 6, 7]),
  (13, [0, 1, 6, 5, 4, 7]),
  (86, [0, 4, 2, 3, 5, 6]),
  (86, [0, 4, 2, 3, 5, 7]),
  (13, [2, 4, 3, 0, 6, 7]),
  (3, [0, 2, 5, 3, 6, 7]),
  (13, [0, 2, 4, 5, 6, 7]),
  (12, [0, 3, 4, 5, 6, 7]),
  (86, [1, 4, 3, 2, 6, 5]),
  (13, [3, 4, 2, 1, 5, 7]),
  (86, [1, 4, 3, 2, 6, 7]),
  (3, [1, 3, 6, 2, 5, 7]),
  (12, [1, 2, 4, 6, 5, 7]),
  (13, [1, 3, 4, 6, 5, 7]),
  (3, [4, 2, 3, 5, 6, 7])
]
theorem tagsOK122_6 : checkFootprintTags host122 6 tags122_6 = true := by decide +kernel
theorem tagLabelsOK122_6 : checkTagLabels models6 tags122_6 = true := by decide +kernel

theorem valueTagged122_0 : bTagged0 host122 tags122_4 tags122_5 tags122_6 = -12112453652889600000000000 := by decide +kernel
theorem valueTagged122_1 : bTagged1 host122 tags122_4 tags122_5 tags122_6 = -2200240128000000000000 := by decide +kernel
theorem valueTagged122_2 : bTagged2 host122 tags122_4 tags122_5 tags122_6 = -354257236224000000000000 := by decide +kernel
theorem valueTagged122_3 : bTagged3 host122 tags122_4 tags122_5 tags122_6 = 0 := by decide +kernel
theorem valueTagged122_4 : bTagged4 host122 tags122_4 tags122_5 tags122_6 = 0 := by decide +kernel
theorem valueTagged122_5 : bTagged5 host122 tags122_4 tags122_5 tags122_6 = 3948695004679254400896000 := by decide +kernel
theorem valueTagged122_6 : bTagged6 host122 tags122_4 tags122_5 tags122_6 = 23826643410185453070316800 := by decide +kernel
theorem valueTagged122_7 : bTagged7 host122 tags122_4 tags122_5 tags122_6 = -8024140765095537723033600 := by decide +kernel
theorem valueTagged122_8 : bTagged8 host122 tags122_4 tags122_5 tags122_6 = -106900531063557454785600 := by decide +kernel
theorem valueTagged122_9 : bTagged9 host122 tags122_4 tags122_5 tags122_6 = -1055644629877594812729600 := by decide +kernel
theorem valueTagged122_10 : bTagged10 host122 tags122_4 tags122_5 tags122_6 = 0 := by decide +kernel
theorem valueTagged122_11 : bTagged11 host122 tags122_4 tags122_5 tags122_6 = -1629594075606629874370560 := by decide +kernel
theorem valueTagged122_12 : bTagged12 host122 tags122_4 tags122_5 tags122_6 = 0 := by decide +kernel
theorem valueTagged122_13 : bTagged13 host122 tags122_4 tags122_5 tags122_6 = 0 := by decide +kernel
theorem valueTagged122_14 : bTagged14 host122 tags122_4 tags122_5 tags122_6 = 0 := by decide +kernel
theorem valueTagged122_15 : bTagged15 host122 tags122_4 tags122_5 tags122_6 = -8007217803667312936214400 := by decide +kernel
theorem valueTagged122_16 : bTagged16 host122 tags122_4 tags122_5 tags122_6 = 0 := by decide +kernel
theorem valueTagged122_17 : bTagged17 host122 tags122_4 tags122_5 tags122_6 = 2024787116579550314167680 := by decide +kernel
theorem valueTagged122_18 : bTagged18 host122 tags122_4 tags122_5 tags122_6 = -387327719552291942074560 := by decide +kernel
theorem valueTagged122_19 : bTagged19 host122 tags122_4 tags122_5 tags122_6 = 1821446479434540603024000 := by decide +kernel
end Erdos23Certificate103R1H8Core
