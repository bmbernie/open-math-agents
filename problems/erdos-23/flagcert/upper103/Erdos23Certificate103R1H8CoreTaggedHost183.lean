import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags183_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (30, [0, 3, 1, 6]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (12, [0, 4, 7, 1]),
  (13, [0, 1, 5, 6]),
  (13, [1, 5, 7, 0]),
  (13, [0, 6, 7, 1]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (13, [0, 6, 3, 2]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (13, [2, 4, 7, 0]),
  (13, [0, 2, 5, 6]),
  (13, [2, 5, 7, 0]),
  (13, [0, 6, 7, 2]),
  (1, [3, 4, 0, 5]),
  (13, [3, 6, 0, 4]),
  (3, [4, 3, 7, 0]),
  (3, [6, 0, 3, 5]),
  (1, [5, 7, 0, 3]),
  (11, [6, 0, 3, 7]),
  (1, [0, 6, 4, 5]),
  (3, [7, 4, 5, 0]),
  (13, [6, 7, 4, 0]),
  (13, [6, 7, 5, 0]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (3, [3, 1, 6, 2]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (3, [4, 2, 7, 1]),
  (3, [5, 1, 2, 6]),
  (11, [5, 1, 2, 7]),
  (1, [6, 7, 1, 2]),
  (13, [1, 3, 4, 5]),
  (11, [3, 1, 4, 6]),
  (13, [3, 4, 7, 1]),
  (13, [1, 3, 6, 5]),
  (13, [1, 5, 7, 3]),
  (13, [3, 6, 7, 1]),
  (1, [1, 5, 4, 6]),
  (13, [5, 7, 4, 1]),
  (3, [7, 4, 6, 1]),
  (13, [5, 7, 6, 1]),
  (13, [2, 4, 3, 5]),
  (13, [3, 4, 2, 6]),
  (11, [4, 2, 3, 7]),
  (12, [2, 3, 6, 5]),
  (3, [5, 2, 7, 3]),
  (3, [6, 3, 7, 2]),
  (3, [2, 4, 5, 6]),
  (30, [2, 7, 4, 5]),
  (13, [4, 7, 6, 2]),
  (13, [5, 7, 6, 2]),
  (3, [3, 4, 6, 5]),
  (13, [4, 7, 5, 3]),
  (30, [3, 7, 4, 6]),
  (13, [6, 7, 5, 3]),
  (11, [7, 4, 5, 6])
]
theorem tagsOK183_4 : checkFootprintTags host183 4 tags183_4 = true := by decide +kernel
theorem tagLabelsOK183_4 : checkTagLabels models4 tags183_4 = true := by decide +kernel

def tags183_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (94, [0, 3, 1, 6, 2]),
  (13, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (86, [0, 4, 2, 7, 1]),
  (94, [0, 5, 1, 2, 6]),
  (94, [5, 0, 1, 2, 7]),
  (77, [0, 6, 7, 1, 2]),
  (77, [1, 3, 4, 0, 5]),
  (94, [3, 0, 1, 6, 4]),
  (86, [1, 4, 3, 7, 0]),
  (94, [1, 6, 0, 3, 5]),
  (77, [1, 5, 7, 0, 3]),
  (94, [6, 1, 0, 3, 7]),
  (13, [0, 1, 5, 6, 4]),
  (86, [1, 7, 5, 4, 0]),
  (86, [0, 7, 6, 4, 1]),
  (236, [0, 5, 7, 6, 1]),
  (77, [2, 4, 3, 0, 5]),
  (236, [0, 3, 4, 2, 6]),
  (77, [4, 2, 0, 3, 7]),
  (86, [2, 6, 0, 3, 5]),
  (13, [2, 5, 7, 0, 3]),
  (77, [6, 0, 2, 3, 7]),
  (77, [2, 0, 6, 4, 5]),
  (94, [2, 7, 4, 5, 0]),
  (236, [0, 4, 7, 6, 2]),
  (236, [0, 5, 7, 6, 2]),
  (13, [3, 6, 0, 4, 5]),
  (13, [4, 7, 5, 3, 0]),
  (94, [6, 4, 3, 7, 0]),
  (77, [6, 7, 5, 0, 3]),
  (77, [7, 6, 0, 4, 5]),
  (236, [1, 2, 4, 3, 5]),
  (77, [3, 4, 2, 1, 6]),
  (77, [4, 3, 1, 2, 7]),
  (86, [3, 5, 1, 2, 6]),
  (77, [5, 1, 3, 2, 7]),
  (13, [3, 6, 7, 1, 2]),
  (13, [2, 5, 1, 4, 6]),
  (94, [5, 4, 2, 7, 1]),
  (13, [4, 7, 6, 2, 1]),
  (77, [5, 7, 6, 1, 2]),
  (77, [3, 1, 5, 4, 6]),
  (236, [1, 4, 7, 5, 3]),
  (94, [3, 7, 4, 6, 1]),
  (236, [1, 6, 7, 5, 3]),
  (77, [7, 5, 1, 4, 6]),
  (86, [2, 3, 4, 6, 5]),
  (94, [4, 5, 2, 7, 3]),
  (94, [4, 6, 3, 7, 2]),
  (86, [5, 6, 7, 3, 2]),
  (94, [7, 2, 4, 5, 6]),
  (94, [7, 3, 4, 6, 5])
]
theorem tagsOK183_5 : checkFootprintTags host183 5 tags183_5 = true := by decide +kernel
theorem tagLabelsOK183_5 : checkTagLabels models5 tags183_5 = true := by decide +kernel

def tags183_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [0, 3, 4, 2, 1, 6]),
  (1260, [4, 0, 1, 3, 2, 7]),
  (3448, [0, 3, 5, 1, 2, 6]),
  (1197, [1, 5, 2, 0, 7, 3]),
  (1197, [0, 6, 3, 1, 7, 2]),
  (1197, [0, 2, 5, 1, 4, 6]),
  (3448, [2, 1, 7, 5, 4, 0]),
  (1260, [0, 4, 7, 6, 2, 1]),
  (3308, [0, 5, 7, 6, 1, 2]),
  (1197, [1, 3, 6, 0, 4, 5]),
  (1260, [1, 4, 7, 5, 3, 0]),
  (3448, [3, 0, 7, 6, 4, 1]),
  (3308, [1, 6, 7, 5, 0, 3]),
  (1260, [7, 0, 1, 5, 6, 4]),
  (1260, [2, 3, 6, 0, 4, 5]),
  (1197, [2, 4, 7, 5, 3, 0]),
  (3308, [4, 6, 0, 2, 3, 7]),
  (1260, [6, 2, 5, 7, 0, 3]),
  (3308, [2, 7, 6, 0, 4, 5]),
  (1197, [6, 7, 4, 3, 5, 0]),
  (1260, [3, 2, 5, 1, 4, 6]),
  (3308, [4, 5, 1, 3, 2, 7]),
  (1197, [3, 4, 7, 6, 2, 1]),
  (1260, [5, 3, 6, 7, 1, 2]),
  (1197, [5, 7, 4, 2, 6, 1]),
  (3308, [3, 7, 5, 1, 4, 6]),
  (3448, [4, 5, 6, 7, 3, 2])
]
theorem tagsOK183_6 : checkFootprintTags host183 6 tags183_6 = true := by decide +kernel
theorem tagLabelsOK183_6 : checkTagLabels models6 tags183_6 = true := by decide +kernel

theorem valueTagged183_0 : bTagged0 host183 tags183_4 tags183_5 tags183_6 = -3130851430195200000000000 := by decide +kernel
theorem valueTagged183_1 : bTagged1 host183 tags183_4 tags183_5 tags183_6 = 0 := by decide +kernel
theorem valueTagged183_2 : bTagged2 host183 tags183_4 tags183_5 tags183_6 = 0 := by decide +kernel
theorem valueTagged183_3 : bTagged3 host183 tags183_4 tags183_5 tags183_6 = 0 := by decide +kernel
theorem valueTagged183_4 : bTagged4 host183 tags183_4 tags183_5 tags183_6 = 0 := by decide +kernel
theorem valueTagged183_5 : bTagged5 host183 tags183_4 tags183_5 tags183_6 = 0 := by decide +kernel
theorem valueTagged183_6 : bTagged6 host183 tags183_4 tags183_5 tags183_6 = 0 := by decide +kernel
theorem valueTagged183_7 : bTagged7 host183 tags183_4 tags183_5 tags183_6 = 0 := by decide +kernel
theorem valueTagged183_8 : bTagged8 host183 tags183_4 tags183_5 tags183_6 = 0 := by decide +kernel
theorem valueTagged183_9 : bTagged9 host183 tags183_4 tags183_5 tags183_6 = 0 := by decide +kernel
theorem valueTagged183_10 : bTagged10 host183 tags183_4 tags183_5 tags183_6 = 0 := by decide +kernel
theorem valueTagged183_11 : bTagged11 host183 tags183_4 tags183_5 tags183_6 = 26452857230555239787212800 := by decide +kernel
theorem valueTagged183_12 : bTagged12 host183 tags183_4 tags183_5 tags183_6 = 0 := by decide +kernel
theorem valueTagged183_13 : bTagged13 host183 tags183_4 tags183_5 tags183_6 = -38627176155144187703040000 := by decide +kernel
theorem valueTagged183_14 : bTagged14 host183 tags183_4 tags183_5 tags183_6 = 11392677620183732909184000 := by decide +kernel
theorem valueTagged183_15 : bTagged15 host183 tags183_4 tags183_5 tags183_6 = 0 := by decide +kernel
theorem valueTagged183_16 : bTagged16 host183 tags183_4 tags183_5 tags183_6 = 0 := by decide +kernel
theorem valueTagged183_17 : bTagged17 host183 tags183_4 tags183_5 tags183_6 = -3644675694289525524495360 := by decide +kernel
theorem valueTagged183_18 : bTagged18 host183 tags183_4 tags183_5 tags183_6 = 226320023444553485521920 := by decide +kernel
theorem valueTagged183_19 : bTagged19 host183 tags183_4 tags183_5 tags183_6 = 7272790891775467111342080 := by decide +kernel
end Erdos23Certificate103R1H8Core
