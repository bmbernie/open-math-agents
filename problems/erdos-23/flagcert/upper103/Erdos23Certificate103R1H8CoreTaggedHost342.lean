import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags342_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (11, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (30, [0, 3, 1, 6]),
  (13, [0, 1, 3, 7]),
  (11, [1, 0, 4, 5]),
  (13, [0, 1, 4, 6]),
  (13, [0, 1, 4, 7]),
  (13, [0, 1, 5, 6]),
  (13, [0, 1, 5, 7]),
  (11, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (11, [2, 0, 3, 5]),
  (30, [0, 3, 2, 6]),
  (13, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (13, [0, 2, 4, 7]),
  (13, [0, 2, 5, 6]),
  (13, [0, 2, 5, 7]),
  (11, [0, 2, 6, 7]),
  (0, [0, 3, 4, 5]),
  (3, [6, 0, 3, 4]),
  (1, [0, 7, 3, 4]),
  (3, [6, 0, 3, 5]),
  (1, [0, 7, 3, 5]),
  (13, [0, 6, 3, 7]),
  (1, [0, 6, 4, 5]),
  (1, [0, 7, 4, 5]),
  (3, [0, 6, 7, 4]),
  (3, [0, 6, 7, 5]),
  (30, [1, 2, 3, 4]),
  (30, [1, 2, 3, 5]),
  (11, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (30, [1, 2, 4, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (11, [1, 3, 4, 5]),
  (13, [1, 3, 6, 4]),
  (3, [1, 3, 4, 7]),
  (13, [1, 3, 6, 5]),
  (3, [1, 3, 5, 7]),
  (3, [3, 1, 6, 7]),
  (3, [1, 4, 5, 6]),
  (3, [1, 4, 5, 7]),
  (1, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (11, [2, 3, 4, 5]),
  (13, [2, 3, 6, 4]),
  (3, [2, 3, 4, 7]),
  (13, [2, 3, 6, 5]),
  (3, [2, 3, 5, 7]),
  (3, [3, 2, 6, 7]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [2, 5, 6, 7]),
  (1, [3, 6, 4, 5]),
  (0, [3, 4, 5, 7]),
  (1, [3, 6, 4, 7]),
  (1, [3, 6, 5, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK342_4 : checkFootprintTags host342 4 tags342_4 = true := by decide +kernel
theorem tagLabelsOK342_4 : checkTagLabels models4 tags342_4 = true := by decide +kernel

def tags342_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (222, [0, 3, 1, 2, 6]),
  (94, [0, 3, 1, 2, 7]),
  (222, [1, 2, 0, 4, 5]),
  (94, [0, 4, 1, 2, 6]),
  (94, [0, 4, 1, 2, 7]),
  (94, [0, 5, 1, 2, 6]),
  (94, [0, 5, 1, 2, 7]),
  (75, [0, 1, 2, 6, 7]),
  (75, [1, 0, 3, 4, 5]),
  (94, [1, 6, 0, 3, 4]),
  (77, [1, 0, 7, 3, 4]),
  (94, [1, 6, 0, 3, 5]),
  (77, [1, 0, 7, 3, 5]),
  (94, [0, 3, 1, 6, 7]),
  (77, [1, 0, 6, 4, 5]),
  (77, [1, 0, 7, 4, 5]),
  (77, [0, 1, 4, 6, 7]),
  (77, [0, 1, 5, 6, 7]),
  (75, [2, 0, 3, 4, 5]),
  (94, [2, 6, 0, 3, 4]),
  (77, [2, 0, 7, 3, 4]),
  (94, [2, 6, 0, 3, 5]),
  (77, [2, 0, 7, 3, 5]),
  (94, [0, 3, 2, 6, 7]),
  (77, [2, 0, 6, 4, 5]),
  (77, [2, 0, 7, 4, 5]),
  (77, [0, 2, 4, 6, 7]),
  (77, [0, 2, 5, 6, 7]),
  (3, [6, 0, 3, 4, 5]),
  (1, [0, 7, 3, 4, 5]),
  (13, [0, 6, 3, 7, 4]),
  (13, [0, 6, 3, 7, 5]),
  (3, [0, 6, 7, 4, 5]),
  (222, [1, 2, 3, 4, 5]),
  (94, [3, 4, 1, 2, 6]),
  (30, [1, 2, 3, 4, 7]),
  (94, [3, 5, 1, 2, 6]),
  (30, [1, 2, 3, 5, 7]),
  (11, [3, 1, 2, 6, 7]),
  (30, [1, 2, 4, 5, 6]),
  (30, [1, 2, 4, 5, 7]),
  (3, [4, 1, 2, 6, 7]),
  (3, [5, 1, 2, 6, 7]),
  (77, [1, 3, 6, 4, 5]),
  (11, [1, 3, 4, 5, 7]),
  (13, [1, 3, 6, 4, 7]),
  (13, [1, 3, 6, 5, 7]),
  (3, [1, 4, 5, 6, 7]),
  (77, [2, 3, 6, 4, 5]),
  (11, [2, 3, 4, 5, 7]),
  (13, [2, 3, 6, 4, 7]),
  (13, [2, 3, 6, 5, 7]),
  (3, [2, 4, 5, 6, 7]),
  (1, [3, 6, 4, 5, 7])
]
theorem tagsOK342_5 : checkFootprintTags host342 5 tags342_5 = true := by decide +kernel
theorem tagLabelsOK342_5 : checkTagLabels models5 tags342_5 = true := by decide +kernel

def tags342_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (3576, [0, 3, 4, 1, 2, 6]),
  (3302, [1, 2, 0, 7, 3, 4]),
  (3576, [0, 3, 5, 1, 2, 6]),
  (3302, [1, 2, 0, 7, 3, 5]),
  (1246, [0, 3, 1, 2, 6, 7]),
  (3302, [1, 2, 0, 6, 4, 5]),
  (3302, [1, 2, 0, 7, 4, 5]),
  (1118, [0, 4, 1, 2, 6, 7]),
  (1118, [0, 5, 1, 2, 6, 7]),
  (1118, [1, 6, 0, 3, 4, 5]),
  (1101, [1, 0, 7, 3, 4, 5]),
  (1197, [0, 1, 3, 6, 4, 7]),
  (1197, [0, 1, 3, 6, 5, 7]),
  (1109, [0, 1, 4, 5, 6, 7]),
  (1118, [2, 6, 0, 3, 4, 5]),
  (1101, [2, 0, 7, 3, 4, 5]),
  (1197, [0, 2, 3, 6, 4, 7]),
  (1197, [0, 2, 3, 6, 5, 7]),
  (1109, [0, 2, 4, 5, 6, 7]),
  (13, [0, 6, 3, 7, 4, 5]),
  (3302, [1, 2, 3, 6, 4, 5]),
  (222, [1, 2, 3, 4, 5, 7]),
  (94, [3, 4, 1, 2, 6, 7]),
  (94, [3, 5, 1, 2, 6, 7]),
  (30, [1, 2, 4, 5, 6, 7]),
  (77, [1, 3, 6, 4, 5, 7]),
  (77, [2, 3, 6, 4, 5, 7])
]
theorem tagsOK342_6 : checkFootprintTags host342 6 tags342_6 = true := by decide +kernel
theorem tagLabelsOK342_6 : checkTagLabels models6 tags342_6 = true := by decide +kernel

theorem valueTagged342_0 : bTagged0 host342 tags342_4 tags342_5 tags342_6 = 9126599239296000000000000 := by decide +kernel
theorem valueTagged342_1 : bTagged1 host342 tags342_4 tags342_5 tags342_6 = 0 := by decide +kernel
theorem valueTagged342_2 : bTagged2 host342 tags342_4 tags342_5 tags342_6 = 1398405676896000000000000 := by decide +kernel
theorem valueTagged342_3 : bTagged3 host342 tags342_4 tags342_5 tags342_6 = 2987461800660720337170240 := by decide +kernel
theorem valueTagged342_4 : bTagged4 host342 tags342_4 tags342_5 tags342_6 = 0 := by decide +kernel
theorem valueTagged342_5 : bTagged5 host342 tags342_4 tags342_5 tags342_6 = 0 := by decide +kernel
theorem valueTagged342_6 : bTagged6 host342 tags342_4 tags342_5 tags342_6 = 19842030947317638083673600 := by decide +kernel
theorem valueTagged342_7 : bTagged7 host342 tags342_4 tags342_5 tags342_6 = -26116304429149332768000 := by decide +kernel
theorem valueTagged342_8 : bTagged8 host342 tags342_4 tags342_5 tags342_6 = -2340247208645535435244800 := by decide +kernel
theorem valueTagged342_9 : bTagged9 host342 tags342_4 tags342_5 tags342_6 = 0 := by decide +kernel
theorem valueTagged342_10 : bTagged10 host342 tags342_4 tags342_5 tags342_6 = -170217189605886859008000 := by decide +kernel
theorem valueTagged342_11 : bTagged11 host342 tags342_4 tags342_5 tags342_6 = -22520262801690795748147200 := by decide +kernel
theorem valueTagged342_12 : bTagged12 host342 tags342_4 tags342_5 tags342_6 = -670702733061684892329600 := by decide +kernel
theorem valueTagged342_13 : bTagged13 host342 tags342_4 tags342_5 tags342_6 = 973242056736000000000000 := by decide +kernel
theorem valueTagged342_14 : bTagged14 host342 tags342_4 tags342_5 tags342_6 = -7999631690234540046796800 := by decide +kernel
theorem valueTagged342_15 : bTagged15 host342 tags342_4 tags342_5 tags342_6 = 4105496857118007947068800 := by decide +kernel
theorem valueTagged342_16 : bTagged16 host342 tags342_4 tags342_5 tags342_6 = 0 := by decide +kernel
theorem valueTagged342_17 : bTagged17 host342 tags342_4 tags342_5 tags342_6 = -1975372729447505554489920 := by decide +kernel
theorem valueTagged342_18 : bTagged18 host342 tags342_4 tags342_5 tags342_6 = -921365496586534929734400 := by decide +kernel
theorem valueTagged342_19 : bTagged19 host342 tags342_4 tags342_5 tags342_6 = -1867601692778579704739520 := by decide +kernel
end Erdos23Certificate103R1H8Core
