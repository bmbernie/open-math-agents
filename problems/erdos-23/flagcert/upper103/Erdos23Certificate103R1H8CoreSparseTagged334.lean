import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags334_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (30, [0, 5, 1, 2]),
  (13, [0, 1, 6, 2]),
  (13, [0, 2, 7, 1]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (11, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (11, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [1, 0, 6, 7]),
  (11, [2, 0, 3, 4]),
  (11, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (11, [2, 0, 3, 7]),
  (11, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (11, [2, 0, 4, 7]),
  (3, [2, 0, 5, 6]),
  (11, [2, 0, 5, 7]),
  (3, [2, 0, 7, 6]),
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
  (13, [1, 3, 2, 6]),
  (13, [2, 3, 1, 7]),
  (30, [1, 2, 4, 5]),
  (13, [1, 4, 2, 6]),
  (13, [2, 4, 1, 7]),
  (13, [1, 5, 2, 6]),
  (13, [2, 5, 1, 7]),
  (12, [1, 2, 7, 6]),
  (11, [1, 3, 4, 5]),
  (11, [1, 3, 4, 6]),
  (3, [1, 3, 4, 7]),
  (11, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (11, [1, 4, 5, 6]),
  (3, [1, 4, 5, 7]),
  (3, [1, 4, 6, 7]),
  (3, [1, 5, 6, 7]),
  (11, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (11, [2, 3, 4, 7]),
  (3, [2, 3, 5, 6]),
  (11, [2, 3, 5, 7]),
  (3, [2, 3, 7, 6]),
  (3, [2, 4, 5, 6]),
  (11, [2, 4, 5, 7]),
  (3, [2, 4, 7, 6]),
  (3, [2, 5, 7, 6]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK334_4 : checkFootprintTags host334 4 tags334_4 = true := by decide +kernel
theorem tagLabelsOK334_4 : checkTagLabels models4 tags334_4 = true := by decide +kernel

def tags334_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (94, [1, 2, 0, 3, 6]),
  (94, [2, 1, 0, 3, 7]),
  (222, [1, 2, 0, 4, 5]),
  (94, [1, 2, 0, 4, 6]),
  (94, [2, 1, 0, 4, 7]),
  (94, [1, 2, 0, 5, 6]),
  (94, [2, 1, 0, 5, 7]),
  (86, [1, 2, 0, 7, 6]),
  (75, [1, 0, 3, 4, 5]),
  (75, [1, 0, 3, 4, 6]),
  (11, [1, 0, 3, 4, 7]),
  (75, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (11, [1, 0, 3, 6, 7]),
  (75, [1, 0, 4, 5, 6]),
  (11, [1, 0, 4, 5, 7]),
  (11, [1, 0, 4, 6, 7]),
  (11, [1, 0, 5, 6, 7]),
  (75, [2, 0, 3, 4, 5]),
  (11, [2, 0, 3, 4, 6]),
  (75, [2, 0, 3, 4, 7]),
  (11, [2, 0, 3, 5, 6]),
  (75, [2, 0, 3, 5, 7]),
  (11, [2, 0, 3, 7, 6]),
  (11, [2, 0, 4, 5, 6]),
  (75, [2, 0, 4, 5, 7]),
  (11, [2, 0, 4, 7, 6]),
  (11, [2, 0, 5, 7, 6]),
  (0, [0, 3, 4, 5, 6]),
  (0, [0, 3, 4, 5, 7]),
  (0, [0, 3, 4, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
  (222, [1, 2, 3, 4, 5]),
  (94, [1, 2, 3, 4, 6]),
  (94, [2, 1, 3, 4, 7]),
  (94, [1, 2, 3, 5, 6]),
  (94, [2, 1, 3, 5, 7]),
  (86, [1, 2, 3, 7, 6]),
  (94, [1, 2, 4, 5, 6]),
  (94, [2, 1, 4, 5, 7]),
  (86, [1, 2, 4, 7, 6]),
  (86, [1, 2, 5, 7, 6]),
  (75, [1, 3, 4, 5, 6]),
  (11, [1, 3, 4, 5, 7]),
  (11, [1, 3, 4, 6, 7]),
  (11, [1, 3, 5, 6, 7]),
  (11, [1, 4, 5, 6, 7]),
  (11, [2, 3, 4, 5, 6]),
  (75, [2, 3, 4, 5, 7]),
  (11, [2, 3, 4, 7, 6]),
  (11, [2, 3, 5, 7, 6]),
  (11, [2, 4, 5, 7, 6]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK334_5 : checkFootprintTags host334 5 tags334_5 = true := by decide +kernel
theorem tagLabelsOK334_5 : checkTagLabels models5 tags334_5 = true := by decide +kernel

def tags334_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (1246, [1, 2, 0, 3, 4, 6]),
  (1246, [2, 1, 0, 3, 4, 7]),
  (1246, [1, 2, 0, 3, 5, 6]),
  (1246, [2, 1, 0, 3, 5, 7]),
  (1182, [1, 2, 0, 3, 7, 6]),
  (1246, [1, 2, 0, 4, 5, 6]),
  (1246, [2, 1, 0, 4, 5, 7]),
  (1182, [1, 2, 0, 4, 7, 6]),
  (1182, [1, 2, 0, 5, 7, 6]),
  (1099, [1, 0, 3, 4, 5, 6]),
  (75, [1, 0, 3, 4, 5, 7]),
  (75, [1, 0, 3, 4, 6, 7]),
  (75, [1, 0, 3, 5, 6, 7]),
  (75, [1, 0, 4, 5, 6, 7]),
  (75, [2, 0, 3, 4, 5, 6]),
  (1099, [2, 0, 3, 4, 5, 7]),
  (75, [2, 0, 3, 4, 7, 6]),
  (75, [2, 0, 3, 5, 7, 6]),
  (75, [2, 0, 4, 5, 7, 6]),
  (0, [0, 3, 4, 5, 6, 7]),
  (1246, [1, 2, 3, 4, 5, 6]),
  (1246, [2, 1, 3, 4, 5, 7]),
  (1182, [1, 2, 3, 4, 7, 6]),
  (1182, [1, 2, 3, 5, 7, 6]),
  (1182, [1, 2, 4, 5, 7, 6]),
  (75, [1, 3, 4, 5, 6, 7]),
  (75, [2, 3, 4, 5, 7, 6])
]
theorem tagsOK334_6 : checkFootprintTags host334 6 tags334_6 = true := by decide +kernel
theorem tagLabelsOK334_6 : checkTagLabels models6 tags334_6 = true := by decide +kernel

theorem valueTagged334_0 : bTagged0 host334 tags334_4 tags334_5 tags334_6 = -871658396467200000000000 := by decide +kernel
theorem valueTagged334_2 : bTagged2 host334 tags334_4 tags334_5 tags334_6 = -3830028287040000000000000 := by decide +kernel
theorem valueTagged334_3 : bTagged3 host334 tags334_4 tags334_5 tags334_6 = 5776421739415732481243520 := by decide +kernel
theorem valueTagged334_5 : bTagged5 host334 tags334_4 tags334_5 tags334_6 = -1324422128788957357920000 := by decide +kernel
theorem valueTagged334_6 : bTagged6 host334 tags334_4 tags334_5 tags334_6 = 0 := by decide +kernel
theorem valueTagged334_7 : bTagged7 host334 tags334_4 tags334_5 tags334_6 = 0 := by decide +kernel
theorem valueTagged334_8 : bTagged8 host334 tags334_4 tags334_5 tags334_6 = 0 := by decide +kernel
theorem valueTagged334_9 : bTagged9 host334 tags334_4 tags334_5 tags334_6 = 444894875136000000000000 := by decide +kernel
theorem valueTagged334_10 : bTagged10 host334 tags334_4 tags334_5 tags334_6 = 7491312767232000000000000 := by decide +kernel
theorem valueTagged334_11 : bTagged11 host334 tags334_4 tags334_5 tags334_6 = 0 := by decide +kernel
theorem valueTagged334_12 : bTagged12 host334 tags334_4 tags334_5 tags334_6 = 0 := by decide +kernel
theorem valueTagged334_13 : bTagged13 host334 tags334_4 tags334_5 tags334_6 = -4488709213913058140198400 := by decide +kernel
theorem valueTagged334_14 : bTagged14 host334 tags334_4 tags334_5 tags334_6 = 0 := by decide +kernel
theorem valueTagged334_15 : bTagged15 host334 tags334_4 tags334_5 tags334_6 = 0 := by decide +kernel
theorem valueTagged334_16 : bTagged16 host334 tags334_4 tags334_5 tags334_6 = 1112044514342400000000000 := by decide +kernel
theorem valueTagged334_17 : bTagged17 host334 tags334_4 tags334_5 tags334_6 = 0 := by decide +kernel
theorem valueTagged334_18 : bTagged18 host334 tags334_4 tags334_5 tags334_6 = 403751705380103001600 := by decide +kernel
theorem valueTagged334_19 : bTagged19 host334 tags334_4 tags334_5 tags334_6 = -627336812631756893568000 := by decide +kernel
end Erdos23Certificate103R1H8Core
