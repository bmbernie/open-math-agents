import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags159_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (30, [0, 6, 1, 2]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [1, 0, 6, 4]),
  (1, [0, 1, 4, 7]),
  (11, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [1, 0, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (3, [2, 0, 6, 3]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (11, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (11, [2, 0, 5, 6]),
  (3, [2, 0, 5, 7]),
  (3, [2, 0, 6, 7]),
  (1, [3, 4, 0, 5]),
  (1, [3, 4, 0, 6]),
  (1, [3, 4, 0, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (13, [1, 6, 2, 3]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (13, [2, 6, 1, 4]),
  (1, [2, 4, 1, 7]),
  (30, [1, 2, 5, 6]),
  (3, [5, 1, 2, 7]),
  (3, [6, 1, 2, 7]),
  (13, [1, 3, 4, 5]),
  (13, [1, 3, 4, 6]),
  (3, [3, 1, 4, 7]),
  (11, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (3, [1, 5, 6, 4]),
  (1, [1, 5, 4, 7]),
  (1, [1, 6, 4, 7]),
  (3, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (13, [2, 4, 3, 6]),
  (3, [4, 2, 3, 7]),
  (3, [2, 5, 6, 3]),
  (1, [2, 5, 3, 7]),
  (1, [2, 6, 3, 7]),
  (11, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (3, [2, 4, 6, 7]),
  (3, [2, 5, 6, 7]),
  (1, [3, 4, 5, 6]),
  (1, [3, 4, 5, 7]),
  (1, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK159_4 : checkFootprintTags host159 4 tags159_4 = true := by decide +kernel
theorem tagLabelsOK159_4 : checkTagLabels models4 tags159_4 = true := by decide +kernel

def tags159_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (94, [1, 2, 0, 6, 3]),
  (13, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (94, [2, 1, 0, 6, 4]),
  (13, [0, 2, 4, 1, 7]),
  (222, [1, 2, 0, 5, 6]),
  (30, [0, 5, 1, 2, 7]),
  (30, [0, 6, 1, 2, 7]),
  (77, [1, 3, 4, 0, 5]),
  (77, [1, 3, 4, 0, 6]),
  (13, [1, 3, 4, 0, 7]),
  (75, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (11, [1, 0, 3, 6, 7]),
  (11, [1, 0, 5, 6, 4]),
  (3, [1, 0, 5, 4, 7]),
  (3, [1, 0, 6, 4, 7]),
  (11, [1, 0, 5, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (77, [2, 4, 3, 0, 6]),
  (13, [2, 4, 3, 0, 7]),
  (11, [2, 0, 5, 6, 3]),
  (3, [2, 0, 5, 3, 7]),
  (3, [2, 0, 6, 3, 7]),
  (75, [2, 0, 4, 5, 6]),
  (11, [2, 0, 4, 5, 7]),
  (11, [2, 0, 4, 6, 7]),
  (11, [2, 0, 5, 6, 7]),
  (1, [3, 4, 0, 5, 6]),
  (1, [3, 4, 0, 5, 7]),
  (1, [3, 4, 0, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
  (236, [1, 2, 4, 3, 5]),
  (236, [1, 2, 4, 3, 6]),
  (13, [3, 4, 2, 1, 7]),
  (94, [1, 2, 5, 6, 3]),
  (13, [1, 5, 2, 3, 7]),
  (13, [1, 6, 2, 3, 7]),
  (94, [2, 1, 5, 6, 4]),
  (13, [2, 5, 1, 4, 7]),
  (13, [2, 6, 1, 4, 7]),
  (30, [1, 2, 5, 6, 7]),
  (77, [1, 3, 4, 5, 6]),
  (13, [1, 3, 4, 5, 7]),
  (13, [1, 3, 4, 6, 7]),
  (11, [1, 3, 5, 6, 7]),
  (3, [1, 5, 6, 4, 7]),
  (77, [2, 4, 3, 5, 6]),
  (13, [2, 4, 3, 5, 7]),
  (13, [2, 4, 3, 6, 7]),
  (3, [2, 5, 6, 3, 7]),
  (11, [2, 4, 5, 6, 7]),
  (1, [3, 4, 5, 6, 7])
]
theorem tagsOK159_5 : checkFootprintTags host159 5 tags159_5 = true := by decide +kernel
theorem tagLabelsOK159_5 : checkTagLabels models5 tags159_5 = true := by decide +kernel

def tags159_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [1, 2, 4, 3, 0, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (1246, [1, 2, 0, 5, 6, 3]),
  (94, [1, 2, 0, 5, 3, 7]),
  (94, [1, 2, 0, 6, 3, 7]),
  (1246, [2, 1, 0, 5, 6, 4]),
  (94, [2, 1, 0, 5, 4, 7]),
  (94, [2, 1, 0, 6, 4, 7]),
  (222, [1, 2, 0, 5, 6, 7]),
  (1101, [1, 3, 4, 0, 5, 6]),
  (77, [1, 3, 4, 0, 5, 7]),
  (77, [1, 3, 4, 0, 6, 7]),
  (75, [1, 0, 3, 5, 6, 7]),
  (11, [1, 0, 5, 6, 4, 7]),
  (1101, [2, 4, 3, 0, 5, 6]),
  (77, [2, 4, 3, 0, 5, 7]),
  (77, [2, 4, 3, 0, 6, 7]),
  (11, [2, 0, 5, 6, 3, 7]),
  (75, [2, 0, 4, 5, 6, 7]),
  (1, [3, 4, 0, 5, 6, 7]),
  (3308, [1, 2, 4, 3, 5, 6]),
  (236, [1, 2, 4, 3, 5, 7]),
  (236, [1, 2, 4, 3, 6, 7]),
  (94, [1, 2, 5, 6, 3, 7]),
  (94, [2, 1, 5, 6, 4, 7]),
  (77, [1, 3, 4, 5, 6, 7]),
  (77, [2, 4, 3, 5, 6, 7])
]
theorem tagsOK159_6 : checkFootprintTags host159 6 tags159_6 = true := by decide +kernel
theorem tagLabelsOK159_6 : checkTagLabels models6 tags159_6 = true := by decide +kernel

theorem valueTagged159_0 : bTagged0 host159 tags159_4 tags159_5 tags159_6 = 1450184173747200000000000 := by decide +kernel
theorem valueTagged159_1 : bTagged1 host159 tags159_4 tags159_5 tags159_6 = -180419690496000000000000 := by decide +kernel
theorem valueTagged159_2 : bTagged2 host159 tags159_4 tags159_5 tags159_6 = 160326765504000000000000 := by decide +kernel
theorem valueTagged159_3 : bTagged3 host159 tags159_4 tags159_5 tags159_6 = 422348312182496660577120 := by decide +kernel
theorem valueTagged159_4 : bTagged4 host159 tags159_4 tags159_5 tags159_6 = 0 := by decide +kernel
theorem valueTagged159_5 : bTagged5 host159 tags159_4 tags159_5 tags159_6 = -396071993607476950771200 := by decide +kernel
theorem valueTagged159_6 : bTagged6 host159 tags159_4 tags159_5 tags159_6 = -4596416872850162895033600 := by decide +kernel
theorem valueTagged159_7 : bTagged7 host159 tags159_4 tags159_5 tags159_6 = -6572431258837177425523200 := by decide +kernel
theorem valueTagged159_8 : bTagged8 host159 tags159_4 tags159_5 tags159_6 = 0 := by decide +kernel
theorem valueTagged159_9 : bTagged9 host159 tags159_4 tags159_5 tags159_6 = 0 := by decide +kernel
theorem valueTagged159_10 : bTagged10 host159 tags159_4 tags159_5 tags159_6 = 14969791778687048914387200 := by decide +kernel
theorem valueTagged159_11 : bTagged11 host159 tags159_4 tags159_5 tags159_6 = 6414944807850566436794880 := by decide +kernel
theorem valueTagged159_12 : bTagged12 host159 tags159_4 tags159_5 tags159_6 = 0 := by decide +kernel
theorem valueTagged159_13 : bTagged13 host159 tags159_4 tags159_5 tags159_6 = -7225811270560372156185600 := by decide +kernel
theorem valueTagged159_14 : bTagged14 host159 tags159_4 tags159_5 tags159_6 = -5880606442522253076686400 := by decide +kernel
theorem valueTagged159_15 : bTagged15 host159 tags159_4 tags159_5 tags159_6 = 0 := by decide +kernel
theorem valueTagged159_16 : bTagged16 host159 tags159_4 tags159_5 tags159_6 = 0 := by decide +kernel
theorem valueTagged159_17 : bTagged17 host159 tags159_4 tags159_5 tags159_6 = -476866095287408996792640 := by decide +kernel
theorem valueTagged159_18 : bTagged18 host159 tags159_4 tags159_5 tags159_6 = 411906400856435183500800 := by decide +kernel
theorem valueTagged159_19 : bTagged19 host159 tags159_4 tags159_5 tags159_6 = 1440820619724941070547200 := by decide +kernel
end Erdos23Certificate103R1H8Core
