import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags286_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (30, [0, 6, 1, 2]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (13, [1, 3, 7, 0]),
  (30, [0, 5, 1, 4]),
  (13, [0, 1, 6, 4]),
  (3, [0, 1, 4, 7]),
  (11, [1, 0, 5, 6]),
  (13, [1, 5, 7, 0]),
  (3, [1, 0, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (13, [2, 3, 7, 0]),
  (13, [0, 4, 5, 2]),
  (13, [0, 2, 6, 4]),
  (3, [0, 2, 4, 7]),
  (3, [2, 0, 6, 5]),
  (12, [0, 5, 7, 2]),
  (3, [2, 0, 6, 7]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (12, [0, 3, 7, 4]),
  (0, [0, 3, 5, 6]),
  (3, [7, 3, 5, 0]),
  (1, [3, 7, 0, 6]),
  (3, [4, 0, 5, 6]),
  (13, [4, 5, 7, 0]),
  (1, [0, 4, 6, 7]),
  (1, [5, 7, 0, 6]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (30, [1, 2, 3, 6]),
  (11, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (3, [6, 1, 2, 4]),
  (0, [1, 2, 4, 7]),
  (13, [1, 6, 2, 5]),
  (3, [5, 1, 7, 2]),
  (3, [6, 1, 2, 7]),
  (13, [1, 5, 4, 3]),
  (3, [1, 3, 6, 4]),
  (3, [3, 1, 7, 4]),
  (11, [1, 3, 5, 6]),
  (30, [1, 7, 3, 5]),
  (13, [1, 3, 7, 6]),
  (13, [1, 5, 4, 6]),
  (11, [5, 1, 4, 7]),
  (1, [1, 6, 4, 7]),
  (13, [1, 5, 7, 6]),
  (12, [2, 4, 5, 3]),
  (3, [2, 3, 6, 4]),
  (3, [3, 2, 7, 4]),
  (3, [2, 3, 6, 5]),
  (13, [3, 7, 5, 2]),
  (13, [2, 3, 7, 6]),
  (12, [2, 4, 5, 6]),
  (3, [5, 4, 7, 2]),
  (1, [2, 6, 4, 7]),
  (12, [2, 5, 7, 6]),
  (1, [4, 5, 3, 6]),
  (13, [5, 7, 3, 4]),
  (1, [3, 7, 4, 6]),
  (3, [7, 3, 5, 6]),
  (3, [5, 4, 7, 6])
]
theorem tagsOK286_4 : checkFootprintTags host286 4 tags286_4 = true := by decide +kernel
theorem tagLabelsOK286_4 : checkTagLabels models4 tags286_4 = true := by decide +kernel

def tags286_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (222, [1, 2, 0, 3, 6]),
  (94, [3, 0, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (94, [0, 6, 1, 2, 4]),
  (11, [0, 1, 2, 4, 7]),
  (94, [1, 2, 0, 6, 5]),
  (86, [0, 5, 1, 7, 2]),
  (30, [0, 6, 1, 2, 7]),
  (94, [1, 4, 0, 5, 3]),
  (77, [1, 0, 4, 3, 6]),
  (86, [0, 3, 1, 7, 4]),
  (75, [1, 0, 3, 5, 6]),
  (94, [1, 7, 3, 5, 0]),
  (77, [1, 3, 7, 0, 6]),
  (94, [1, 4, 0, 5, 6]),
  (94, [5, 0, 1, 4, 7]),
  (13, [0, 1, 6, 4, 7]),
  (77, [1, 5, 7, 0, 6]),
  (86, [2, 4, 0, 5, 3]),
  (77, [2, 0, 4, 3, 6]),
  (86, [0, 3, 2, 7, 4]),
  (11, [2, 0, 3, 6, 5]),
  (86, [2, 7, 3, 5, 0]),
  (77, [2, 3, 7, 0, 6]),
  (86, [2, 4, 0, 5, 6]),
  (86, [0, 5, 4, 7, 2]),
  (13, [0, 2, 6, 4, 7]),
  (76, [2, 5, 7, 0, 6]),
  (3, [4, 0, 5, 3, 6]),
  (86, [4, 7, 5, 3, 0]),
  (12, [0, 3, 7, 4, 6]),
  (3, [7, 3, 5, 0, 6]),
  (13, [4, 5, 7, 0, 6]),
  (86, [3, 5, 1, 4, 2]),
  (30, [1, 2, 3, 6, 4]),
  (11, [3, 1, 2, 7, 4]),
  (94, [1, 2, 3, 6, 5]),
  (94, [3, 5, 1, 7, 2]),
  (94, [3, 6, 1, 2, 7]),
  (86, [5, 6, 1, 2, 4]),
  (11, [5, 1, 4, 7, 2]),
  (3, [6, 1, 2, 4, 7]),
  (86, [5, 6, 1, 2, 7]),
  (77, [1, 5, 4, 3, 6]),
  (94, [5, 3, 1, 7, 4]),
  (13, [1, 3, 7, 6, 4]),
  (94, [1, 7, 3, 5, 6]),
  (77, [5, 1, 6, 4, 7]),
  (76, [2, 4, 5, 3, 6]),
  (86, [3, 5, 7, 4, 2]),
  (13, [2, 3, 7, 6, 4]),
  (86, [2, 7, 3, 5, 6]),
  (76, [5, 2, 6, 4, 7]),
  (13, [5, 7, 3, 4, 6])
]
theorem tagsOK286_5 : checkFootprintTags host286 5 tags286_5 = true := by decide +kernel
theorem tagLabelsOK286_5 : checkTagLabels models5 tags286_5 = true := by decide +kernel

def tags286_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (3302, [1, 2, 0, 4, 3, 6]),
  (1182, [0, 3, 1, 2, 7, 4]),
  (1246, [1, 2, 0, 3, 6, 5]),
  (3448, [1, 2, 7, 3, 5, 0]),
  (3302, [1, 2, 3, 7, 0, 6]),
  (3448, [0, 5, 6, 1, 2, 4]),
  (1182, [0, 5, 1, 4, 7, 2]),
  (94, [0, 6, 1, 2, 4, 7]),
  (3298, [1, 2, 5, 7, 0, 6]),
  (1118, [1, 4, 0, 5, 3, 6]),
  (3448, [1, 4, 7, 5, 3, 0]),
  (1187, [1, 0, 3, 7, 4, 6]),
  (1118, [1, 7, 3, 5, 0, 6]),
  (1197, [1, 5, 4, 0, 7, 6]),
  (1110, [2, 4, 0, 5, 3, 6]),
  (3440, [0, 3, 5, 7, 4, 2]),
  (1187, [2, 0, 3, 7, 4, 6]),
  (1110, [2, 7, 3, 5, 0, 6]),
  (1196, [2, 5, 4, 0, 7, 6]),
  (86, [4, 7, 5, 3, 0, 6]),
  (3298, [1, 2, 5, 4, 3, 6]),
  (1182, [3, 5, 1, 7, 4, 2]),
  (94, [3, 6, 1, 2, 7, 4]),
  (3448, [1, 2, 7, 3, 5, 6]),
  (1110, [5, 6, 1, 2, 4, 7]),
  (1197, [1, 5, 7, 3, 4, 6]),
  (1196, [2, 5, 7, 3, 4, 6])
]
theorem tagsOK286_6 : checkFootprintTags host286 6 tags286_6 = true := by decide +kernel
theorem tagLabelsOK286_6 : checkTagLabels models6 tags286_6 = true := by decide +kernel

theorem valueTagged286_0 : bTagged0 host286 tags286_4 tags286_5 tags286_6 = 3441820841049600000000000 := by decide +kernel
theorem valueTagged286_1 : bTagged1 host286 tags286_4 tags286_5 tags286_6 = 0 := by decide +kernel
theorem valueTagged286_2 : bTagged2 host286 tags286_4 tags286_5 tags286_6 = 79130945856000000000000 := by decide +kernel
theorem valueTagged286_3 : bTagged3 host286 tags286_4 tags286_5 tags286_6 = -977274258796539980409120 := by decide +kernel
theorem valueTagged286_4 : bTagged4 host286 tags286_4 tags286_5 tags286_6 = 0 := by decide +kernel
theorem valueTagged286_5 : bTagged5 host286 tags286_4 tags286_5 tags286_6 = 0 := by decide +kernel
theorem valueTagged286_6 : bTagged6 host286 tags286_4 tags286_5 tags286_6 = 0 := by decide +kernel
theorem valueTagged286_7 : bTagged7 host286 tags286_4 tags286_5 tags286_6 = 1064055302553429050371200 := by decide +kernel
theorem valueTagged286_8 : bTagged8 host286 tags286_4 tags286_5 tags286_6 = 284942325757114301068800 := by decide +kernel
theorem valueTagged286_9 : bTagged9 host286 tags286_4 tags286_5 tags286_6 = 5345211437347955191113600 := by decide +kernel
theorem valueTagged286_10 : bTagged10 host286 tags286_4 tags286_5 tags286_6 = 9370715907151687695264000 := by decide +kernel
theorem valueTagged286_11 : bTagged11 host286 tags286_4 tags286_5 tags286_6 = -1802778115086036100857600 := by decide +kernel
theorem valueTagged286_12 : bTagged12 host286 tags286_4 tags286_5 tags286_6 = -9539761047284339327520000 := by decide +kernel
theorem valueTagged286_13 : bTagged13 host286 tags286_4 tags286_5 tags286_6 = -6709208330699189755632000 := by decide +kernel
theorem valueTagged286_14 : bTagged14 host286 tags286_4 tags286_5 tags286_6 = 1086656708110197173328000 := by decide +kernel
theorem valueTagged286_15 : bTagged15 host286 tags286_4 tags286_5 tags286_6 = 0 := by decide +kernel
theorem valueTagged286_16 : bTagged16 host286 tags286_4 tags286_5 tags286_6 = -1104791575341272934873600 := by decide +kernel
theorem valueTagged286_17 : bTagged17 host286 tags286_4 tags286_5 tags286_6 = 565260752473850728219200 := by decide +kernel
theorem valueTagged286_18 : bTagged18 host286 tags286_4 tags286_5 tags286_6 = -937475915573776894703040 := by decide +kernel
theorem valueTagged286_19 : bTagged19 host286 tags286_4 tags286_5 tags286_6 = -224734737614268094062720 := by decide +kernel
end Erdos23Certificate103R1H8Core
