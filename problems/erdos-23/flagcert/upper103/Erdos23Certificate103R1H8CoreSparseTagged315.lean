import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags315_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (13, [0, 1, 5, 2]),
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
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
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
  (30, [1, 2, 3, 4]),
  (13, [1, 3, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (13, [1, 4, 2, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (1, [1, 5, 2, 6]),
  (1, [1, 5, 2, 7]),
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
  (3, [2, 3, 4, 5]),
  (3, [2, 3, 4, 6]),
  (3, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (1, [2, 4, 5, 6]),
  (1, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK315_4 : checkFootprintTags host315 4 tags315_4 = true := by decide +kernel
theorem tagLabelsOK315_4 : checkTagLabels models4 tags315_4 = true := by decide +kernel

def tags315_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [1, 2, 0, 3, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [1, 2, 0, 4, 5]),
  (30, [0, 4, 1, 2, 6]),
  (30, [0, 4, 1, 2, 7]),
  (13, [0, 1, 5, 2, 6]),
  (13, [0, 1, 5, 2, 7]),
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
  (11, [2, 0, 3, 4, 5]),
  (11, [2, 0, 3, 4, 6]),
  (11, [2, 0, 3, 4, 7]),
  (3, [2, 0, 3, 5, 6]),
  (3, [2, 0, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (3, [2, 0, 4, 5, 6]),
  (3, [2, 0, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6]),
  (0, [0, 3, 4, 5, 7]),
  (0, [0, 3, 4, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
  (94, [1, 2, 3, 4, 5]),
  (30, [1, 2, 3, 4, 6]),
  (30, [1, 2, 3, 4, 7]),
  (13, [1, 3, 2, 5, 6]),
  (13, [1, 3, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (13, [1, 4, 2, 5, 6]),
  (13, [1, 4, 2, 5, 7]),
  (3, [4, 1, 2, 6, 7]),
  (1, [1, 5, 2, 6, 7]),
  (11, [1, 3, 4, 5, 6]),
  (11, [1, 3, 4, 5, 7]),
  (3, [1, 3, 4, 6, 7]),
  (3, [1, 3, 5, 6, 7]),
  (3, [1, 4, 5, 6, 7]),
  (3, [2, 3, 4, 5, 6]),
  (3, [2, 3, 4, 5, 7]),
  (3, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (1, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK315_5 : checkFootprintTags host315 5 tags315_5 = true := by decide +kernel
theorem tagLabelsOK315_5 : checkTagLabels models5 tags315_5 = true := by decide +kernel

def tags315_6 : List (RootTag 8) := [
  (1246, [1, 2, 0, 3, 4, 5]),
  (222, [1, 2, 0, 3, 4, 6]),
  (222, [1, 2, 0, 3, 4, 7]),
  (94, [1, 2, 0, 3, 5, 6]),
  (94, [1, 2, 0, 3, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (94, [1, 2, 0, 4, 5, 6]),
  (94, [1, 2, 0, 4, 5, 7]),
  (30, [0, 4, 1, 2, 6, 7]),
  (13, [0, 1, 5, 2, 6, 7]),
  (75, [1, 0, 3, 4, 5, 6]),
  (75, [1, 0, 3, 4, 5, 7]),
  (11, [1, 0, 3, 4, 6, 7]),
  (11, [1, 0, 3, 5, 6, 7]),
  (11, [1, 0, 4, 5, 6, 7]),
  (11, [2, 0, 3, 4, 5, 6]),
  (11, [2, 0, 3, 4, 5, 7]),
  (11, [2, 0, 3, 4, 6, 7]),
  (3, [2, 0, 3, 5, 6, 7]),
  (3, [2, 0, 4, 5, 6, 7]),
  (0, [0, 3, 4, 5, 6, 7]),
  (94, [1, 2, 3, 4, 5, 6]),
  (94, [1, 2, 3, 4, 5, 7]),
  (30, [1, 2, 3, 4, 6, 7]),
  (13, [1, 3, 2, 5, 6, 7]),
  (13, [1, 4, 2, 5, 6, 7]),
  (11, [1, 3, 4, 5, 6, 7]),
  (3, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK315_6 : checkFootprintTags host315 6 tags315_6 = true := by decide +kernel
theorem tagLabelsOK315_6 : checkTagLabels models6 tags315_6 = true := by decide +kernel

theorem valueTagged315_0 : bTagged0 host315 tags315_4 tags315_5 tags315_6 = -4561858498406400000000000 := by decide +kernel
theorem valueTagged315_2 : bTagged2 host315 tags315_4 tags315_5 tags315_6 = 703656359712000000000000 := by decide +kernel
theorem valueTagged315_3 : bTagged3 host315 tags315_4 tags315_5 tags315_6 = 1913435256853805964906720 := by decide +kernel
theorem valueTagged315_5 : bTagged5 host315 tags315_4 tags315_5 tags315_6 = -10944252474888964702838400 := by decide +kernel
theorem valueTagged315_6 : bTagged6 host315 tags315_4 tags315_5 tags315_6 = 6044741628516402823987200 := by decide +kernel
theorem valueTagged315_7 : bTagged7 host315 tags315_4 tags315_5 tags315_6 = -450346078976288784307200 := by decide +kernel
theorem valueTagged315_8 : bTagged8 host315 tags315_4 tags315_5 tags315_6 = 0 := by decide +kernel
theorem valueTagged315_9 : bTagged9 host315 tags315_4 tags315_5 tags315_6 = 0 := by decide +kernel
theorem valueTagged315_10 : bTagged10 host315 tags315_4 tags315_5 tags315_6 = -1539627862262639355187200 := by decide +kernel
theorem valueTagged315_11 : bTagged11 host315 tags315_4 tags315_5 tags315_6 = 0 := by decide +kernel
theorem valueTagged315_12 : bTagged12 host315 tags315_4 tags315_5 tags315_6 = 0 := by decide +kernel
theorem valueTagged315_13 : bTagged13 host315 tags315_4 tags315_5 tags315_6 = 0 := by decide +kernel
theorem valueTagged315_14 : bTagged14 host315 tags315_4 tags315_5 tags315_6 = 0 := by decide +kernel
theorem valueTagged315_15 : bTagged15 host315 tags315_4 tags315_5 tags315_6 = 2499146006813967157660800 := by decide +kernel
theorem valueTagged315_16 : bTagged16 host315 tags315_4 tags315_5 tags315_6 = 0 := by decide +kernel
theorem valueTagged315_17 : bTagged17 host315 tags315_4 tags315_5 tags315_6 = 1223715634604401312788480 := by decide +kernel
theorem valueTagged315_18 : bTagged18 host315 tags315_4 tags315_5 tags315_6 = 3586156387515668781648000 := by decide +kernel
theorem valueTagged315_19 : bTagged19 host315 tags315_4 tags315_5 tags315_6 = 3270612585038966426994240 := by decide +kernel
end Erdos23Certificate103R1H8Core
