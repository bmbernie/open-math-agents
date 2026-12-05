import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags66_4 : List (RootTag 8) := [
  (11, [0, 1, 2, 3]),
  (13, [0, 1, 4, 2]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 4, 3]),
  (3, [0, 1, 3, 5]),
  (3, [0, 1, 3, 6]),
  (3, [0, 1, 3, 7]),
  (13, [1, 4, 5, 0]),
  (3, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (1, [0, 1, 5, 6]),
  (1, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (3, [0, 2, 3, 4]),
  (3, [0, 2, 3, 5]),
  (3, [0, 2, 3, 6]),
  (3, [0, 2, 3, 7]),
  (12, [0, 4, 5, 2]),
  (1, [0, 2, 4, 6]),
  (1, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (12, [0, 4, 5, 3]),
  (1, [0, 3, 4, 6]),
  (1, [0, 3, 4, 7]),
  (1, [0, 3, 5, 6]),
  (1, [0, 3, 5, 7]),
  (1, [0, 3, 6, 7]),
  (1, [4, 5, 0, 6]),
  (1, [4, 5, 0, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (1, [1, 4, 2, 3]),
  (0, [1, 2, 3, 5]),
  (0, [1, 2, 3, 6]),
  (0, [1, 2, 3, 7]),
  (3, [4, 1, 5, 2]),
  (1, [1, 4, 2, 6]),
  (1, [1, 4, 2, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (3, [4, 1, 5, 3]),
  (1, [1, 4, 3, 6]),
  (1, [1, 4, 3, 7]),
  (0, [1, 3, 5, 6]),
  (0, [1, 3, 5, 7]),
  (0, [1, 3, 6, 7]),
  (3, [4, 1, 5, 6]),
  (3, [4, 1, 5, 7]),
  (1, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (1, [4, 5, 2, 3]),
  (0, [2, 3, 4, 6]),
  (0, [2, 3, 4, 7]),
  (0, [2, 3, 5, 6]),
  (0, [2, 3, 5, 7]),
  (0, [2, 3, 6, 7]),
  (1, [4, 5, 2, 6]),
  (1, [4, 5, 2, 7]),
  (0, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (1, [4, 5, 3, 6]),
  (1, [4, 5, 3, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (1, [4, 5, 6, 7])
]
theorem tagsOK66_4 : checkFootprintTags host66 4 tags66_4 = true := by decide +kernel
theorem tagLabelsOK66_4 : checkTagLabels models4 tags66_4 = true := by decide +kernel

def tags66_5 : List (RootTag 8) := [
  (77, [0, 1, 4, 2, 3]),
  (11, [0, 1, 2, 3, 5]),
  (11, [0, 1, 2, 3, 6]),
  (11, [0, 1, 2, 3, 7]),
  (86, [0, 4, 1, 5, 2]),
  (13, [0, 1, 4, 2, 6]),
  (13, [0, 1, 4, 2, 7]),
  (3, [0, 1, 2, 5, 6]),
  (3, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (86, [0, 4, 1, 5, 3]),
  (13, [0, 1, 4, 3, 6]),
  (13, [0, 1, 4, 3, 7]),
  (3, [0, 1, 3, 5, 6]),
  (3, [0, 1, 3, 5, 7]),
  (3, [0, 1, 3, 6, 7]),
  (13, [1, 4, 5, 0, 6]),
  (13, [1, 4, 5, 0, 7]),
  (3, [1, 0, 4, 6, 7]),
  (1, [0, 1, 5, 6, 7]),
  (76, [0, 4, 5, 2, 3]),
  (3, [0, 2, 3, 4, 6]),
  (3, [0, 2, 3, 4, 7]),
  (3, [0, 2, 3, 5, 6]),
  (3, [0, 2, 3, 5, 7]),
  (3, [0, 2, 3, 6, 7]),
  (12, [0, 4, 5, 2, 6]),
  (12, [0, 4, 5, 2, 7]),
  (1, [0, 2, 4, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (12, [0, 4, 5, 3, 6]),
  (12, [0, 4, 5, 3, 7]),
  (1, [0, 3, 4, 6, 7]),
  (1, [0, 3, 5, 6, 7]),
  (1, [4, 5, 0, 6, 7]),
  (3, [4, 1, 5, 2, 3]),
  (1, [1, 4, 2, 3, 6]),
  (1, [1, 4, 2, 3, 7]),
  (0, [1, 2, 3, 5, 6]),
  (0, [1, 2, 3, 5, 7]),
  (0, [1, 2, 3, 6, 7]),
  (3, [4, 1, 5, 2, 6]),
  (3, [4, 1, 5, 2, 7]),
  (1, [1, 4, 2, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (3, [4, 1, 5, 3, 6]),
  (3, [4, 1, 5, 3, 7]),
  (1, [1, 4, 3, 6, 7]),
  (0, [1, 3, 5, 6, 7]),
  (3, [4, 1, 5, 6, 7]),
  (1, [4, 5, 2, 3, 6]),
  (1, [4, 5, 2, 3, 7]),
  (0, [2, 3, 4, 6, 7]),
  (0, [2, 3, 5, 6, 7]),
  (1, [4, 5, 2, 6, 7]),
  (1, [4, 5, 3, 6, 7])
]
theorem tagsOK66_5 : checkFootprintTags host66 5 tags66_5 = true := by decide +kernel
theorem tagLabelsOK66_5 : checkTagLabels models5 tags66_5 = true := by decide +kernel

def tags66_6 : List (RootTag 8) := [
  (1110, [0, 4, 1, 5, 2, 3]),
  (77, [0, 1, 4, 2, 3, 6]),
  (77, [0, 1, 4, 2, 3, 7]),
  (11, [0, 1, 2, 3, 5, 6]),
  (11, [0, 1, 2, 3, 5, 7]),
  (11, [0, 1, 2, 3, 6, 7]),
  (86, [0, 4, 1, 5, 2, 6]),
  (86, [0, 4, 1, 5, 2, 7]),
  (13, [0, 1, 4, 2, 6, 7]),
  (3, [0, 1, 2, 5, 6, 7]),
  (86, [0, 4, 1, 5, 3, 6]),
  (86, [0, 4, 1, 5, 3, 7]),
  (13, [0, 1, 4, 3, 6, 7]),
  (3, [0, 1, 3, 5, 6, 7]),
  (13, [1, 4, 5, 0, 6, 7]),
  (76, [0, 4, 5, 2, 3, 6]),
  (76, [0, 4, 5, 2, 3, 7]),
  (3, [0, 2, 3, 4, 6, 7]),
  (3, [0, 2, 3, 5, 6, 7]),
  (12, [0, 4, 5, 2, 6, 7]),
  (12, [0, 4, 5, 3, 6, 7]),
  (3, [4, 1, 5, 2, 3, 6]),
  (3, [4, 1, 5, 2, 3, 7]),
  (1, [1, 4, 2, 3, 6, 7]),
  (0, [1, 2, 3, 5, 6, 7]),
  (3, [4, 1, 5, 2, 6, 7]),
  (3, [4, 1, 5, 3, 6, 7]),
  (1, [4, 5, 2, 3, 6, 7])
]
theorem tagsOK66_6 : checkFootprintTags host66 6 tags66_6 = true := by decide +kernel
theorem tagLabelsOK66_6 : checkTagLabels models6 tags66_6 = true := by decide +kernel

theorem valueTagged66_0 : bTagged0 host66 tags66_4 tags66_5 tags66_6 = -26070157195430400000000000 := by decide +kernel
theorem valueTagged66_2 : bTagged2 host66 tags66_4 tags66_5 tags66_6 = -307249837824000000000000 := by decide +kernel
theorem valueTagged66_3 : bTagged3 host66 tags66_4 tags66_5 tags66_6 = 0 := by decide +kernel
theorem valueTagged66_5 : bTagged5 host66 tags66_4 tags66_5 tags66_6 = 11193521855906209189593600 := by decide +kernel
theorem valueTagged66_6 : bTagged6 host66 tags66_4 tags66_5 tags66_6 = -665259713922146470099200 := by decide +kernel
theorem valueTagged66_7 : bTagged7 host66 tags66_4 tags66_5 tags66_6 = 5505679249659470480947200 := by decide +kernel
theorem valueTagged66_8 : bTagged8 host66 tags66_4 tags66_5 tags66_6 = 0 := by decide +kernel
theorem valueTagged66_9 : bTagged9 host66 tags66_4 tags66_5 tags66_6 = 0 := by decide +kernel
theorem valueTagged66_10 : bTagged10 host66 tags66_4 tags66_5 tags66_6 = 0 := by decide +kernel
theorem valueTagged66_11 : bTagged11 host66 tags66_4 tags66_5 tags66_6 = 0 := by decide +kernel
theorem valueTagged66_12 : bTagged12 host66 tags66_4 tags66_5 tags66_6 = 0 := by decide +kernel
theorem valueTagged66_13 : bTagged13 host66 tags66_4 tags66_5 tags66_6 = 0 := by decide +kernel
theorem valueTagged66_14 : bTagged14 host66 tags66_4 tags66_5 tags66_6 = -3016332853546361824473600 := by decide +kernel
theorem valueTagged66_15 : bTagged15 host66 tags66_4 tags66_5 tags66_6 = 2639924421809007526905600 := by decide +kernel
theorem valueTagged66_16 : bTagged16 host66 tags66_4 tags66_5 tags66_6 = 1981476456533801853811200 := by decide +kernel
theorem valueTagged66_17 : bTagged17 host66 tags66_4 tags66_5 tags66_6 = 1174566106561570067637120 := by decide +kernel
theorem valueTagged66_18 : bTagged18 host66 tags66_4 tags66_5 tags66_6 = 3067952656574829407109120 := by decide +kernel
theorem valueTagged66_19 : bTagged19 host66 tags66_4 tags66_5 tags66_6 = 4511508857746250147343360 := by decide +kernel
end Erdos23Certificate103R1H8Core
