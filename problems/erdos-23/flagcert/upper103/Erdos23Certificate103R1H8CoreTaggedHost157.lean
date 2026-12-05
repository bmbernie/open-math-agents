import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags157_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [1, 0, 6, 4]),
  (12, [0, 4, 7, 1]),
  (11, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [1, 0, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (1, [0, 2, 3, 6]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (13, [2, 4, 7, 0]),
  (3, [2, 0, 5, 6]),
  (3, [2, 0, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (1, [3, 4, 0, 6]),
  (3, [4, 3, 7, 0]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (0, [0, 4, 5, 6]),
  (1, [4, 7, 0, 5]),
  (1, [4, 7, 0, 6]),
  (0, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (3, [1, 3, 6, 2]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (12, [1, 2, 4, 6]),
  (3, [4, 2, 7, 1]),
  (13, [1, 5, 2, 6]),
  (3, [5, 1, 2, 7]),
  (1, [1, 6, 2, 7]),
  (13, [1, 3, 4, 5]),
  (13, [1, 3, 4, 6]),
  (13, [3, 4, 7, 1]),
  (11, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (3, [1, 5, 6, 4]),
  (12, [1, 4, 7, 5]),
  (12, [1, 4, 7, 6]),
  (3, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (3, [4, 2, 3, 6]),
  (11, [4, 2, 3, 7]),
  (1, [2, 5, 3, 6]),
  (1, [2, 5, 3, 7]),
  (0, [2, 3, 6, 7]),
  (3, [2, 4, 5, 6]),
  (13, [2, 4, 7, 5]),
  (3, [4, 2, 7, 6]),
  (1, [2, 5, 6, 7]),
  (1, [3, 4, 5, 6]),
  (3, [4, 3, 7, 5]),
  (3, [4, 3, 7, 6]),
  (0, [3, 5, 6, 7]),
  (1, [4, 7, 5, 6])
]
theorem tagsOK157_4 : checkFootprintTags host157 4 tags157_4 = true := by decide +kernel
theorem tagLabelsOK157_4 : checkTagLabels models4 tags157_4 = true := by decide +kernel

def tags157_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (77, [1, 0, 2, 3, 6]),
  (13, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (86, [1, 2, 0, 4, 6]),
  (86, [0, 4, 2, 7, 1]),
  (94, [1, 2, 0, 5, 6]),
  (30, [0, 5, 1, 2, 7]),
  (13, [0, 1, 6, 2, 7]),
  (77, [1, 3, 4, 0, 5]),
  (77, [1, 3, 4, 0, 6]),
  (86, [1, 4, 3, 7, 0]),
  (75, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (11, [1, 0, 3, 6, 7]),
  (11, [1, 0, 5, 6, 4]),
  (76, [1, 4, 7, 0, 5]),
  (76, [1, 4, 7, 0, 6]),
  (11, [1, 0, 5, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (13, [2, 4, 3, 0, 6]),
  (77, [4, 2, 0, 3, 7]),
  (3, [2, 0, 5, 3, 6]),
  (3, [2, 0, 5, 3, 7]),
  (1, [0, 2, 3, 6, 7]),
  (11, [2, 0, 4, 5, 6]),
  (77, [2, 4, 7, 0, 5]),
  (13, [2, 4, 7, 0, 6]),
  (3, [2, 0, 5, 6, 7]),
  (1, [3, 4, 0, 5, 6]),
  (3, [4, 3, 7, 0, 5]),
  (3, [4, 3, 7, 0, 6]),
  (0, [0, 3, 5, 6, 7]),
  (1, [4, 7, 0, 5, 6]),
  (236, [1, 2, 4, 3, 5]),
  (86, [1, 4, 3, 2, 6]),
  (77, [4, 3, 1, 2, 7]),
  (77, [1, 5, 2, 3, 6]),
  (13, [1, 5, 2, 3, 7]),
  (3, [1, 3, 6, 2, 7]),
  (86, [1, 2, 5, 4, 6]),
  (86, [4, 5, 2, 1, 7]),
  (76, [4, 1, 6, 2, 7]),
  (13, [1, 5, 2, 6, 7]),
  (77, [1, 3, 4, 5, 6]),
  (86, [1, 4, 3, 7, 5]),
  (86, [1, 4, 3, 7, 6]),
  (11, [1, 3, 5, 6, 7]),
  (76, [1, 4, 7, 5, 6]),
  (13, [2, 4, 3, 5, 6]),
  (77, [4, 2, 5, 3, 7]),
  (11, [4, 2, 3, 7, 6]),
  (1, [2, 5, 3, 6, 7]),
  (13, [2, 4, 7, 5, 6]),
  (3, [4, 3, 7, 5, 6])
]
theorem tagsOK157_5 : checkFootprintTags host157 5 tags157_5 = true := by decide +kernel
theorem tagLabelsOK157_5 : checkTagLabels models5 tags157_5 = true := by decide +kernel

def tags157_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [1, 2, 4, 3, 0, 6]),
  (1260, [4, 0, 1, 3, 2, 7]),
  (1118, [1, 2, 0, 5, 3, 6]),
  (94, [1, 2, 0, 5, 3, 7]),
  (77, [1, 0, 2, 3, 6, 7]),
  (1182, [1, 2, 0, 5, 4, 6]),
  (3298, [2, 1, 4, 7, 0, 5]),
  (1196, [1, 4, 2, 0, 7, 6]),
  (94, [1, 2, 0, 5, 6, 7]),
  (1101, [1, 3, 4, 0, 5, 6]),
  (1110, [1, 4, 3, 7, 0, 5]),
  (1110, [1, 4, 3, 7, 0, 6]),
  (75, [1, 0, 3, 5, 6, 7]),
  (1100, [1, 4, 7, 0, 5, 6]),
  (77, [2, 4, 3, 0, 5, 6]),
  (1109, [2, 4, 3, 7, 0, 5]),
  (77, [4, 2, 0, 3, 7, 6]),
  (3, [2, 0, 5, 3, 6, 7]),
  (77, [2, 4, 7, 0, 5, 6]),
  (3, [4, 3, 7, 0, 5, 6]),
  (1260, [1, 2, 4, 3, 5, 6]),
  (1260, [4, 1, 5, 2, 3, 7]),
  (1110, [4, 1, 3, 6, 2, 7]),
  (77, [1, 5, 2, 3, 6, 7]),
  (1196, [1, 4, 2, 5, 7, 6]),
  (1110, [1, 4, 3, 7, 5, 6]),
  (77, [4, 2, 5, 3, 7, 6])
]
theorem tagsOK157_6 : checkFootprintTags host157 6 tags157_6 = true := by decide +kernel
theorem tagLabelsOK157_6 : checkTagLabels models6 tags157_6 = true := by decide +kernel

theorem valueTagged157_0 : bTagged0 host157 tags157_4 tags157_5 tags157_6 = -771290683545600000000000 := by decide +kernel
theorem valueTagged157_1 : bTagged1 host157 tags157_4 tags157_5 tags157_6 = -90209845248000000000000 := by decide +kernel
theorem valueTagged157_2 : bTagged2 host157 tags157_4 tags157_5 tags157_6 = 192609280032000000000000 := by decide +kernel
theorem valueTagged157_3 : bTagged3 host157 tags157_4 tags157_5 tags157_6 = 0 := by decide +kernel
theorem valueTagged157_4 : bTagged4 host157 tags157_4 tags157_5 tags157_6 = 0 := by decide +kernel
theorem valueTagged157_5 : bTagged5 host157 tags157_4 tags157_5 tags157_6 = -1028394541692500683449600 := by decide +kernel
theorem valueTagged157_6 : bTagged6 host157 tags157_4 tags157_5 tags157_6 = -4973553897556225153910400 := by decide +kernel
theorem valueTagged157_7 : bTagged7 host157 tags157_4 tags157_5 tags157_6 = 4337723717897282326627200 := by decide +kernel
theorem valueTagged157_8 : bTagged8 host157 tags157_4 tags157_5 tags157_6 = 3739450338159036694920000 := by decide +kernel
theorem valueTagged157_9 : bTagged9 host157 tags157_4 tags157_5 tags157_6 = 412658901928482948489600 := by decide +kernel
theorem valueTagged157_10 : bTagged10 host157 tags157_4 tags157_5 tags157_6 = -2350407355463400867763200 := by decide +kernel
theorem valueTagged157_11 : bTagged11 host157 tags157_4 tags157_5 tags157_6 = 2790562215773894671756800 := by decide +kernel
theorem valueTagged157_12 : bTagged12 host157 tags157_4 tags157_5 tags157_6 = -712292913633355422134400 := by decide +kernel
theorem valueTagged157_13 : bTagged13 host157 tags157_4 tags157_5 tags157_6 = -861801071956880475830400 := by decide +kernel
theorem valueTagged157_14 : bTagged14 host157 tags157_4 tags157_5 tags157_6 = 0 := by decide +kernel
theorem valueTagged157_15 : bTagged15 host157 tags157_4 tags157_5 tags157_6 = -85404703259843492601600 := by decide +kernel
theorem valueTagged157_16 : bTagged16 host157 tags157_4 tags157_5 tags157_6 = 634994661147278722732800 := by decide +kernel
theorem valueTagged157_17 : bTagged17 host157 tags157_4 tags157_5 tags157_6 = 333498070238637552319680 := by decide +kernel
theorem valueTagged157_18 : bTagged18 host157 tags157_4 tags157_5 tags157_6 = -760033002489125010603840 := by decide +kernel
theorem valueTagged157_19 : bTagged19 host157 tags157_4 tags157_5 tags157_6 = -866279604549097103167680 := by decide +kernel
end Erdos23Certificate103R1H8Core
