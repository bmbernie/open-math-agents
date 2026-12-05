import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags155_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (13, [0, 1, 6, 2]),
  (13, [0, 2, 7, 1]),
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
  (1, [0, 2, 3, 6]),
  (3, [2, 0, 7, 3]),
  (11, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (11, [2, 0, 4, 7]),
  (3, [2, 0, 5, 6]),
  (11, [2, 0, 5, 7]),
  (3, [2, 0, 7, 6]),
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
  (3, [1, 3, 6, 2]),
  (12, [1, 2, 7, 3]),
  (13, [2, 5, 1, 4]),
  (12, [1, 2, 4, 6]),
  (3, [2, 4, 7, 1]),
  (13, [1, 5, 2, 6]),
  (13, [2, 5, 1, 7]),
  (12, [1, 2, 7, 6]),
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
  (3, [4, 2, 3, 6]),
  (13, [2, 4, 3, 7]),
  (1, [2, 5, 3, 6]),
  (3, [2, 5, 7, 3]),
  (1, [2, 7, 3, 6]),
  (3, [2, 4, 5, 6]),
  (11, [2, 4, 5, 7]),
  (3, [2, 4, 7, 6]),
  (3, [2, 5, 7, 6]),
  (1, [3, 4, 5, 6]),
  (1, [3, 4, 5, 7]),
  (1, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK155_4 : checkFootprintTags host155 4 tags155_4 = true := by decide +kernel
theorem tagLabelsOK155_4 : checkTagLabels models4 tags155_4 = true := by decide +kernel

def tags155_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (77, [1, 0, 2, 3, 6]),
  (86, [1, 2, 0, 7, 3]),
  (94, [2, 1, 0, 5, 4]),
  (86, [1, 2, 0, 4, 6]),
  (77, [2, 0, 1, 4, 7]),
  (94, [1, 2, 0, 5, 6]),
  (94, [2, 1, 0, 5, 7]),
  (86, [1, 2, 0, 7, 6]),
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
  (13, [2, 4, 3, 0, 6]),
  (77, [2, 4, 3, 0, 7]),
  (3, [2, 0, 5, 3, 6]),
  (11, [2, 0, 5, 7, 3]),
  (3, [2, 0, 7, 3, 6]),
  (11, [2, 0, 4, 5, 6]),
  (75, [2, 0, 4, 5, 7]),
  (11, [2, 0, 4, 7, 6]),
  (11, [2, 0, 5, 7, 6]),
  (1, [3, 4, 0, 5, 6]),
  (1, [3, 4, 0, 5, 7]),
  (1, [3, 4, 0, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
  (236, [1, 2, 4, 3, 5]),
  (86, [1, 4, 3, 2, 6]),
  (86, [2, 3, 4, 1, 7]),
  (77, [1, 5, 2, 3, 6]),
  (86, [1, 2, 5, 7, 3]),
  (76, [1, 2, 7, 3, 6]),
  (86, [1, 2, 5, 4, 6]),
  (77, [2, 5, 1, 4, 7]),
  (76, [2, 1, 6, 4, 7]),
  (86, [1, 2, 5, 7, 6]),
  (77, [1, 3, 4, 5, 6]),
  (13, [1, 3, 4, 5, 7]),
  (13, [1, 3, 4, 6, 7]),
  (11, [1, 3, 5, 6, 7]),
  (3, [1, 5, 6, 4, 7]),
  (13, [2, 4, 3, 5, 6]),
  (77, [2, 4, 3, 5, 7]),
  (13, [2, 4, 3, 7, 6]),
  (3, [2, 5, 7, 3, 6]),
  (11, [2, 4, 5, 7, 6]),
  (1, [3, 4, 5, 6, 7])
]
theorem tagsOK155_5 : checkFootprintTags host155 5 tags155_5 = true := by decide +kernel
theorem tagLabelsOK155_5 : checkTagLabels models5 tags155_5 = true := by decide +kernel

def tags155_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [1, 2, 4, 3, 0, 6]),
  (1260, [2, 1, 3, 4, 0, 7]),
  (1118, [1, 2, 0, 5, 3, 6]),
  (1182, [1, 2, 0, 5, 7, 3]),
  (1110, [1, 2, 0, 7, 3, 6]),
  (1182, [1, 2, 0, 5, 4, 6]),
  (1118, [2, 1, 0, 5, 4, 7]),
  (1110, [2, 1, 0, 6, 4, 7]),
  (1182, [1, 2, 0, 5, 7, 6]),
  (1101, [1, 3, 4, 0, 5, 6]),
  (77, [1, 3, 4, 0, 5, 7]),
  (77, [1, 3, 4, 0, 6, 7]),
  (75, [1, 0, 3, 5, 6, 7]),
  (11, [1, 0, 5, 6, 4, 7]),
  (77, [2, 4, 3, 0, 5, 6]),
  (1101, [2, 4, 3, 0, 5, 7]),
  (77, [2, 4, 3, 0, 7, 6]),
  (11, [2, 0, 5, 7, 3, 6]),
  (75, [2, 0, 4, 5, 7, 6]),
  (1, [3, 4, 0, 5, 6, 7]),
  (1260, [1, 2, 4, 3, 5, 6]),
  (1260, [2, 1, 3, 4, 5, 7]),
  (1196, [1, 2, 4, 3, 7, 6]),
  (1110, [1, 2, 5, 7, 3, 6]),
  (1110, [2, 1, 5, 6, 4, 7]),
  (77, [1, 3, 4, 5, 6, 7]),
  (77, [2, 4, 3, 5, 7, 6])
]
theorem tagsOK155_6 : checkFootprintTags host155 6 tags155_6 = true := by decide +kernel
theorem tagLabelsOK155_6 : checkTagLabels models6 tags155_6 = true := by decide +kernel

theorem valueTagged155_0 : bTagged0 host155 tags155_4 tags155_5 tags155_6 = -80192680934400000000000 := by decide +kernel
theorem valueTagged155_1 : bTagged1 host155 tags155_4 tags155_5 tags155_6 = -180419690496000000000000 := by decide +kernel
theorem valueTagged155_2 : bTagged2 host155 tags155_4 tags155_5 tags155_6 = -264442815936000000000000 := by decide +kernel
theorem valueTagged155_3 : bTagged3 host155 tags155_4 tags155_5 tags155_6 = 0 := by decide +kernel
theorem valueTagged155_4 : bTagged4 host155 tags155_4 tags155_5 tags155_6 = 0 := by decide +kernel
theorem valueTagged155_5 : bTagged5 host155 tags155_4 tags155_5 tags155_6 = -85664078322950698636800 := by decide +kernel
theorem valueTagged155_6 : bTagged6 host155 tags155_4 tags155_5 tags155_6 = -5024040027808907998598400 := by decide +kernel
theorem valueTagged155_7 : bTagged7 host155 tags155_4 tags155_5 tags155_6 = 11762963755644849528384000 := by decide +kernel
theorem valueTagged155_8 : bTagged8 host155 tags155_4 tags155_5 tags155_6 = 939770563151514666700800 := by decide +kernel
theorem valueTagged155_9 : bTagged9 host155 tags155_4 tags155_5 tags155_6 = -2421509580675367591276800 := by decide +kernel
theorem valueTagged155_10 : bTagged10 host155 tags155_4 tags155_5 tags155_6 = 1600470883478766530534400 := by decide +kernel
theorem valueTagged155_11 : bTagged11 host155 tags155_4 tags155_5 tags155_6 = 3770749203523605152640000 := by decide +kernel
theorem valueTagged155_12 : bTagged12 host155 tags155_4 tags155_5 tags155_6 = 0 := by decide +kernel
theorem valueTagged155_13 : bTagged13 host155 tags155_4 tags155_5 tags155_6 = -2211471652101256564243200 := by decide +kernel
theorem valueTagged155_14 : bTagged14 host155 tags155_4 tags155_5 tags155_6 = 76902633229648244558400 := by decide +kernel
theorem valueTagged155_15 : bTagged15 host155 tags155_4 tags155_5 tags155_6 = 0 := by decide +kernel
theorem valueTagged155_16 : bTagged16 host155 tags155_4 tags155_5 tags155_6 = -4107691823588927880652800 := by decide +kernel
theorem valueTagged155_17 : bTagged17 host155 tags155_4 tags155_5 tags155_6 = -1155715352284772997217920 := by decide +kernel
theorem valueTagged155_18 : bTagged18 host155 tags155_4 tags155_5 tags155_6 = -840079006255956018738240 := by decide +kernel
theorem valueTagged155_19 : bTagged19 host155 tags155_4 tags155_5 tags155_6 = -1837880161758195075648000 := by decide +kernel
end Erdos23Certificate103R1H8Core
