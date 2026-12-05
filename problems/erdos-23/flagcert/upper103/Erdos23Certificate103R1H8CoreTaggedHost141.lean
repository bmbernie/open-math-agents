import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags141_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (11, [0, 1, 2, 5]),
  (13, [0, 1, 6, 2]),
  (13, [0, 1, 7, 2]),
  (13, [1, 3, 4, 0]),
  (13, [0, 1, 3, 5]),
  (11, [1, 0, 3, 6]),
  (11, [1, 0, 3, 7]),
  (3, [0, 1, 5, 4]),
  (3, [1, 0, 6, 4]),
  (3, [1, 0, 7, 4]),
  (30, [0, 6, 1, 5]),
  (30, [0, 7, 1, 5]),
  (11, [1, 0, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (1, [0, 2, 3, 6]),
  (1, [0, 2, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 5, 6, 2]),
  (13, [0, 5, 7, 2]),
  (1, [0, 2, 6, 7]),
  (12, [0, 3, 4, 5]),
  (1, [3, 4, 0, 6]),
  (1, [3, 4, 0, 7]),
  (3, [5, 0, 6, 3]),
  (3, [5, 0, 7, 3]),
  (0, [0, 3, 6, 7]),
  (3, [5, 0, 6, 4]),
  (3, [5, 0, 7, 4]),
  (0, [0, 4, 6, 7]),
  (11, [5, 0, 6, 7]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (3, [1, 3, 6, 2]),
  (3, [1, 3, 7, 2]),
  (1, [2, 4, 1, 5]),
  (12, [1, 2, 4, 6]),
  (12, [1, 2, 4, 7]),
  (3, [6, 1, 5, 2]),
  (3, [7, 1, 5, 2]),
  (3, [1, 6, 7, 2]),
  (3, [3, 1, 4, 5]),
  (13, [1, 3, 4, 6]),
  (13, [1, 3, 4, 7]),
  (13, [1, 6, 5, 3]),
  (13, [1, 7, 5, 3]),
  (11, [1, 3, 6, 7]),
  (3, [6, 1, 5, 4]),
  (3, [7, 1, 5, 4]),
  (3, [1, 6, 7, 4]),
  (30, [1, 5, 6, 7]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (1, [5, 6, 2, 3]),
  (1, [5, 7, 2, 3]),
  (0, [2, 3, 6, 7]),
  (12, [2, 5, 6, 4]),
  (12, [2, 5, 7, 4]),
  (1, [2, 4, 6, 7]),
  (3, [5, 6, 7, 2]),
  (12, [3, 5, 6, 4]),
  (12, [3, 5, 7, 4]),
  (1, [3, 4, 6, 7]),
  (3, [5, 6, 7, 3]),
  (3, [5, 6, 7, 4])
]
theorem tagsOK141_4 : checkFootprintTags host141 4 tags141_4 = true := by decide +kernel
theorem tagLabelsOK141_4 : checkTagLabels models4 tags141_4 = true := by decide +kernel

def tags141_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (77, [1, 0, 2, 3, 6]),
  (77, [1, 0, 2, 3, 7]),
  (77, [0, 2, 4, 1, 5]),
  (86, [1, 2, 0, 4, 6]),
  (86, [1, 2, 0, 4, 7]),
  (94, [0, 6, 1, 5, 2]),
  (94, [0, 7, 1, 5, 2]),
  (77, [1, 0, 2, 6, 7]),
  (86, [0, 3, 1, 4, 5]),
  (77, [1, 3, 4, 0, 6]),
  (77, [1, 3, 4, 0, 7]),
  (94, [1, 5, 0, 6, 3]),
  (94, [1, 5, 0, 7, 3]),
  (75, [1, 0, 3, 6, 7]),
  (30, [0, 6, 1, 5, 4]),
  (30, [0, 7, 1, 5, 4]),
  (11, [1, 0, 6, 7, 4]),
  (222, [1, 5, 0, 6, 7]),
  (86, [0, 4, 2, 3, 5]),
  (13, [2, 4, 3, 0, 6]),
  (13, [2, 4, 3, 0, 7]),
  (13, [0, 5, 6, 2, 3]),
  (13, [0, 5, 7, 2, 3]),
  (1, [0, 2, 3, 6, 7]),
  (86, [2, 5, 0, 6, 4]),
  (86, [2, 5, 0, 7, 4]),
  (3, [2, 0, 4, 6, 7]),
  (77, [5, 0, 2, 6, 7]),
  (76, [5, 3, 4, 0, 6]),
  (76, [5, 3, 4, 0, 7]),
  (1, [3, 4, 0, 6, 7]),
  (11, [5, 0, 6, 7, 3]),
  (11, [5, 0, 6, 7, 4]),
  (13, [3, 4, 2, 1, 5]),
  (86, [1, 4, 3, 2, 6]),
  (86, [1, 4, 3, 2, 7]),
  (13, [1, 6, 5, 3, 2]),
  (13, [1, 7, 5, 3, 2]),
  (11, [1, 3, 6, 7, 2]),
  (76, [6, 2, 4, 1, 5]),
  (76, [7, 2, 4, 1, 5]),
  (76, [1, 2, 4, 6, 7]),
  (30, [1, 5, 6, 7, 2]),
  (86, [3, 6, 1, 5, 4]),
  (86, [3, 7, 1, 5, 4]),
  (77, [1, 3, 4, 6, 7]),
  (94, [1, 5, 6, 7, 3]),
  (30, [1, 5, 6, 7, 4]),
  (76, [4, 5, 6, 2, 3]),
  (76, [4, 5, 7, 2, 3]),
  (3, [4, 2, 3, 6, 7]),
  (3, [5, 6, 7, 2, 3]),
  (76, [5, 2, 4, 6, 7]),
  (76, [5, 3, 4, 6, 7])
]
theorem tagsOK141_5 : checkFootprintTags host141 5 tags141_5 = true := by decide +kernel
theorem tagLabelsOK141_5 : checkTagLabels models5 tags141_5 = true := by decide +kernel

def tags141_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (1260, [1, 2, 4, 3, 0, 6]),
  (1260, [1, 2, 4, 3, 0, 7]),
  (1197, [0, 1, 6, 5, 3, 2]),
  (1197, [0, 1, 7, 5, 3, 2]),
  (1101, [1, 0, 2, 3, 6, 7]),
  (3298, [0, 6, 2, 4, 1, 5]),
  (3298, [0, 7, 2, 4, 1, 5]),
  (1110, [1, 2, 0, 4, 6, 7]),
  (3302, [1, 5, 0, 2, 6, 7]),
  (3298, [1, 5, 3, 4, 0, 6]),
  (3298, [1, 5, 3, 4, 0, 7]),
  (1101, [1, 3, 4, 0, 6, 7]),
  (1246, [1, 5, 0, 6, 7, 3]),
  (222, [1, 5, 0, 6, 7, 4]),
  (1196, [4, 5, 0, 2, 6, 3]),
  (1196, [4, 5, 0, 2, 7, 3]),
  (13, [2, 4, 3, 0, 6, 7]),
  (77, [5, 0, 2, 6, 7, 3]),
  (1110, [5, 2, 0, 4, 6, 7]),
  (1100, [5, 3, 4, 0, 6, 7]),
  (1196, [4, 6, 1, 3, 5, 2]),
  (1196, [4, 7, 1, 3, 5, 2]),
  (1110, [1, 4, 3, 2, 6, 7]),
  (94, [1, 5, 6, 7, 3, 2]),
  (3296, [1, 5, 2, 4, 6, 7]),
  (3298, [1, 5, 3, 4, 6, 7]),
  (1108, [4, 5, 6, 7, 2, 3])
]
theorem tagsOK141_6 : checkFootprintTags host141 6 tags141_6 = true := by decide +kernel
theorem tagLabelsOK141_6 : checkTagLabels models6 tags141_6 = true := by decide +kernel

theorem valueTagged141_0 : bTagged0 host141 tags141_4 tags141_5 tags141_6 = -26314675084800000000000 := by decide +kernel
theorem valueTagged141_1 : bTagged1 host141 tags141_4 tags141_5 tags141_6 = 0 := by decide +kernel
theorem valueTagged141_2 : bTagged2 host141 tags141_4 tags141_5 tags141_6 = -677602879968000000000000 := by decide +kernel
theorem valueTagged141_3 : bTagged3 host141 tags141_4 tags141_5 tags141_6 = -833067216370827908657760 := by decide +kernel
theorem valueTagged141_4 : bTagged4 host141 tags141_4 tags141_5 tags141_6 = 0 := by decide +kernel
theorem valueTagged141_5 : bTagged5 host141 tags141_4 tags141_5 tags141_6 = 0 := by decide +kernel
theorem valueTagged141_6 : bTagged6 host141 tags141_4 tags141_5 tags141_6 = -1475201028846002258563200 := by decide +kernel
theorem valueTagged141_7 : bTagged7 host141 tags141_4 tags141_5 tags141_6 = -1789881709918760029670400 := by decide +kernel
theorem valueTagged141_8 : bTagged8 host141 tags141_4 tags141_5 tags141_6 = 7186204687291983820526400 := by decide +kernel
theorem valueTagged141_9 : bTagged9 host141 tags141_4 tags141_5 tags141_6 = 0 := by decide +kernel
theorem valueTagged141_10 : bTagged10 host141 tags141_4 tags141_5 tags141_6 = -11066792621367886257945600 := by decide +kernel
theorem valueTagged141_11 : bTagged11 host141 tags141_4 tags141_5 tags141_6 = 2387394286097911820294400 := by decide +kernel
theorem valueTagged141_12 : bTagged12 host141 tags141_4 tags141_5 tags141_6 = 9695355317864560375142400 := by decide +kernel
theorem valueTagged141_13 : bTagged13 host141 tags141_4 tags141_5 tags141_6 = 0 := by decide +kernel
theorem valueTagged141_14 : bTagged14 host141 tags141_4 tags141_5 tags141_6 = 0 := by decide +kernel
theorem valueTagged141_15 : bTagged15 host141 tags141_4 tags141_5 tags141_6 = -1491274696575557308608000 := by decide +kernel
theorem valueTagged141_16 : bTagged16 host141 tags141_4 tags141_5 tags141_6 = -900643265852119330406400 := by decide +kernel
theorem valueTagged141_17 : bTagged17 host141 tags141_4 tags141_5 tags141_6 = -882382659090174637428480 := by decide +kernel
theorem valueTagged141_18 : bTagged18 host141 tags141_4 tags141_5 tags141_6 = 646618629897790571729280 := by decide +kernel
theorem valueTagged141_19 : bTagged19 host141 tags141_4 tags141_5 tags141_6 = -830594489226079964465280 := by decide +kernel
end Erdos23Certificate103R1H8Core
