import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags150_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (1, [0, 1, 4, 7]),
  (13, [0, 1, 5, 6]),
  (3, [1, 0, 5, 7]),
  (13, [0, 6, 7, 1]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (3, [0, 2, 6, 3]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 2, 5, 6]),
  (3, [2, 0, 5, 7]),
  (13, [0, 6, 7, 2]),
  (1, [3, 4, 0, 5]),
  (12, [0, 3, 4, 6]),
  (1, [3, 4, 0, 7]),
  (1, [0, 6, 3, 5]),
  (0, [0, 3, 5, 7]),
  (3, [6, 0, 7, 3]),
  (1, [0, 6, 4, 5]),
  (0, [0, 4, 5, 7]),
  (3, [6, 0, 7, 4]),
  (3, [6, 0, 7, 5]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (1, [1, 3, 2, 6]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (3, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (1, [6, 7, 1, 2]),
  (13, [1, 3, 4, 5]),
  (3, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (3, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (12, [1, 6, 7, 3]),
  (1, [1, 5, 4, 6]),
  (1, [1, 5, 4, 7]),
  (1, [6, 7, 1, 4]),
  (12, [1, 6, 7, 5]),
  (13, [2, 4, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (1, [2, 5, 3, 6]),
  (1, [2, 5, 3, 7]),
  (1, [6, 7, 2, 3]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (12, [2, 6, 7, 4]),
  (12, [2, 6, 7, 5]),
  (1, [3, 4, 5, 6]),
  (1, [3, 4, 5, 7]),
  (12, [3, 6, 7, 4]),
  (1, [6, 7, 3, 5]),
  (1, [6, 7, 4, 5])
]
theorem tagsOK150_4 : checkFootprintTags host150 4 tags150_4 = true := by decide +kernel
theorem tagLabelsOK150_4 : checkTagLabels models4 tags150_4 = true := by decide +kernel

def tags150_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (77, [0, 1, 3, 2, 6]),
  (13, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (94, [0, 5, 1, 2, 6]),
  (30, [0, 5, 1, 2, 7]),
  (77, [0, 6, 7, 1, 2]),
  (77, [1, 3, 4, 0, 5]),
  (86, [0, 3, 1, 4, 6]),
  (13, [1, 3, 4, 0, 7]),
  (77, [1, 0, 6, 3, 5]),
  (11, [1, 0, 3, 5, 7]),
  (86, [1, 6, 0, 7, 3]),
  (13, [0, 1, 5, 6, 4]),
  (3, [1, 0, 5, 4, 7]),
  (13, [0, 6, 7, 1, 4]),
  (86, [1, 6, 0, 7, 5]),
  (77, [2, 4, 3, 0, 5]),
  (86, [0, 4, 2, 3, 6]),
  (13, [2, 4, 3, 0, 7]),
  (13, [0, 2, 5, 6, 3]),
  (3, [2, 0, 5, 3, 7]),
  (13, [0, 6, 7, 2, 3]),
  (77, [2, 0, 6, 4, 5]),
  (11, [2, 0, 4, 5, 7]),
  (86, [2, 6, 0, 7, 4]),
  (86, [2, 6, 0, 7, 5]),
  (12, [0, 3, 4, 6, 5]),
  (1, [3, 4, 0, 5, 7]),
  (76, [6, 3, 4, 0, 7]),
  (3, [6, 0, 7, 3, 5]),
  (3, [6, 0, 7, 4, 5]),
  (236, [1, 2, 4, 3, 5]),
  (13, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (13, [1, 5, 2, 3, 6]),
  (13, [1, 5, 2, 3, 7]),
  (12, [1, 6, 7, 3, 2]),
  (13, [2, 5, 1, 4, 6]),
  (13, [2, 5, 1, 4, 7]),
  (12, [2, 6, 7, 4, 1]),
  (76, [5, 6, 7, 1, 2]),
  (13, [1, 3, 4, 5, 6]),
  (13, [1, 3, 4, 5, 7]),
  (76, [3, 6, 7, 1, 4]),
  (76, [1, 6, 7, 3, 5]),
  (12, [1, 6, 7, 5, 4]),
  (13, [2, 4, 3, 5, 6]),
  (13, [2, 4, 3, 5, 7]),
  (76, [4, 6, 7, 2, 3]),
  (12, [2, 6, 7, 5, 3]),
  (76, [2, 6, 7, 4, 5]),
  (12, [3, 6, 7, 4, 5])
]
theorem tagsOK150_5 : checkFootprintTags host150 5 tags150_5 = true := by decide +kernel
theorem tagLabelsOK150_5 : checkTagLabels models5 tags150_5 = true := by decide +kernel

def tags150_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [0, 3, 4, 2, 1, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (1197, [0, 1, 5, 2, 3, 6]),
  (94, [1, 2, 0, 5, 3, 7]),
  (1187, [0, 1, 6, 7, 3, 2]),
  (1197, [0, 2, 5, 1, 4, 6]),
  (94, [2, 1, 0, 5, 4, 7]),
  (1187, [0, 2, 6, 7, 4, 1]),
  (3298, [0, 5, 6, 7, 1, 2]),
  (1187, [1, 0, 3, 4, 6, 5]),
  (77, [1, 3, 4, 0, 5, 7]),
  (1196, [3, 6, 0, 1, 7, 4]),
  (1110, [1, 6, 0, 7, 3, 5]),
  (86, [1, 6, 0, 7, 5, 4]),
  (1187, [2, 0, 4, 3, 6, 5]),
  (77, [2, 4, 3, 0, 5, 7]),
  (1196, [4, 6, 0, 2, 7, 3]),
  (86, [2, 6, 0, 7, 5, 3]),
  (1110, [2, 6, 0, 7, 4, 5]),
  (76, [6, 3, 4, 0, 7, 5]),
  (236, [1, 2, 4, 3, 5, 6]),
  (236, [1, 2, 4, 3, 5, 7]),
  (1185, [3, 4, 6, 7, 2, 1]),
  (1185, [1, 5, 6, 7, 2, 3]),
  (1185, [2, 5, 6, 7, 1, 4]),
  (1185, [1, 3, 6, 7, 4, 5]),
  (1185, [2, 4, 6, 7, 3, 5])
]
theorem tagsOK150_6 : checkFootprintTags host150 6 tags150_6 = true := by decide +kernel
theorem tagLabelsOK150_6 : checkTagLabels models6 tags150_6 = true := by decide +kernel

theorem valueTagged150_0 : bTagged0 host150 tags150_4 tags150_5 tags150_6 = -5616599094950400000000000 := by decide +kernel
theorem valueTagged150_1 : bTagged1 host150 tags150_4 tags150_5 tags150_6 = 0 := by decide +kernel
theorem valueTagged150_2 : bTagged2 host150 tags150_4 tags150_5 tags150_6 = -1506743625216000000000000 := by decide +kernel
theorem valueTagged150_3 : bTagged3 host150 tags150_4 tags150_5 tags150_6 = 0 := by decide +kernel
theorem valueTagged150_4 : bTagged4 host150 tags150_4 tags150_5 tags150_6 = 0 := by decide +kernel
theorem valueTagged150_5 : bTagged5 host150 tags150_4 tags150_5 tags150_6 = 0 := by decide +kernel
theorem valueTagged150_6 : bTagged6 host150 tags150_4 tags150_5 tags150_6 = -1107336545234113973472000 := by decide +kernel
theorem valueTagged150_7 : bTagged7 host150 tags150_4 tags150_5 tags150_6 = -127864537100565400627200 := by decide +kernel
theorem valueTagged150_8 : bTagged8 host150 tags150_4 tags150_5 tags150_6 = 0 := by decide +kernel
theorem valueTagged150_9 : bTagged9 host150 tags150_4 tags150_5 tags150_6 = 5096803479226649237001600 := by decide +kernel
theorem valueTagged150_10 : bTagged10 host150 tags150_4 tags150_5 tags150_6 = 1909523506689692388864000 := by decide +kernel
theorem valueTagged150_11 : bTagged11 host150 tags150_4 tags150_5 tags150_6 = -393691626505175495155200 := by decide +kernel
theorem valueTagged150_12 : bTagged12 host150 tags150_4 tags150_5 tags150_6 = 4226024560014720446976000 := by decide +kernel
theorem valueTagged150_13 : bTagged13 host150 tags150_4 tags150_5 tags150_6 = -2372439864515201817523200 := by decide +kernel
theorem valueTagged150_14 : bTagged14 host150 tags150_4 tags150_5 tags150_6 = 0 := by decide +kernel
theorem valueTagged150_15 : bTagged15 host150 tags150_4 tags150_5 tags150_6 = 0 := by decide +kernel
theorem valueTagged150_16 : bTagged16 host150 tags150_4 tags150_5 tags150_6 = -34814240941025740492800 := by decide +kernel
theorem valueTagged150_17 : bTagged17 host150 tags150_4 tags150_5 tags150_6 = -513477799589632558541760 := by decide +kernel
theorem valueTagged150_18 : bTagged18 host150 tags150_4 tags150_5 tags150_6 = 320615532308961465307200 := by decide +kernel
theorem valueTagged150_19 : bTagged19 host150 tags150_4 tags150_5 tags150_6 = 61843994725663601592960 := by decide +kernel
end Erdos23Certificate103R1H8Core
