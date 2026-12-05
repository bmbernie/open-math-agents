import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags311_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (11, [1, 0, 3, 4]),
  (13, [0, 1, 3, 5]),
  (13, [1, 3, 6, 0]),
  (3, [1, 0, 3, 7]),
  (13, [0, 1, 4, 5]),
  (3, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (3, [0, 1, 5, 6]),
  (13, [0, 5, 7, 1]),
  (1, [0, 1, 6, 7]),
  (11, [2, 0, 3, 4]),
  (13, [0, 2, 3, 5]),
  (13, [2, 3, 6, 0]),
  (3, [2, 0, 3, 7]),
  (13, [0, 2, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [0, 2, 5, 6]),
  (13, [0, 5, 7, 2]),
  (1, [0, 2, 6, 7]),
  (1, [0, 5, 3, 4]),
  (1, [3, 6, 0, 4]),
  (0, [0, 3, 4, 7]),
  (12, [0, 3, 6, 5]),
  (3, [5, 0, 7, 3]),
  (1, [3, 6, 0, 7]),
  (1, [0, 5, 4, 6]),
  (3, [5, 0, 7, 4]),
  (0, [0, 4, 6, 7]),
  (3, [5, 0, 7, 6]),
  (30, [1, 2, 3, 4]),
  (3, [3, 1, 2, 5]),
  (11, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (3, [4, 1, 2, 5]),
  (3, [4, 1, 2, 6]),
  (3, [4, 1, 2, 7]),
  (0, [1, 2, 5, 6]),
  (1, [5, 7, 1, 2]),
  (0, [1, 2, 6, 7]),
  (3, [1, 3, 4, 5]),
  (13, [1, 3, 6, 4]),
  (3, [1, 3, 4, 7]),
  (3, [3, 1, 6, 5]),
  (12, [1, 5, 7, 3]),
  (3, [3, 1, 6, 7]),
  (1, [1, 4, 5, 6]),
  (12, [1, 5, 7, 4]),
  (1, [1, 4, 6, 7]),
  (1, [5, 7, 1, 6]),
  (3, [2, 3, 4, 5]),
  (13, [2, 3, 6, 4]),
  (3, [2, 3, 4, 7]),
  (3, [3, 2, 6, 5]),
  (12, [2, 5, 7, 3]),
  (3, [3, 2, 6, 7]),
  (1, [2, 4, 5, 6]),
  (12, [2, 5, 7, 4]),
  (1, [2, 4, 6, 7]),
  (1, [5, 7, 2, 6]),
  (1, [3, 6, 4, 5]),
  (1, [5, 7, 3, 4]),
  (1, [3, 6, 4, 7]),
  (12, [3, 5, 7, 6]),
  (1, [5, 7, 4, 6])
]
theorem tagsOK311_4 : checkFootprintTags host311 4 tags311_4 = true := by decide +kernel
theorem tagLabelsOK311_4 : checkTagLabels models4 tags311_4 = true := by decide +kernel

def tags311_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [3, 0, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (94, [0, 4, 1, 2, 5]),
  (30, [0, 4, 1, 2, 6]),
  (30, [0, 4, 1, 2, 7]),
  (11, [0, 1, 2, 5, 6]),
  (77, [0, 5, 7, 1, 2]),
  (3, [0, 1, 2, 6, 7]),
  (77, [1, 0, 5, 3, 4]),
  (77, [1, 3, 6, 0, 4]),
  (11, [1, 0, 3, 4, 7]),
  (86, [0, 3, 1, 6, 5]),
  (86, [1, 5, 0, 7, 3]),
  (13, [1, 3, 6, 0, 7]),
  (13, [0, 1, 4, 5, 6]),
  (86, [1, 5, 0, 7, 4]),
  (3, [1, 0, 4, 6, 7]),
  (13, [0, 5, 7, 1, 6]),
  (77, [2, 0, 5, 3, 4]),
  (77, [2, 3, 6, 0, 4]),
  (11, [2, 0, 3, 4, 7]),
  (86, [0, 3, 2, 6, 5]),
  (86, [2, 5, 0, 7, 3]),
  (13, [2, 3, 6, 0, 7]),
  (13, [0, 2, 4, 5, 6]),
  (86, [2, 5, 0, 7, 4]),
  (3, [2, 0, 4, 6, 7]),
  (13, [0, 5, 7, 2, 6]),
  (12, [0, 3, 6, 5, 4]),
  (3, [5, 0, 7, 3, 4]),
  (1, [3, 6, 0, 4, 7]),
  (76, [5, 3, 6, 0, 7]),
  (3, [5, 0, 7, 4, 6]),
  (30, [1, 2, 3, 4, 5]),
  (94, [3, 4, 1, 2, 6]),
  (30, [1, 2, 3, 4, 7]),
  (11, [3, 1, 2, 6, 5]),
  (76, [3, 5, 7, 1, 2]),
  (11, [3, 1, 2, 6, 7]),
  (3, [4, 1, 2, 5, 6]),
  (76, [4, 5, 7, 1, 2]),
  (3, [4, 1, 2, 6, 7]),
  (1, [5, 7, 1, 2, 6]),
  (13, [1, 3, 6, 4, 5]),
  (76, [1, 5, 7, 3, 4]),
  (13, [1, 3, 6, 4, 7]),
  (76, [3, 5, 7, 1, 6]),
  (12, [1, 5, 7, 4, 6]),
  (13, [2, 3, 6, 4, 5]),
  (76, [2, 5, 7, 3, 4]),
  (13, [2, 3, 6, 4, 7]),
  (76, [3, 5, 7, 2, 6]),
  (12, [2, 5, 7, 4, 6]),
  (12, [3, 5, 7, 6, 4])
]
theorem tagsOK311_5 : checkFootprintTags host311 5 tags311_5 = true := by decide +kernel
theorem tagLabelsOK311_5 : checkTagLabels models5 tags311_5 = true := by decide +kernel

def tags311_6 : List (RootTag 8) := [
  (3302, [1, 2, 0, 5, 3, 4]),
  (3302, [1, 2, 3, 6, 0, 4]),
  (222, [1, 2, 0, 3, 4, 7]),
  (1182, [0, 3, 1, 2, 6, 5]),
  (3298, [0, 3, 5, 7, 1, 2]),
  (94, [3, 0, 1, 2, 6, 7]),
  (94, [0, 4, 1, 2, 5, 6]),
  (3298, [0, 4, 5, 7, 1, 2]),
  (30, [0, 4, 1, 2, 6, 7]),
  (77, [0, 5, 7, 1, 2, 6]),
  (1187, [1, 0, 3, 6, 5, 4]),
  (1110, [1, 5, 0, 7, 3, 4]),
  (77, [1, 3, 6, 0, 4, 7]),
  (1196, [3, 5, 0, 1, 7, 6]),
  (86, [1, 5, 0, 7, 4, 6]),
  (1187, [2, 0, 3, 6, 5, 4]),
  (1110, [2, 5, 0, 7, 3, 4]),
  (77, [2, 3, 6, 0, 4, 7]),
  (1196, [3, 5, 0, 2, 7, 6]),
  (86, [2, 5, 0, 7, 4, 6]),
  (76, [5, 3, 6, 0, 7, 4]),
  (94, [3, 4, 1, 2, 6, 5]),
  (3296, [1, 2, 5, 7, 3, 4]),
  (94, [3, 4, 1, 2, 6, 7]),
  (1100, [3, 5, 7, 1, 2, 6]),
  (76, [4, 5, 7, 1, 2, 6]),
  (1185, [1, 3, 5, 7, 6, 4]),
  (1185, [2, 3, 5, 7, 6, 4])
]
theorem tagsOK311_6 : checkFootprintTags host311 6 tags311_6 = true := by decide +kernel
theorem tagLabelsOK311_6 : checkTagLabels models6 tags311_6 = true := by decide +kernel

theorem valueTagged311_0 : bTagged0 host311 tags311_4 tags311_5 tags311_6 = 1216089284313600000000000 := by decide +kernel
theorem valueTagged311_1 : bTagged1 host311 tags311_4 tags311_5 tags311_6 = 0 := by decide +kernel
theorem valueTagged311_2 : bTagged2 host311 tags311_4 tags311_5 tags311_6 = -162320871744000000000000 := by decide +kernel
theorem valueTagged311_3 : bTagged3 host311 tags311_4 tags311_5 tags311_6 = 547935072883614532462080 := by decide +kernel
theorem valueTagged311_4 : bTagged4 host311 tags311_4 tags311_5 tags311_6 = 0 := by decide +kernel
theorem valueTagged311_5 : bTagged5 host311 tags311_4 tags311_5 tags311_6 = 0 := by decide +kernel
theorem valueTagged311_6 : bTagged6 host311 tags311_4 tags311_5 tags311_6 = 11200510608117651708537600 := by decide +kernel
theorem valueTagged311_7 : bTagged7 host311 tags311_4 tags311_5 tags311_6 = -9139156947938334734380800 := by decide +kernel
theorem valueTagged311_8 : bTagged8 host311 tags311_4 tags311_5 tags311_6 = 0 := by decide +kernel
theorem valueTagged311_9 : bTagged9 host311 tags311_4 tags311_5 tags311_6 = 3429677574428851840089600 := by decide +kernel
theorem valueTagged311_10 : bTagged10 host311 tags311_4 tags311_5 tags311_6 = -5961774371602376266214400 := by decide +kernel
theorem valueTagged311_11 : bTagged11 host311 tags311_4 tags311_5 tags311_6 = 0 := by decide +kernel
theorem valueTagged311_12 : bTagged12 host311 tags311_4 tags311_5 tags311_6 = -899596270520030028326400 := by decide +kernel
theorem valueTagged311_13 : bTagged13 host311 tags311_4 tags311_5 tags311_6 = 0 := by decide +kernel
theorem valueTagged311_14 : bTagged14 host311 tags311_4 tags311_5 tags311_6 = 0 := by decide +kernel
theorem valueTagged311_15 : bTagged15 host311 tags311_4 tags311_5 tags311_6 = -4426538039416423920556800 := by decide +kernel
theorem valueTagged311_16 : bTagged16 host311 tags311_4 tags311_5 tags311_6 = 2389371487622406549964800 := by decide +kernel
theorem valueTagged311_17 : bTagged17 host311 tags311_4 tags311_5 tags311_6 = 1135108653538190562891840 := by decide +kernel
theorem valueTagged311_18 : bTagged18 host311 tags311_4 tags311_5 tags311_6 = 106727510168804909238720 := by decide +kernel
theorem valueTagged311_19 : bTagged19 host311 tags311_4 tags311_5 tags311_6 = 505803854127855333096000 := by decide +kernel
end Erdos23Certificate103R1H8Core
