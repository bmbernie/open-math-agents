import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags235_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (3, [1, 0, 3, 6]),
  (13, [1, 3, 7, 0]),
  (11, [0, 1, 4, 5]),
  (13, [0, 4, 6, 1]),
  (3, [0, 1, 4, 7]),
  (13, [0, 5, 6, 1]),
  (3, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (13, [2, 3, 7, 0]),
  (11, [0, 2, 4, 5]),
  (13, [0, 4, 6, 2]),
  (3, [0, 2, 4, 7]),
  (13, [0, 5, 6, 2]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (3, [0, 4, 5, 3]),
  (3, [4, 0, 6, 3]),
  (12, [0, 3, 7, 4]),
  (3, [5, 0, 6, 3]),
  (12, [0, 3, 7, 5]),
  (1, [3, 7, 0, 6]),
  (30, [0, 6, 4, 5]),
  (3, [0, 4, 5, 7]),
  (3, [4, 0, 6, 7]),
  (3, [5, 0, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (11, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (1, [4, 6, 1, 2]),
  (0, [1, 2, 4, 7]),
  (1, [5, 6, 1, 2]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (1, [1, 3, 4, 5]),
  (12, [1, 4, 6, 3]),
  (3, [3, 1, 7, 4]),
  (12, [1, 5, 6, 3]),
  (3, [3, 1, 7, 5]),
  (3, [3, 1, 7, 6]),
  (3, [6, 4, 5, 1]),
  (0, [1, 4, 5, 7]),
  (1, [4, 6, 1, 7]),
  (1, [5, 6, 1, 7]),
  (1, [2, 3, 4, 5]),
  (12, [2, 4, 6, 3]),
  (3, [3, 2, 7, 4]),
  (12, [2, 5, 6, 3]),
  (3, [3, 2, 7, 5]),
  (3, [3, 2, 7, 6]),
  (3, [6, 4, 5, 2]),
  (0, [2, 4, 5, 7]),
  (1, [4, 6, 2, 7]),
  (1, [5, 6, 2, 7]),
  (3, [6, 4, 5, 3]),
  (1, [3, 7, 4, 5]),
  (12, [3, 4, 6, 7]),
  (12, [3, 5, 6, 7]),
  (3, [6, 4, 5, 7])
]
theorem tagsOK235_4 : checkFootprintTags host235 4 tags235_4 = true := by decide +kernel
theorem tagLabelsOK235_4 : checkTagLabels models4 tags235_4 = true := by decide +kernel

def tags235_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (94, [3, 0, 1, 2, 7]),
  (75, [0, 1, 2, 4, 5]),
  (77, [0, 4, 6, 1, 2]),
  (11, [0, 1, 2, 4, 7]),
  (77, [0, 5, 6, 1, 2]),
  (11, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (77, [0, 1, 3, 4, 5]),
  (86, [1, 4, 0, 6, 3]),
  (86, [0, 3, 1, 7, 4]),
  (86, [1, 5, 0, 6, 3]),
  (86, [0, 3, 1, 7, 5]),
  (13, [1, 3, 7, 0, 6]),
  (94, [0, 6, 4, 5, 1]),
  (11, [0, 1, 4, 5, 7]),
  (13, [0, 4, 6, 1, 7]),
  (13, [0, 5, 6, 1, 7]),
  (77, [0, 2, 3, 4, 5]),
  (86, [2, 4, 0, 6, 3]),
  (86, [0, 3, 2, 7, 4]),
  (86, [2, 5, 0, 6, 3]),
  (86, [0, 3, 2, 7, 5]),
  (13, [2, 3, 7, 0, 6]),
  (94, [0, 6, 4, 5, 2]),
  (11, [0, 2, 4, 5, 7]),
  (13, [0, 4, 6, 2, 7]),
  (13, [0, 5, 6, 2, 7]),
  (30, [0, 6, 4, 5, 3]),
  (76, [0, 3, 7, 4, 5]),
  (76, [4, 3, 7, 0, 6]),
  (76, [5, 3, 7, 0, 6]),
  (30, [0, 6, 4, 5, 7]),
  (3, [3, 1, 2, 4, 5]),
  (76, [3, 4, 6, 1, 2]),
  (11, [3, 1, 2, 7, 4]),
  (76, [3, 5, 6, 1, 2]),
  (11, [3, 1, 2, 7, 5]),
  (11, [3, 1, 2, 7, 6]),
  (3, [6, 4, 5, 1, 2]),
  (0, [1, 2, 4, 5, 7]),
  (1, [4, 6, 1, 2, 7]),
  (1, [5, 6, 1, 2, 7]),
  (76, [6, 1, 3, 4, 5]),
  (3, [3, 1, 7, 4, 5]),
  (76, [3, 4, 6, 1, 7]),
  (76, [3, 5, 6, 1, 7]),
  (3, [6, 4, 5, 1, 7]),
  (76, [6, 2, 3, 4, 5]),
  (3, [3, 2, 7, 4, 5]),
  (76, [3, 4, 6, 2, 7]),
  (76, [3, 5, 6, 2, 7]),
  (3, [6, 4, 5, 2, 7]),
  (76, [6, 3, 7, 4, 5])
]
theorem tagsOK235_5 : checkFootprintTags host235 5 tags235_5 = true := by decide +kernel
theorem tagLabelsOK235_5 : checkTagLabels models5 tags235_5 = true := by decide +kernel

def tags235_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (3298, [0, 3, 4, 6, 1, 2]),
  (1182, [0, 3, 1, 2, 7, 4]),
  (3298, [0, 3, 5, 6, 1, 2]),
  (1182, [0, 3, 1, 2, 7, 5]),
  (94, [3, 0, 1, 2, 7, 6]),
  (1118, [0, 6, 4, 5, 1, 2]),
  (75, [0, 1, 2, 4, 5, 7]),
  (77, [0, 4, 6, 1, 2, 7]),
  (77, [0, 5, 6, 1, 2, 7]),
  (3298, [0, 6, 1, 3, 4, 5]),
  (1110, [0, 3, 1, 7, 4, 5]),
  (1196, [3, 4, 0, 1, 6, 7]),
  (1196, [3, 5, 0, 1, 6, 7]),
  (94, [0, 6, 4, 5, 1, 7]),
  (3298, [0, 6, 2, 3, 4, 5]),
  (1110, [0, 3, 2, 7, 4, 5]),
  (1196, [3, 4, 0, 2, 6, 7]),
  (1196, [3, 5, 0, 2, 6, 7]),
  (94, [0, 6, 4, 5, 2, 7]),
  (3296, [0, 6, 3, 7, 4, 5]),
  (1108, [3, 6, 4, 5, 1, 2]),
  (11, [3, 1, 2, 7, 4, 5]),
  (1100, [3, 4, 6, 1, 2, 7]),
  (1100, [3, 5, 6, 1, 2, 7]),
  (3, [6, 4, 5, 1, 2, 7]),
  (1108, [3, 6, 4, 5, 1, 7]),
  (1108, [3, 6, 4, 5, 2, 7])
]
theorem tagsOK235_6 : checkFootprintTags host235 6 tags235_6 = true := by decide +kernel
theorem tagLabelsOK235_6 : checkTagLabels models6 tags235_6 = true := by decide +kernel

theorem valueTagged235_0 : bTagged0 host235 tags235_4 tags235_5 tags235_6 = -1716923642803200000000000 := by decide +kernel
theorem valueTagged235_1 : bTagged1 host235 tags235_4 tags235_5 tags235_6 = 283830976512000000000000 := by decide +kernel
theorem valueTagged235_2 : bTagged2 host235 tags235_4 tags235_5 tags235_6 = -277150374048000000000000 := by decide +kernel
theorem valueTagged235_3 : bTagged3 host235 tags235_4 tags235_5 tags235_6 = 0 := by decide +kernel
theorem valueTagged235_4 : bTagged4 host235 tags235_4 tags235_5 tags235_6 = 0 := by decide +kernel
theorem valueTagged235_5 : bTagged5 host235 tags235_4 tags235_5 tags235_6 = -1206613373768638082966400 := by decide +kernel
theorem valueTagged235_6 : bTagged6 host235 tags235_4 tags235_5 tags235_6 = -13189497816356452541606400 := by decide +kernel
theorem valueTagged235_7 : bTagged7 host235 tags235_4 tags235_5 tags235_6 = 2531385339714173728281600 := by decide +kernel
theorem valueTagged235_8 : bTagged8 host235 tags235_4 tags235_5 tags235_6 = 17088032339494505165548800 := by decide +kernel
theorem valueTagged235_9 : bTagged9 host235 tags235_4 tags235_5 tags235_6 = -727122264756023472134400 := by decide +kernel
theorem valueTagged235_10 : bTagged10 host235 tags235_4 tags235_5 tags235_6 = -6112361932097344305753600 := by decide +kernel
theorem valueTagged235_11 : bTagged11 host235 tags235_4 tags235_5 tags235_6 = 0 := by decide +kernel
theorem valueTagged235_12 : bTagged12 host235 tags235_4 tags235_5 tags235_6 = 437100619303609601817600 := by decide +kernel
theorem valueTagged235_13 : bTagged13 host235 tags235_4 tags235_5 tags235_6 = 0 := by decide +kernel
theorem valueTagged235_14 : bTagged14 host235 tags235_4 tags235_5 tags235_6 = 0 := by decide +kernel
theorem valueTagged235_15 : bTagged15 host235 tags235_4 tags235_5 tags235_6 = 5162977367390653953120000 := by decide +kernel
theorem valueTagged235_16 : bTagged16 host235 tags235_4 tags235_5 tags235_6 = -1857026349762347235686400 := by decide +kernel
theorem valueTagged235_17 : bTagged17 host235 tags235_4 tags235_5 tags235_6 = -75197421956655661975680 := by decide +kernel
theorem valueTagged235_18 : bTagged18 host235 tags235_4 tags235_5 tags235_6 = -1725623853956361016320 := by decide +kernel
theorem valueTagged235_19 : bTagged19 host235 tags235_4 tags235_5 tags235_6 = -397986444903206483703360 := by decide +kernel
end Erdos23Certificate103R1H8Core
