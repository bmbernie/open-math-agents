import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags164_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (30, [0, 6, 1, 2]),
  (11, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (30, [0, 3, 1, 7]),
  (3, [1, 0, 5, 4]),
  (3, [1, 0, 6, 4]),
  (3, [0, 1, 7, 4]),
  (11, [1, 0, 5, 6]),
  (13, [0, 1, 5, 7]),
  (13, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (3, [2, 0, 6, 3]),
  (13, [0, 7, 3, 2]),
  (11, [2, 0, 4, 5]),
  (11, [2, 0, 4, 6]),
  (13, [0, 2, 4, 7]),
  (11, [2, 0, 5, 6]),
  (13, [0, 2, 5, 7]),
  (13, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (1, [3, 4, 0, 6]),
  (13, [3, 7, 0, 4]),
  (0, [0, 3, 5, 6]),
  (3, [7, 0, 3, 5]),
  (3, [7, 0, 3, 6]),
  (0, [0, 4, 5, 6]),
  (1, [0, 7, 4, 5]),
  (1, [0, 7, 4, 6]),
  (1, [0, 7, 5, 6]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (13, [1, 6, 2, 3]),
  (3, [3, 1, 7, 2]),
  (13, [2, 5, 1, 4]),
  (13, [2, 6, 1, 4]),
  (1, [2, 4, 1, 7]),
  (30, [1, 2, 5, 6]),
  (3, [5, 1, 2, 7]),
  (3, [6, 1, 2, 7]),
  (13, [1, 3, 4, 5]),
  (13, [1, 3, 4, 6]),
  (11, [3, 1, 4, 7]),
  (11, [1, 3, 5, 6]),
  (13, [1, 3, 7, 5]),
  (13, [1, 3, 7, 6]),
  (3, [1, 5, 6, 4]),
  (1, [1, 5, 4, 7]),
  (1, [1, 6, 4, 7]),
  (3, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (13, [2, 4, 3, 6]),
  (13, [3, 4, 2, 7]),
  (3, [2, 5, 6, 3]),
  (12, [2, 3, 7, 5]),
  (12, [2, 3, 7, 6]),
  (11, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (3, [2, 4, 6, 7]),
  (3, [2, 5, 6, 7]),
  (1, [3, 4, 5, 6]),
  (3, [3, 4, 7, 5]),
  (3, [3, 4, 7, 6]),
  (1, [3, 7, 5, 6]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK164_4 : checkFootprintTags host164 4 tags164_4 = true := by decide +kernel
theorem tagLabelsOK164_4 : checkTagLabels models4 tags164_4 = true := by decide +kernel

def tags164_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (94, [1, 2, 0, 6, 3]),
  (94, [0, 3, 1, 7, 2]),
  (94, [2, 1, 0, 5, 4]),
  (94, [2, 1, 0, 6, 4]),
  (77, [0, 2, 4, 1, 7]),
  (222, [1, 2, 0, 5, 6]),
  (94, [0, 5, 1, 2, 7]),
  (94, [0, 6, 1, 2, 7]),
  (77, [1, 3, 4, 0, 5]),
  (77, [1, 3, 4, 0, 6]),
  (94, [3, 0, 1, 7, 4]),
  (75, [1, 0, 3, 5, 6]),
  (94, [1, 7, 0, 3, 5]),
  (94, [1, 7, 0, 3, 6]),
  (11, [1, 0, 5, 6, 4]),
  (13, [0, 1, 5, 7, 4]),
  (13, [0, 1, 6, 7, 4]),
  (77, [1, 0, 7, 5, 6]),
  (77, [2, 4, 3, 0, 5]),
  (77, [2, 4, 3, 0, 6]),
  (236, [0, 3, 4, 2, 7]),
  (11, [2, 0, 5, 6, 3]),
  (86, [2, 7, 0, 3, 5]),
  (86, [2, 7, 0, 3, 6]),
  (75, [2, 0, 4, 5, 6]),
  (77, [2, 0, 7, 4, 5]),
  (77, [2, 0, 7, 4, 6]),
  (77, [2, 0, 7, 5, 6]),
  (1, [3, 4, 0, 5, 6]),
  (13, [3, 7, 0, 4, 5]),
  (13, [3, 7, 0, 4, 6]),
  (3, [7, 0, 3, 5, 6]),
  (1, [0, 7, 4, 5, 6]),
  (236, [1, 2, 4, 3, 5]),
  (236, [1, 2, 4, 3, 6]),
  (77, [3, 4, 2, 1, 7]),
  (94, [1, 2, 5, 6, 3]),
  (86, [3, 5, 1, 2, 7]),
  (86, [3, 6, 1, 2, 7]),
  (94, [2, 1, 5, 6, 4]),
  (13, [2, 5, 1, 4, 7]),
  (13, [2, 6, 1, 4, 7]),
  (30, [1, 2, 5, 6, 7]),
  (77, [1, 3, 4, 5, 6]),
  (77, [3, 1, 5, 4, 7]),
  (77, [3, 1, 6, 4, 7]),
  (77, [1, 3, 7, 5, 6]),
  (3, [1, 5, 6, 4, 7]),
  (77, [2, 4, 3, 5, 6]),
  (86, [2, 3, 4, 7, 5]),
  (86, [2, 3, 4, 7, 6]),
  (76, [2, 3, 7, 5, 6]),
  (11, [2, 4, 5, 6, 7]),
  (3, [3, 4, 7, 5, 6])
]
theorem tagsOK164_5 : checkFootprintTags host164 5 tags164_5 = true := by decide +kernel
theorem tagLabelsOK164_5 : checkTagLabels models5 tags164_5 = true := by decide +kernel

def tags164_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [1, 2, 4, 3, 0, 6]),
  (3308, [0, 3, 4, 2, 1, 7]),
  (1246, [1, 2, 0, 5, 6, 3]),
  (3448, [0, 3, 5, 1, 2, 7]),
  (3448, [0, 3, 6, 1, 2, 7]),
  (1246, [2, 1, 0, 5, 6, 4]),
  (1197, [0, 2, 5, 1, 4, 7]),
  (1197, [0, 2, 6, 1, 4, 7]),
  (3302, [1, 2, 0, 7, 5, 6]),
  (1101, [1, 3, 4, 0, 5, 6]),
  (1197, [1, 3, 7, 0, 4, 5]),
  (1197, [1, 3, 7, 0, 4, 6]),
  (1118, [1, 7, 0, 3, 5, 6]),
  (77, [1, 0, 7, 5, 6, 4]),
  (1101, [2, 4, 3, 0, 5, 6]),
  (1260, [2, 3, 7, 0, 4, 5]),
  (1260, [2, 3, 7, 0, 4, 6]),
  (1110, [2, 7, 0, 3, 5, 6]),
  (1101, [2, 0, 7, 4, 5, 6]),
  (13, [3, 7, 0, 4, 5, 6]),
  (3308, [1, 2, 4, 3, 5, 6]),
  (1260, [3, 2, 5, 1, 4, 7]),
  (1260, [3, 2, 6, 1, 4, 7]),
  (3298, [1, 2, 3, 7, 5, 6]),
  (94, [2, 1, 5, 6, 4, 7]),
  (1109, [1, 3, 4, 7, 5, 6]),
  (1110, [2, 3, 4, 7, 5, 6])
]
theorem tagsOK164_6 : checkFootprintTags host164 6 tags164_6 = true := by decide +kernel
theorem tagLabelsOK164_6 : checkTagLabels models6 tags164_6 = true := by decide +kernel

theorem valueTagged164_0 : bTagged0 host164 tags164_4 tags164_5 tags164_6 = 2694262974451200000000000 := by decide +kernel
theorem valueTagged164_1 : bTagged1 host164 tags164_4 tags164_5 tags164_6 = 0 := by decide +kernel
theorem valueTagged164_2 : bTagged2 host164 tags164_4 tags164_5 tags164_6 = -630651381696000000000000 := by decide +kernel
theorem valueTagged164_3 : bTagged3 host164 tags164_4 tags164_5 tags164_6 = -1016189591205287111836320 := by decide +kernel
theorem valueTagged164_4 : bTagged4 host164 tags164_4 tags164_5 tags164_6 = 0 := by decide +kernel
theorem valueTagged164_5 : bTagged5 host164 tags164_4 tags164_5 tags164_6 = 0 := by decide +kernel
theorem valueTagged164_6 : bTagged6 host164 tags164_4 tags164_5 tags164_6 = 3256488294594331273430400 := by decide +kernel
theorem valueTagged164_7 : bTagged7 host164 tags164_4 tags164_5 tags164_6 = -2204288155493810216870400 := by decide +kernel
theorem valueTagged164_8 : bTagged8 host164 tags164_4 tags164_5 tags164_6 = -4449544219043262057153600 := by decide +kernel
theorem valueTagged164_9 : bTagged9 host164 tags164_4 tags164_5 tags164_6 = 0 := by decide +kernel
theorem valueTagged164_10 : bTagged10 host164 tags164_4 tags164_5 tags164_6 = -815216103072000000000000 := by decide +kernel
theorem valueTagged164_11 : bTagged11 host164 tags164_4 tags164_5 tags164_6 = -7240887628453077872544000 := by decide +kernel
theorem valueTagged164_12 : bTagged12 host164 tags164_4 tags164_5 tags164_6 = 6832828500627295799136000 := by decide +kernel
theorem valueTagged164_13 : bTagged13 host164 tags164_4 tags164_5 tags164_6 = 4432146816831225755328000 := by decide +kernel
theorem valueTagged164_14 : bTagged14 host164 tags164_4 tags164_5 tags164_6 = 1189280728758347915616000 := by decide +kernel
theorem valueTagged164_15 : bTagged15 host164 tags164_4 tags164_5 tags164_6 = 0 := by decide +kernel
theorem valueTagged164_16 : bTagged16 host164 tags164_4 tags164_5 tags164_6 = -825504062144447906496000 := by decide +kernel
theorem valueTagged164_17 : bTagged17 host164 tags164_4 tags164_5 tags164_6 = -888645857976666518721600 := by decide +kernel
theorem valueTagged164_18 : bTagged18 host164 tags164_4 tags164_5 tags164_6 = -343350426463926690082560 := by decide +kernel
theorem valueTagged164_19 : bTagged19 host164 tags164_4 tags164_5 tags164_6 = -48995181264338918182080 := by decide +kernel
end Erdos23Certificate103R1H8Core
