import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags282_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (30, [0, 6, 1, 2]),
  (13, [0, 1, 7, 2]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (11, [1, 0, 3, 7]),
  (30, [0, 5, 1, 4]),
  (13, [0, 1, 6, 4]),
  (30, [0, 7, 1, 4]),
  (11, [1, 0, 5, 6]),
  (11, [1, 0, 5, 7]),
  (11, [1, 0, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (13, [0, 2, 6, 4]),
  (13, [0, 4, 7, 2]),
  (3, [2, 0, 6, 5]),
  (1, [0, 2, 5, 7]),
  (3, [2, 0, 6, 7]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (3, [4, 0, 7, 3]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (3, [4, 0, 5, 6]),
  (11, [4, 0, 5, 7]),
  (3, [4, 0, 7, 6]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (30, [1, 2, 3, 6]),
  (13, [1, 3, 2, 7]),
  (3, [5, 1, 4, 2]),
  (3, [6, 1, 2, 4]),
  (3, [7, 1, 4, 2]),
  (13, [1, 6, 2, 5]),
  (3, [1, 5, 7, 2]),
  (13, [1, 6, 2, 7]),
  (13, [1, 5, 4, 3]),
  (3, [1, 3, 6, 4]),
  (13, [1, 7, 4, 3]),
  (11, [1, 3, 5, 6]),
  (11, [1, 3, 5, 7]),
  (11, [1, 3, 6, 7]),
  (13, [1, 5, 4, 6]),
  (30, [1, 4, 5, 7]),
  (13, [1, 7, 4, 6]),
  (11, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (3, [2, 3, 6, 4]),
  (12, [2, 4, 7, 3]),
  (3, [2, 3, 6, 5]),
  (1, [2, 3, 5, 7]),
  (3, [2, 3, 6, 7]),
  (12, [2, 4, 5, 6]),
  (3, [4, 5, 7, 2]),
  (12, [2, 4, 7, 6]),
  (1, [2, 6, 5, 7]),
  (1, [4, 5, 3, 6]),
  (3, [4, 5, 7, 3]),
  (1, [4, 7, 3, 6]),
  (0, [3, 5, 6, 7]),
  (3, [4, 5, 7, 6])
]
theorem tagsOK282_4 : checkFootprintTags host282 4 tags282_4 = true := by decide +kernel
theorem tagLabelsOK282_4 : checkTagLabels models4 tags282_4 = true := by decide +kernel

def tags282_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (222, [1, 2, 0, 3, 6]),
  (94, [1, 2, 0, 3, 7]),
  (94, [0, 5, 1, 4, 2]),
  (94, [0, 6, 1, 2, 4]),
  (94, [0, 7, 1, 4, 2]),
  (94, [1, 2, 0, 6, 5]),
  (77, [1, 0, 2, 5, 7]),
  (94, [1, 2, 0, 6, 7]),
  (94, [1, 4, 0, 5, 3]),
  (77, [1, 0, 4, 3, 6]),
  (94, [1, 4, 0, 7, 3]),
  (75, [1, 0, 3, 5, 6]),
  (75, [1, 0, 3, 5, 7]),
  (75, [1, 0, 3, 6, 7]),
  (94, [1, 4, 0, 5, 6]),
  (222, [1, 4, 0, 5, 7]),
  (94, [1, 4, 0, 7, 6]),
  (75, [1, 0, 5, 6, 7]),
  (86, [2, 4, 0, 5, 3]),
  (77, [2, 0, 4, 3, 6]),
  (86, [2, 4, 0, 7, 3]),
  (11, [2, 0, 3, 6, 5]),
  (3, [2, 0, 3, 5, 7]),
  (11, [2, 0, 3, 6, 7]),
  (86, [2, 4, 0, 5, 6]),
  (77, [4, 0, 2, 5, 7]),
  (86, [2, 4, 0, 7, 6]),
  (3, [2, 0, 6, 5, 7]),
  (3, [4, 0, 5, 3, 6]),
  (11, [4, 0, 5, 7, 3]),
  (3, [4, 0, 7, 3, 6]),
  (0, [0, 3, 5, 6, 7]),
  (11, [4, 0, 5, 7, 6]),
  (86, [3, 5, 1, 4, 2]),
  (30, [1, 2, 3, 6, 4]),
  (86, [3, 7, 1, 4, 2]),
  (94, [1, 2, 3, 6, 5]),
  (77, [1, 3, 2, 5, 7]),
  (94, [1, 2, 3, 6, 7]),
  (86, [5, 6, 1, 2, 4]),
  (30, [1, 4, 5, 7, 2]),
  (86, [6, 7, 1, 4, 2]),
  (77, [1, 6, 2, 5, 7]),
  (77, [1, 5, 4, 3, 6]),
  (94, [1, 4, 5, 7, 3]),
  (77, [1, 7, 4, 3, 6]),
  (75, [1, 3, 5, 6, 7]),
  (94, [1, 4, 5, 7, 6]),
  (76, [2, 4, 5, 3, 6]),
  (76, [4, 2, 3, 5, 7]),
  (76, [2, 4, 7, 3, 6]),
  (3, [2, 3, 6, 5, 7]),
  (76, [4, 2, 6, 5, 7]),
  (3, [4, 5, 7, 3, 6])
]
theorem tagsOK282_5 : checkFootprintTags host282 5 tags282_5 = true := by decide +kernel
theorem tagLabelsOK282_5 : checkTagLabels models5 tags282_5 = true := by decide +kernel

def tags282_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (3302, [1, 2, 0, 4, 3, 6]),
  (3448, [0, 3, 7, 1, 4, 2]),
  (1246, [1, 2, 0, 3, 6, 5]),
  (1118, [1, 2, 0, 3, 5, 7]),
  (1246, [1, 2, 0, 3, 6, 7]),
  (3448, [0, 5, 6, 1, 2, 4]),
  (3302, [1, 4, 0, 2, 5, 7]),
  (3448, [0, 6, 7, 1, 4, 2]),
  (1118, [1, 2, 0, 6, 5, 7]),
  (1118, [1, 4, 0, 5, 3, 6]),
  (1246, [1, 4, 0, 5, 7, 3]),
  (1118, [1, 4, 0, 7, 3, 6]),
  (1099, [1, 0, 3, 5, 6, 7]),
  (1246, [1, 4, 0, 5, 7, 6]),
  (1110, [2, 4, 0, 5, 3, 6]),
  (1110, [4, 2, 0, 3, 5, 7]),
  (1110, [2, 4, 0, 7, 3, 6]),
  (11, [2, 0, 3, 6, 5, 7]),
  (1110, [4, 2, 0, 6, 5, 7]),
  (11, [4, 0, 5, 7, 3, 6]),
  (3298, [1, 2, 5, 4, 3, 6]),
  (3298, [1, 4, 3, 2, 5, 7]),
  (3298, [1, 2, 7, 4, 3, 6]),
  (1118, [1, 2, 3, 6, 5, 7]),
  (3298, [1, 4, 6, 2, 5, 7]),
  (1118, [1, 4, 5, 7, 3, 6]),
  (1108, [2, 4, 5, 7, 3, 6])
]
theorem tagsOK282_6 : checkFootprintTags host282 6 tags282_6 = true := by decide +kernel
theorem tagLabelsOK282_6 : checkTagLabels models6 tags282_6 = true := by decide +kernel

theorem valueTagged282_0 : bTagged0 host282 tags282_4 tags282_5 tags282_6 = 3005726690764800000000000 := by decide +kernel
theorem valueTagged282_1 : bTagged1 host282 tags282_4 tags282_5 tags282_6 = 195821371392000000000000 := by decide +kernel
theorem valueTagged282_2 : bTagged2 host282 tags282_4 tags282_5 tags282_6 = -1997041083360000000000000 := by decide +kernel
theorem valueTagged282_3 : bTagged3 host282 tags282_4 tags282_5 tags282_6 = -2032379182410574223672640 := by decide +kernel
theorem valueTagged282_4 : bTagged4 host282 tags282_4 tags282_5 tags282_6 = 0 := by decide +kernel
theorem valueTagged282_5 : bTagged5 host282 tags282_4 tags282_5 tags282_6 = -2252379997906360507392000 := by decide +kernel
theorem valueTagged282_6 : bTagged6 host282 tags282_4 tags282_5 tags282_6 = 0 := by decide +kernel
theorem valueTagged282_7 : bTagged7 host282 tags282_4 tags282_5 tags282_6 = 0 := by decide +kernel
theorem valueTagged282_8 : bTagged8 host282 tags282_4 tags282_5 tags282_6 = 244490796897261911424000 := by decide +kernel
theorem valueTagged282_9 : bTagged9 host282 tags282_4 tags282_5 tags282_6 = 0 := by decide +kernel
theorem valueTagged282_10 : bTagged10 host282 tags282_4 tags282_5 tags282_6 = -6369946773120000000000000 := by decide +kernel
theorem valueTagged282_11 : bTagged11 host282 tags282_4 tags282_5 tags282_6 = 0 := by decide +kernel
theorem valueTagged282_12 : bTagged12 host282 tags282_4 tags282_5 tags282_6 = 19487902677865194126528000 := by decide +kernel
theorem valueTagged282_13 : bTagged13 host282 tags282_4 tags282_5 tags282_6 = 0 := by decide +kernel
theorem valueTagged282_14 : bTagged14 host282 tags282_4 tags282_5 tags282_6 = 2853358842934775764684800 := by decide +kernel
theorem valueTagged282_15 : bTagged15 host282 tags282_4 tags282_5 tags282_6 = 0 := by decide +kernel
theorem valueTagged282_16 : bTagged16 host282 tags282_4 tags282_5 tags282_6 = -8743473409012157395814400 := by decide +kernel
theorem valueTagged282_17 : bTagged17 host282 tags282_4 tags282_5 tags282_6 = 631353886042669068044160 := by decide +kernel
theorem valueTagged282_18 : bTagged18 host282 tags282_4 tags282_5 tags282_6 = -2528097094138690740829440 := by decide +kernel
theorem valueTagged282_19 : bTagged19 host282 tags282_4 tags282_5 tags282_6 = -2553592426479761925423360 := by decide +kernel
end Erdos23Certificate103R1H8Core
