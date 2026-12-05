import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags349_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (30, [0, 4, 1, 2]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (13, [0, 1, 7, 2]),
  (11, [1, 0, 3, 4]),
  (11, [1, 0, 3, 5]),
  (30, [0, 3, 1, 6]),
  (11, [1, 0, 3, 7]),
  (11, [1, 0, 4, 5]),
  (13, [0, 1, 4, 6]),
  (11, [1, 0, 4, 7]),
  (13, [0, 1, 5, 6]),
  (11, [1, 0, 5, 7]),
  (30, [0, 7, 1, 6]),
  (11, [2, 0, 3, 4]),
  (11, [2, 0, 3, 5]),
  (30, [0, 3, 2, 6]),
  (3, [2, 0, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 2, 5, 6]),
  (3, [2, 0, 5, 7]),
  (13, [0, 6, 7, 2]),
  (0, [0, 3, 4, 5]),
  (3, [6, 0, 3, 4]),
  (0, [0, 3, 4, 7]),
  (3, [6, 0, 3, 5]),
  (0, [0, 3, 5, 7]),
  (11, [6, 0, 3, 7]),
  (1, [0, 6, 4, 5]),
  (0, [0, 4, 5, 7]),
  (3, [6, 0, 7, 4]),
  (3, [6, 0, 7, 5]),
  (30, [1, 2, 3, 4]),
  (30, [1, 2, 3, 5]),
  (11, [3, 1, 2, 6]),
  (13, [1, 3, 2, 7]),
  (30, [1, 2, 4, 5]),
  (3, [4, 1, 2, 6]),
  (13, [1, 4, 2, 7]),
  (3, [5, 1, 2, 6]),
  (13, [1, 5, 2, 7]),
  (3, [7, 1, 6, 2]),
  (11, [1, 3, 4, 5]),
  (13, [1, 3, 6, 4]),
  (11, [1, 3, 4, 7]),
  (13, [1, 3, 6, 5]),
  (11, [1, 3, 5, 7]),
  (30, [1, 6, 3, 7]),
  (3, [1, 4, 5, 6]),
  (11, [1, 4, 5, 7]),
  (13, [1, 7, 6, 4]),
  (13, [1, 7, 6, 5]),
  (11, [2, 3, 4, 5]),
  (13, [2, 3, 6, 4]),
  (3, [2, 3, 4, 7]),
  (13, [2, 3, 6, 5]),
  (3, [2, 3, 5, 7]),
  (13, [3, 6, 7, 2]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (12, [2, 6, 7, 4]),
  (12, [2, 6, 7, 5]),
  (1, [3, 6, 4, 5]),
  (0, [3, 4, 5, 7]),
  (3, [6, 3, 7, 4]),
  (3, [6, 3, 7, 5]),
  (1, [6, 7, 4, 5])
]
theorem tagsOK349_4 : checkFootprintTags host349 4 tags349_4 = true := by decide +kernel
theorem tagLabelsOK349_4 : checkTagLabels models4 tags349_4 = true := by decide +kernel

def tags349_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (222, [0, 3, 1, 2, 6]),
  (94, [1, 2, 0, 3, 7]),
  (222, [1, 2, 0, 4, 5]),
  (94, [0, 4, 1, 2, 6]),
  (94, [1, 2, 0, 4, 7]),
  (94, [0, 5, 1, 2, 6]),
  (94, [1, 2, 0, 5, 7]),
  (94, [0, 7, 1, 6, 2]),
  (75, [1, 0, 3, 4, 5]),
  (94, [1, 6, 0, 3, 4]),
  (75, [1, 0, 3, 4, 7]),
  (94, [1, 6, 0, 3, 5]),
  (75, [1, 0, 3, 5, 7]),
  (222, [1, 6, 0, 3, 7]),
  (77, [1, 0, 6, 4, 5]),
  (75, [1, 0, 4, 5, 7]),
  (94, [1, 6, 0, 7, 4]),
  (94, [1, 6, 0, 7, 5]),
  (75, [2, 0, 3, 4, 5]),
  (94, [2, 6, 0, 3, 4]),
  (11, [2, 0, 3, 4, 7]),
  (94, [2, 6, 0, 3, 5]),
  (11, [2, 0, 3, 5, 7]),
  (94, [6, 2, 0, 3, 7]),
  (77, [2, 0, 6, 4, 5]),
  (11, [2, 0, 4, 5, 7]),
  (86, [2, 6, 0, 7, 4]),
  (86, [2, 6, 0, 7, 5]),
  (3, [6, 0, 3, 4, 5]),
  (0, [0, 3, 4, 5, 7]),
  (11, [6, 0, 3, 7, 4]),
  (11, [6, 0, 3, 7, 5]),
  (3, [6, 0, 7, 4, 5]),
  (222, [1, 2, 3, 4, 5]),
  (94, [3, 4, 1, 2, 6]),
  (94, [1, 2, 3, 4, 7]),
  (94, [3, 5, 1, 2, 6]),
  (94, [1, 2, 3, 5, 7]),
  (94, [3, 7, 1, 6, 2]),
  (30, [1, 2, 4, 5, 6]),
  (94, [1, 2, 4, 5, 7]),
  (86, [4, 7, 1, 6, 2]),
  (86, [5, 7, 1, 6, 2]),
  (77, [1, 3, 6, 4, 5]),
  (75, [1, 3, 4, 5, 7]),
  (94, [1, 6, 3, 7, 4]),
  (94, [1, 6, 3, 7, 5]),
  (77, [1, 7, 6, 4, 5]),
  (77, [2, 3, 6, 4, 5]),
  (11, [2, 3, 4, 5, 7]),
  (86, [2, 6, 3, 7, 4]),
  (86, [2, 6, 3, 7, 5]),
  (76, [2, 6, 7, 4, 5]),
  (3, [6, 3, 7, 4, 5])
]
theorem tagsOK349_5 : checkFootprintTags host349 5 tags349_5 = true := by decide +kernel
theorem tagLabelsOK349_5 : checkTagLabels models5 tags349_5 = true := by decide +kernel

def tags349_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (3576, [0, 3, 4, 1, 2, 6]),
  (1246, [1, 2, 0, 3, 4, 7]),
  (3576, [0, 3, 5, 1, 2, 6]),
  (1246, [1, 2, 0, 3, 5, 7]),
  (3576, [0, 3, 7, 1, 6, 2]),
  (3302, [1, 2, 0, 6, 4, 5]),
  (1246, [1, 2, 0, 4, 5, 7]),
  (3448, [0, 4, 7, 1, 6, 2]),
  (3448, [0, 5, 7, 1, 6, 2]),
  (1118, [1, 6, 0, 3, 4, 5]),
  (1099, [1, 0, 3, 4, 5, 7]),
  (1246, [1, 6, 0, 3, 7, 4]),
  (1246, [1, 6, 0, 3, 7, 5]),
  (1118, [1, 6, 0, 7, 4, 5]),
  (1118, [2, 6, 0, 3, 4, 5]),
  (75, [2, 0, 3, 4, 5, 7]),
  (1182, [2, 6, 0, 3, 7, 4]),
  (1182, [2, 6, 0, 3, 7, 5]),
  (1110, [2, 6, 0, 7, 4, 5]),
  (11, [6, 0, 3, 7, 4, 5]),
  (3302, [1, 2, 3, 6, 4, 5]),
  (1246, [1, 2, 3, 4, 5, 7]),
  (3448, [1, 2, 6, 3, 7, 4]),
  (3448, [1, 2, 6, 3, 7, 5]),
  (3298, [1, 2, 7, 6, 4, 5]),
  (1118, [1, 6, 3, 7, 4, 5]),
  (1110, [2, 6, 3, 7, 4, 5])
]
theorem tagsOK349_6 : checkFootprintTags host349 6 tags349_6 = true := by decide +kernel
theorem tagLabelsOK349_6 : checkTagLabels models6 tags349_6 = true := by decide +kernel

theorem valueTagged349_0 : bTagged0 host349 tags349_4 tags349_5 tags349_6 = 1655722214208000000000000 := by decide +kernel
theorem valueTagged349_1 : bTagged1 host349 tags349_4 tags349_5 tags349_6 = 151816568832000000000000 := by decide +kernel
theorem valueTagged349_2 : bTagged2 host349 tags349_4 tags349_5 tags349_6 = -2459375793408000000000000 := by decide +kernel
theorem valueTagged349_3 : bTagged3 host349 tags349_4 tags349_5 tags349_6 = -2214492331519147626420480 := by decide +kernel
theorem valueTagged349_4 : bTagged4 host349 tags349_4 tags349_5 tags349_6 = 0 := by decide +kernel
theorem valueTagged349_5 : bTagged5 host349 tags349_4 tags349_5 tags349_6 = -1433524964444069877484800 := by decide +kernel
theorem valueTagged349_6 : bTagged6 host349 tags349_4 tags349_5 tags349_6 = 0 := by decide +kernel
theorem valueTagged349_7 : bTagged7 host349 tags349_4 tags349_5 tags349_6 = 0 := by decide +kernel
theorem valueTagged349_8 : bTagged8 host349 tags349_4 tags349_5 tags349_6 = -2137596127867816496006400 := by decide +kernel
theorem valueTagged349_9 : bTagged9 host349 tags349_4 tags349_5 tags349_6 = -259561165861944162259200 := by decide +kernel
theorem valueTagged349_10 : bTagged10 host349 tags349_4 tags349_5 tags349_6 = -5098902000192000000000000 := by decide +kernel
theorem valueTagged349_11 : bTagged11 host349 tags349_4 tags349_5 tags349_6 = 0 := by decide +kernel
theorem valueTagged349_12 : bTagged12 host349 tags349_4 tags349_5 tags349_6 = 5253744518593952044032000 := by decide +kernel
theorem valueTagged349_13 : bTagged13 host349 tags349_4 tags349_5 tags349_6 = -191099587784674760582400 := by decide +kernel
theorem valueTagged349_14 : bTagged14 host349 tags349_4 tags349_5 tags349_6 = 15267440675078773346995200 := by decide +kernel
theorem valueTagged349_15 : bTagged15 host349 tags349_4 tags349_5 tags349_6 = 0 := by decide +kernel
theorem valueTagged349_16 : bTagged16 host349 tags349_4 tags349_5 tags349_6 = -5551226716022476910553600 := by decide +kernel
theorem valueTagged349_17 : bTagged17 host349 tags349_4 tags349_5 tags349_6 = -717635505680971886586240 := by decide +kernel
theorem valueTagged349_18 : bTagged18 host349 tags349_4 tags349_5 tags349_6 = -768812359562620379038080 := by decide +kernel
theorem valueTagged349_19 : bTagged19 host349 tags349_4 tags349_5 tags349_6 = -1554661793335301956454400 := by decide +kernel
end Erdos23Certificate103R1H8Core
