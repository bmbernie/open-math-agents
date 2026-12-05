import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags343_4 : List (RootTag 8) := [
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
  (13, [0, 1, 7, 6]),
  (11, [2, 0, 3, 4]),
  (11, [2, 0, 3, 5]),
  (30, [0, 3, 2, 6]),
  (3, [2, 0, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 2, 5, 6]),
  (3, [2, 0, 5, 7]),
  (3, [0, 2, 6, 7]),
  (0, [0, 3, 4, 5]),
  (3, [6, 0, 3, 4]),
  (0, [0, 3, 4, 7]),
  (3, [6, 0, 3, 5]),
  (0, [0, 3, 5, 7]),
  (3, [6, 0, 3, 7]),
  (1, [0, 6, 4, 5]),
  (0, [0, 4, 5, 7]),
  (1, [0, 6, 4, 7]),
  (1, [0, 6, 5, 7]),
  (30, [1, 2, 3, 4]),
  (30, [1, 2, 3, 5]),
  (11, [3, 1, 2, 6]),
  (13, [1, 3, 2, 7]),
  (30, [1, 2, 4, 5]),
  (3, [4, 1, 2, 6]),
  (13, [1, 4, 2, 7]),
  (3, [5, 1, 2, 6]),
  (13, [1, 5, 2, 7]),
  (1, [1, 7, 2, 6]),
  (11, [1, 3, 4, 5]),
  (13, [1, 3, 6, 4]),
  (11, [1, 3, 4, 7]),
  (13, [1, 3, 6, 5]),
  (11, [1, 3, 5, 7]),
  (13, [1, 3, 6, 7]),
  (3, [1, 4, 5, 6]),
  (11, [1, 4, 5, 7]),
  (3, [1, 4, 7, 6]),
  (3, [1, 5, 7, 6]),
  (11, [2, 3, 4, 5]),
  (13, [2, 3, 6, 4]),
  (3, [2, 3, 4, 7]),
  (13, [2, 3, 6, 5]),
  (3, [2, 3, 5, 7]),
  (3, [3, 2, 6, 7]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [2, 5, 6, 7]),
  (1, [3, 6, 4, 5]),
  (0, [3, 4, 5, 7]),
  (1, [3, 6, 4, 7]),
  (1, [3, 6, 5, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK343_4 : checkFootprintTags host343 4 tags343_4 = true := by decide +kernel
theorem tagLabelsOK343_4 : checkTagLabels models4 tags343_4 = true := by decide +kernel

def tags343_5 : List (RootTag 8) := [
  (222, [1, 2, 0, 3, 4]),
  (222, [1, 2, 0, 3, 5]),
  (222, [0, 3, 1, 2, 6]),
  (94, [1, 2, 0, 3, 7]),
  (222, [1, 2, 0, 4, 5]),
  (94, [0, 4, 1, 2, 6]),
  (94, [1, 2, 0, 4, 7]),
  (94, [0, 5, 1, 2, 6]),
  (94, [1, 2, 0, 5, 7]),
  (77, [0, 1, 7, 2, 6]),
  (75, [1, 0, 3, 4, 5]),
  (94, [1, 6, 0, 3, 4]),
  (75, [1, 0, 3, 4, 7]),
  (94, [1, 6, 0, 3, 5]),
  (75, [1, 0, 3, 5, 7]),
  (94, [1, 6, 0, 3, 7]),
  (77, [1, 0, 6, 4, 5]),
  (75, [1, 0, 4, 5, 7]),
  (77, [1, 0, 6, 4, 7]),
  (77, [1, 0, 6, 5, 7]),
  (75, [2, 0, 3, 4, 5]),
  (94, [2, 6, 0, 3, 4]),
  (11, [2, 0, 3, 4, 7]),
  (94, [2, 6, 0, 3, 5]),
  (11, [2, 0, 3, 5, 7]),
  (30, [0, 3, 2, 6, 7]),
  (77, [2, 0, 6, 4, 5]),
  (11, [2, 0, 4, 5, 7]),
  (13, [0, 2, 4, 6, 7]),
  (13, [0, 2, 5, 6, 7]),
  (3, [6, 0, 3, 4, 5]),
  (0, [0, 3, 4, 5, 7]),
  (3, [6, 0, 3, 4, 7]),
  (3, [6, 0, 3, 5, 7]),
  (1, [0, 6, 4, 5, 7]),
  (222, [1, 2, 3, 4, 5]),
  (94, [3, 4, 1, 2, 6]),
  (94, [1, 2, 3, 4, 7]),
  (94, [3, 5, 1, 2, 6]),
  (94, [1, 2, 3, 5, 7]),
  (77, [3, 1, 7, 2, 6]),
  (30, [1, 2, 4, 5, 6]),
  (94, [1, 2, 4, 5, 7]),
  (13, [1, 4, 2, 7, 6]),
  (13, [1, 5, 2, 7, 6]),
  (77, [1, 3, 6, 4, 5]),
  (75, [1, 3, 4, 5, 7]),
  (77, [1, 3, 6, 4, 7]),
  (77, [1, 3, 6, 5, 7]),
  (11, [1, 4, 5, 7, 6]),
  (77, [2, 3, 6, 4, 5]),
  (11, [2, 3, 4, 5, 7]),
  (13, [2, 3, 6, 4, 7]),
  (13, [2, 3, 6, 5, 7]),
  (3, [2, 4, 5, 6, 7]),
  (1, [3, 6, 4, 5, 7])
]
theorem tagsOK343_5 : checkFootprintTags host343 5 tags343_5 = true := by decide +kernel
theorem tagLabelsOK343_5 : checkTagLabels models5 tags343_5 = true := by decide +kernel

def tags343_6 : List (RootTag 8) := [
  (3294, [1, 2, 0, 3, 4, 5]),
  (3576, [0, 3, 4, 1, 2, 6]),
  (1246, [1, 2, 0, 3, 4, 7]),
  (3576, [0, 3, 5, 1, 2, 6]),
  (1246, [1, 2, 0, 3, 5, 7]),
  (3302, [0, 3, 1, 7, 2, 6]),
  (3302, [1, 2, 0, 6, 4, 5]),
  (1246, [1, 2, 0, 4, 5, 7]),
  (1197, [0, 1, 4, 2, 7, 6]),
  (1197, [0, 1, 5, 2, 7, 6]),
  (1118, [1, 6, 0, 3, 4, 5]),
  (1099, [1, 0, 3, 4, 5, 7]),
  (1118, [1, 6, 0, 3, 4, 7]),
  (1118, [1, 6, 0, 3, 5, 7]),
  (1101, [1, 0, 6, 4, 5, 7]),
  (1118, [2, 6, 0, 3, 4, 5]),
  (75, [2, 0, 3, 4, 5, 7]),
  (94, [2, 6, 0, 3, 4, 7]),
  (94, [2, 6, 0, 3, 5, 7]),
  (77, [2, 0, 6, 4, 5, 7]),
  (3, [6, 0, 3, 4, 5, 7]),
  (3302, [1, 2, 3, 6, 4, 5]),
  (1246, [1, 2, 3, 4, 5, 7]),
  (1197, [1, 3, 2, 4, 6, 7]),
  (1197, [1, 3, 2, 5, 6, 7]),
  (94, [1, 2, 4, 5, 7, 6]),
  (1101, [1, 3, 6, 4, 5, 7]),
  (77, [2, 3, 6, 4, 5, 7])
]
theorem tagsOK343_6 : checkFootprintTags host343 6 tags343_6 = true := by decide +kernel
theorem tagLabelsOK343_6 : checkTagLabels models6 tags343_6 = true := by decide +kernel

theorem valueTagged343_0 : bTagged0 host343 tags343_4 tags343_5 tags343_6 = 7455667463193600000000000 := by decide +kernel
theorem valueTagged343_1 : bTagged1 host343 tags343_4 tags343_5 tags343_6 = 195821371392000000000000 := by decide +kernel
theorem valueTagged343_2 : bTagged2 host343 tags343_4 tags343_5 tags343_6 = -736315515648000000000000 := by decide +kernel
theorem valueTagged343_3 : bTagged3 host343 tags343_4 tags343_5 tags343_6 = 4176172097418055574959200 := by decide +kernel
theorem valueTagged343_4 : bTagged4 host343 tags343_4 tags343_5 tags343_6 = 0 := by decide +kernel
theorem valueTagged343_5 : bTagged5 host343 tags343_4 tags343_5 tags343_6 = -2023801888900735337040000 := by decide +kernel
theorem valueTagged343_6 : bTagged6 host343 tags343_4 tags343_5 tags343_6 = -5130155606645840745600000 := by decide +kernel
theorem valueTagged343_7 : bTagged7 host343 tags343_4 tags343_5 tags343_6 = -1434381804468125887968000 := by decide +kernel
theorem valueTagged343_8 : bTagged8 host343 tags343_4 tags343_5 tags343_6 = -2751589821750703342444800 := by decide +kernel
theorem valueTagged343_9 : bTagged9 host343 tags343_4 tags343_5 tags343_6 = 0 := by decide +kernel
theorem valueTagged343_10 : bTagged10 host343 tags343_4 tags343_5 tags343_6 = -2301796832832000000000000 := by decide +kernel
theorem valueTagged343_11 : bTagged11 host343 tags343_4 tags343_5 tags343_6 = 8983242790209165022502400 := by decide +kernel
theorem valueTagged343_12 : bTagged12 host343 tags343_4 tags343_5 tags343_6 = -4759625944533542402937600 := by decide +kernel
theorem valueTagged343_13 : bTagged13 host343 tags343_4 tags343_5 tags343_6 = 422152957047325239417600 := by decide +kernel
theorem valueTagged343_14 : bTagged14 host343 tags343_4 tags343_5 tags343_6 = -878122286330540046796800 := by decide +kernel
theorem valueTagged343_15 : bTagged15 host343 tags343_4 tags343_5 tags343_6 = 0 := by decide +kernel
theorem valueTagged343_16 : bTagged16 host343 tags343_4 tags343_5 tags343_6 = -873498214195200000000000 := by decide +kernel
theorem valueTagged343_17 : bTagged17 host343 tags343_4 tags343_5 tags343_6 = -296735801926432502743680 := by decide +kernel
theorem valueTagged343_18 : bTagged18 host343 tags343_4 tags343_5 tags343_6 = 35152945564920324859200 := by decide +kernel
theorem valueTagged343_19 : bTagged19 host343 tags343_4 tags343_5 tags343_6 = -140512787651076520931520 := by decide +kernel
end Erdos23Certificate103R1H8Core
