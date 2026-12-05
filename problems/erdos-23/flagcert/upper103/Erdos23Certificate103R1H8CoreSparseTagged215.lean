import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags215_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (13, [0, 1, 3, 6]),
  (13, [1, 3, 7, 0]),
  (11, [0, 1, 4, 5]),
  (11, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (11, [0, 1, 5, 6]),
  (3, [0, 1, 5, 7]),
  (3, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (13, [0, 2, 3, 6]),
  (13, [2, 3, 7, 0]),
  (11, [0, 2, 4, 5]),
  (11, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (11, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (3, [0, 2, 6, 7]),
  (3, [0, 4, 5, 3]),
  (3, [0, 4, 6, 3]),
  (12, [0, 3, 7, 4]),
  (3, [0, 5, 6, 3]),
  (12, [0, 3, 7, 5]),
  (12, [0, 3, 7, 6]),
  (11, [0, 4, 5, 6]),
  (3, [0, 4, 5, 7]),
  (3, [0, 4, 6, 7]),
  (3, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (11, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (1, [1, 3, 4, 5]),
  (1, [1, 3, 4, 6]),
  (3, [3, 1, 7, 4]),
  (1, [1, 3, 5, 6]),
  (3, [3, 1, 7, 5]),
  (3, [3, 1, 7, 6]),
  (0, [1, 4, 5, 6]),
  (0, [1, 4, 5, 7]),
  (0, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (1, [2, 3, 4, 5]),
  (1, [2, 3, 4, 6]),
  (3, [3, 2, 7, 4]),
  (1, [2, 3, 5, 6]),
  (3, [3, 2, 7, 5]),
  (3, [3, 2, 7, 6]),
  (0, [2, 4, 5, 6]),
  (0, [2, 4, 5, 7]),
  (0, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (1, [3, 7, 4, 5]),
  (1, [3, 7, 4, 6]),
  (1, [3, 7, 5, 6]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK215_4 : checkFootprintTags host215 4 tags215_4 = true := by decide +kernel
theorem tagLabelsOK215_4 : checkTagLabels models4 tags215_4 = true := by decide +kernel

def tags215_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [0, 3, 1, 2, 6]),
  (94, [3, 0, 1, 2, 7]),
  (75, [0, 1, 2, 4, 5]),
  (75, [0, 1, 2, 4, 6]),
  (11, [0, 1, 2, 4, 7]),
  (75, [0, 1, 2, 5, 6]),
  (11, [0, 1, 2, 5, 7]),
  (11, [0, 1, 2, 6, 7]),
  (77, [0, 1, 3, 4, 5]),
  (77, [0, 1, 3, 4, 6]),
  (86, [0, 3, 1, 7, 4]),
  (77, [0, 1, 3, 5, 6]),
  (86, [0, 3, 1, 7, 5]),
  (86, [0, 3, 1, 7, 6]),
  (75, [0, 1, 4, 5, 6]),
  (11, [0, 1, 4, 5, 7]),
  (11, [0, 1, 4, 6, 7]),
  (11, [0, 1, 5, 6, 7]),
  (77, [0, 2, 3, 4, 5]),
  (77, [0, 2, 3, 4, 6]),
  (86, [0, 3, 2, 7, 4]),
  (77, [0, 2, 3, 5, 6]),
  (86, [0, 3, 2, 7, 5]),
  (86, [0, 3, 2, 7, 6]),
  (75, [0, 2, 4, 5, 6]),
  (11, [0, 2, 4, 5, 7]),
  (11, [0, 2, 4, 6, 7]),
  (11, [0, 2, 5, 6, 7]),
  (11, [0, 4, 5, 6, 3]),
  (76, [0, 3, 7, 4, 5]),
  (76, [0, 3, 7, 4, 6]),
  (76, [0, 3, 7, 5, 6]),
  (11, [0, 4, 5, 6, 7]),
  (3, [3, 1, 2, 4, 5]),
  (3, [3, 1, 2, 4, 6]),
  (11, [3, 1, 2, 7, 4]),
  (3, [3, 1, 2, 5, 6]),
  (11, [3, 1, 2, 7, 5]),
  (11, [3, 1, 2, 7, 6]),
  (0, [1, 2, 4, 5, 6]),
  (0, [1, 2, 4, 5, 7]),
  (0, [1, 2, 4, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (1, [1, 3, 4, 5, 6]),
  (3, [3, 1, 7, 4, 5]),
  (3, [3, 1, 7, 4, 6]),
  (3, [3, 1, 7, 5, 6]),
  (0, [1, 4, 5, 6, 7]),
  (1, [2, 3, 4, 5, 6]),
  (3, [3, 2, 7, 4, 5]),
  (3, [3, 2, 7, 4, 6]),
  (3, [3, 2, 7, 5, 6]),
  (0, [2, 4, 5, 6, 7]),
  (1, [3, 7, 4, 5, 6])
]
theorem tagsOK215_5 : checkFootprintTags host215 5 tags215_5 = true := by decide +kernel
theorem tagLabelsOK215_5 : checkTagLabels models5 tags215_5 = true := by decide +kernel

def tags215_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (1118, [0, 3, 1, 2, 4, 6]),
  (1182, [0, 3, 1, 2, 7, 4]),
  (1118, [0, 3, 1, 2, 5, 6]),
  (1182, [0, 3, 1, 2, 7, 5]),
  (1182, [0, 3, 1, 2, 7, 6]),
  (1099, [0, 1, 2, 4, 5, 6]),
  (75, [0, 1, 2, 4, 5, 7]),
  (75, [0, 1, 2, 4, 6, 7]),
  (75, [0, 1, 2, 5, 6, 7]),
  (1101, [0, 1, 3, 4, 5, 6]),
  (1110, [0, 3, 1, 7, 4, 5]),
  (1110, [0, 3, 1, 7, 4, 6]),
  (1110, [0, 3, 1, 7, 5, 6]),
  (75, [0, 1, 4, 5, 6, 7]),
  (1101, [0, 2, 3, 4, 5, 6]),
  (1110, [0, 3, 2, 7, 4, 5]),
  (1110, [0, 3, 2, 7, 4, 6]),
  (1110, [0, 3, 2, 7, 5, 6]),
  (75, [0, 2, 4, 5, 6, 7]),
  (1100, [0, 3, 7, 4, 5, 6]),
  (3, [3, 1, 2, 4, 5, 6]),
  (11, [3, 1, 2, 7, 4, 5]),
  (11, [3, 1, 2, 7, 4, 6]),
  (11, [3, 1, 2, 7, 5, 6]),
  (0, [1, 2, 4, 5, 6, 7]),
  (3, [3, 1, 7, 4, 5, 6]),
  (3, [3, 2, 7, 4, 5, 6])
]
theorem tagsOK215_6 : checkFootprintTags host215 6 tags215_6 = true := by decide +kernel
theorem tagLabelsOK215_6 : checkTagLabels models6 tags215_6 = true := by decide +kernel

theorem valueTagged215_0 : bTagged0 host215 tags215_4 tags215_5 tags215_6 = 238015605888000000000000 := by decide +kernel
theorem valueTagged215_2 : bTagged2 host215 tags215_4 tags215_5 tags215_6 = 662745575520000000000000 := by decide +kernel
theorem valueTagged215_3 : bTagged3 host215 tags215_4 tags215_5 tags215_6 = 0 := by decide +kernel
theorem valueTagged215_5 : bTagged5 host215 tags215_4 tags215_5 tags215_6 = -8227723472211045972441600 := by decide +kernel
theorem valueTagged215_6 : bTagged6 host215 tags215_4 tags215_5 tags215_6 = 0 := by decide +kernel
theorem valueTagged215_7 : bTagged7 host215 tags215_4 tags215_5 tags215_6 = -824401011979848845088000 := by decide +kernel
theorem valueTagged215_8 : bTagged8 host215 tags215_4 tags215_5 tags215_6 = 1779443350482713958950400 := by decide +kernel
theorem valueTagged215_9 : bTagged9 host215 tags215_4 tags215_5 tags215_6 = 2906551162509182751225600 := by decide +kernel
theorem valueTagged215_10 : bTagged10 host215 tags215_4 tags215_5 tags215_6 = 0 := by decide +kernel
theorem valueTagged215_11 : bTagged11 host215 tags215_4 tags215_5 tags215_6 = 0 := by decide +kernel
theorem valueTagged215_12 : bTagged12 host215 tags215_4 tags215_5 tags215_6 = 0 := by decide +kernel
theorem valueTagged215_13 : bTagged13 host215 tags215_4 tags215_5 tags215_6 = 0 := by decide +kernel
theorem valueTagged215_14 : bTagged14 host215 tags215_4 tags215_5 tags215_6 = 0 := by decide +kernel
theorem valueTagged215_15 : bTagged15 host215 tags215_4 tags215_5 tags215_6 = 2299351873296562071724800 := by decide +kernel
theorem valueTagged215_16 : bTagged16 host215 tags215_4 tags215_5 tags215_6 = 1859589714409221615206400 := by decide +kernel
theorem valueTagged215_17 : bTagged17 host215 tags215_4 tags215_5 tags215_6 = -57645555458084102705280 := by decide +kernel
theorem valueTagged215_18 : bTagged18 host215 tags215_4 tags215_5 tags215_6 = -157439155792734072570240 := by decide +kernel
theorem valueTagged215_19 : bTagged19 host215 tags215_4 tags215_5 tags215_6 = 1912750170769664518885440 := by decide +kernel
end Erdos23Certificate103R1H8Core
