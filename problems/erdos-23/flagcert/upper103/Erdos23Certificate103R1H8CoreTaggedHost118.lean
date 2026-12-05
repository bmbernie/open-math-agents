import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags118_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (11, [0, 1, 2, 5]),
  (11, [0, 1, 2, 6]),
  (13, [0, 1, 7, 2]),
  (13, [1, 3, 4, 0]),
  (13, [0, 1, 3, 5]),
  (13, [0, 1, 3, 6]),
  (11, [1, 0, 3, 7]),
  (3, [0, 1, 5, 4]),
  (3, [0, 1, 6, 4]),
  (3, [1, 0, 7, 4]),
  (11, [0, 1, 5, 6]),
  (13, [0, 1, 7, 5]),
  (13, [0, 1, 7, 6]),
  (13, [2, 4, 3, 0]),
  (3, [0, 2, 5, 3]),
  (3, [0, 2, 6, 3]),
  (1, [0, 2, 3, 7]),
  (13, [0, 2, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (11, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (3, [0, 2, 6, 7]),
  (12, [0, 3, 4, 5]),
  (12, [0, 3, 4, 6]),
  (1, [3, 4, 0, 7]),
  (3, [0, 5, 6, 3]),
  (1, [0, 5, 3, 7]),
  (1, [0, 6, 3, 7]),
  (3, [0, 5, 6, 4]),
  (1, [0, 5, 4, 7]),
  (1, [0, 6, 4, 7]),
  (3, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (1, [1, 3, 2, 5]),
  (1, [1, 3, 2, 6]),
  (3, [1, 3, 7, 2]),
  (1, [2, 4, 1, 5]),
  (1, [2, 4, 1, 6]),
  (12, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (1, [1, 7, 2, 5]),
  (1, [1, 7, 2, 6]),
  (3, [3, 1, 4, 5]),
  (3, [3, 1, 4, 6]),
  (13, [1, 3, 4, 7]),
  (1, [1, 3, 5, 6]),
  (3, [1, 3, 7, 5]),
  (3, [1, 3, 7, 6]),
  (0, [1, 4, 5, 6]),
  (1, [1, 7, 4, 5]),
  (1, [1, 7, 4, 6]),
  (1, [1, 7, 5, 6]),
  (3, [4, 2, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (0, [2, 3, 5, 6]),
  (0, [2, 3, 5, 7]),
  (0, [2, 3, 6, 7]),
  (1, [2, 4, 5, 6]),
  (1, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (1, [3, 4, 5, 6]),
  (1, [3, 4, 5, 7]),
  (1, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK118_4 : checkFootprintTags host118 4 tags118_4 = true := by decide +kernel
theorem tagLabelsOK118_4 : checkTagLabels models4 tags118_4 = true := by decide +kernel

def tags118_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (77, [0, 1, 3, 2, 5]),
  (77, [0, 1, 3, 2, 6]),
  (77, [1, 0, 2, 3, 7]),
  (77, [0, 2, 4, 1, 5]),
  (77, [0, 2, 4, 1, 6]),
  (86, [1, 2, 0, 4, 7]),
  (75, [0, 1, 2, 5, 6]),
  (77, [0, 1, 7, 2, 5]),
  (77, [0, 1, 7, 2, 6]),
  (86, [0, 3, 1, 4, 5]),
  (86, [0, 3, 1, 4, 6]),
  (77, [1, 3, 4, 0, 7]),
  (77, [0, 1, 3, 5, 6]),
  (77, [1, 0, 5, 3, 7]),
  (77, [1, 0, 6, 3, 7]),
  (11, [0, 1, 5, 6, 4]),
  (13, [0, 1, 7, 5, 4]),
  (13, [0, 1, 7, 6, 4]),
  (77, [0, 1, 7, 5, 6]),
  (86, [0, 4, 2, 3, 5]),
  (86, [0, 4, 2, 3, 6]),
  (13, [2, 4, 3, 0, 7]),
  (11, [0, 2, 5, 6, 3]),
  (3, [0, 2, 5, 3, 7]),
  (3, [0, 2, 6, 3, 7]),
  (77, [0, 2, 4, 5, 6]),
  (13, [0, 2, 4, 5, 7]),
  (13, [0, 2, 4, 6, 7]),
  (11, [0, 2, 5, 6, 7]),
  (76, [0, 3, 4, 5, 6]),
  (12, [0, 3, 4, 5, 7]),
  (12, [0, 3, 4, 6, 7]),
  (3, [0, 5, 6, 3, 7]),
  (3, [0, 5, 6, 4, 7]),
  (13, [3, 4, 2, 1, 5]),
  (13, [3, 4, 2, 1, 6]),
  (86, [1, 4, 3, 2, 7]),
  (1, [1, 3, 2, 5, 6]),
  (3, [1, 3, 7, 2, 5]),
  (3, [1, 3, 7, 2, 6]),
  (1, [2, 4, 1, 5, 6]),
  (12, [1, 2, 4, 7, 5]),
  (12, [1, 2, 4, 7, 6]),
  (1, [1, 7, 2, 5, 6]),
  (3, [3, 1, 4, 5, 6]),
  (13, [1, 3, 4, 7, 5]),
  (13, [1, 3, 4, 7, 6]),
  (3, [1, 3, 7, 5, 6]),
  (1, [1, 7, 4, 5, 6]),
  (3, [4, 2, 3, 5, 6]),
  (3, [4, 2, 3, 5, 7]),
  (3, [4, 2, 3, 6, 7]),
  (0, [2, 3, 5, 6, 7]),
  (1, [2, 4, 5, 6, 7]),
  (1, [3, 4, 5, 6, 7])
]
theorem tagsOK118_5 : checkFootprintTags host118 5 tags118_5 = true := by decide +kernel
theorem tagLabelsOK118_5 : checkTagLabels models5 tags118_5 = true := by decide +kernel

def tags118_6 : List (RootTag 8) := [
  (1260, [0, 3, 4, 2, 1, 5]),
  (1260, [0, 3, 4, 2, 1, 6]),
  (1260, [1, 2, 4, 3, 0, 7]),
  (1101, [0, 1, 3, 2, 5, 6]),
  (1109, [0, 1, 3, 7, 2, 5]),
  (1109, [0, 1, 3, 7, 2, 6]),
  (1101, [0, 2, 4, 1, 5, 6]),
  (1187, [0, 1, 2, 4, 7, 5]),
  (1187, [0, 1, 2, 4, 7, 6]),
  (1101, [0, 1, 7, 2, 5, 6]),
  (1110, [0, 3, 1, 4, 5, 6]),
  (1187, [1, 0, 3, 4, 5, 7]),
  (1187, [1, 0, 3, 4, 6, 7]),
  (1109, [0, 1, 3, 7, 5, 6]),
  (77, [0, 1, 7, 5, 6, 4]),
  (1110, [0, 4, 2, 3, 5, 6]),
  (86, [0, 4, 2, 3, 5, 7]),
  (86, [0, 4, 2, 3, 6, 7]),
  (11, [0, 2, 5, 6, 3, 7]),
  (77, [0, 2, 4, 5, 6, 7]),
  (76, [0, 3, 4, 5, 6, 7]),
  (13, [3, 4, 2, 1, 5, 6]),
  (86, [1, 4, 3, 2, 7, 5]),
  (86, [1, 4, 3, 2, 7, 6]),
  (3, [1, 3, 7, 2, 5, 6]),
  (12, [1, 2, 4, 7, 5, 6]),
  (13, [1, 3, 4, 7, 5, 6]),
  (3, [4, 2, 3, 5, 6, 7])
]
theorem tagsOK118_6 : checkFootprintTags host118 6 tags118_6 = true := by decide +kernel
theorem tagLabelsOK118_6 : checkTagLabels models6 tags118_6 = true := by decide +kernel

theorem valueTagged118_0 : bTagged0 host118 tags118_4 tags118_5 tags118_6 = -4792433696755200000000000 := by decide +kernel
theorem valueTagged118_1 : bTagged1 host118 tags118_4 tags118_5 tags118_6 = -46205042688000000000000 := by decide +kernel
theorem valueTagged118_2 : bTagged2 host118 tags118_4 tags118_5 tags118_6 = -105945367392000000000000 := by decide +kernel
theorem valueTagged118_3 : bTagged3 host118 tags118_4 tags118_5 tags118_6 = 0 := by decide +kernel
theorem valueTagged118_4 : bTagged4 host118 tags118_4 tags118_5 tags118_6 = 0 := by decide +kernel
theorem valueTagged118_5 : bTagged5 host118 tags118_4 tags118_5 tags118_6 = 2138604071591124442348800 := by decide +kernel
theorem valueTagged118_6 : bTagged6 host118 tags118_4 tags118_5 tags118_6 = 2166754156062522034118400 := by decide +kernel
theorem valueTagged118_7 : bTagged7 host118 tags118_4 tags118_5 tags118_6 = 4667144057429223704083200 := by decide +kernel
theorem valueTagged118_8 : bTagged8 host118 tags118_4 tags118_5 tags118_6 = 4969217064091566418300800 := by decide +kernel
theorem valueTagged118_9 : bTagged9 host118 tags118_4 tags118_5 tags118_6 = -1184200114774534021497600 := by decide +kernel
theorem valueTagged118_10 : bTagged10 host118 tags118_4 tags118_5 tags118_6 = 0 := by decide +kernel
theorem valueTagged118_11 : bTagged11 host118 tags118_4 tags118_5 tags118_6 = 2976961687594847754393600 := by decide +kernel
theorem valueTagged118_12 : bTagged12 host118 tags118_4 tags118_5 tags118_6 = 0 := by decide +kernel
theorem valueTagged118_13 : bTagged13 host118 tags118_4 tags118_5 tags118_6 = 0 := by decide +kernel
theorem valueTagged118_14 : bTagged14 host118 tags118_4 tags118_5 tags118_6 = 0 := by decide +kernel
theorem valueTagged118_15 : bTagged15 host118 tags118_4 tags118_5 tags118_6 = -9876257333455065320808000 := by decide +kernel
theorem valueTagged118_16 : bTagged16 host118 tags118_4 tags118_5 tags118_6 = -826339530362610086496000 := by decide +kernel
theorem valueTagged118_17 : bTagged17 host118 tags118_4 tags118_5 tags118_6 = 1502638250421952215257280 := by decide +kernel
theorem valueTagged118_18 : bTagged18 host118 tags118_4 tags118_5 tags118_6 = 521240010999814462933440 := by decide +kernel
theorem valueTagged118_19 : bTagged19 host118 tags118_4 tags118_5 tags118_6 = -2169316042821129370896000 := by decide +kernel
end Erdos23Certificate103R1H8Core
