import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags179_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (30, [0, 3, 1, 6]),
  (13, [1, 3, 7, 0]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (1, [0, 1, 4, 7]),
  (13, [0, 1, 5, 6]),
  (13, [1, 5, 7, 0]),
  (3, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (13, [0, 6, 3, 2]),
  (12, [0, 3, 7, 2]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (13, [0, 2, 5, 6]),
  (13, [2, 5, 7, 0]),
  (3, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (13, [3, 6, 0, 4]),
  (3, [3, 4, 7, 0]),
  (3, [6, 0, 3, 5]),
  (3, [7, 3, 5, 0]),
  (13, [3, 6, 0, 7]),
  (1, [0, 6, 4, 5]),
  (1, [5, 7, 0, 4]),
  (1, [0, 6, 4, 7]),
  (12, [0, 5, 7, 6]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (3, [3, 1, 6, 2]),
  (3, [3, 1, 7, 2]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (3, [5, 1, 2, 6]),
  (11, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (13, [1, 3, 4, 5]),
  (11, [3, 1, 4, 6]),
  (11, [3, 1, 4, 7]),
  (13, [1, 3, 6, 5]),
  (30, [1, 7, 3, 5]),
  (11, [3, 1, 6, 7]),
  (1, [1, 5, 4, 6]),
  (3, [5, 1, 7, 4]),
  (0, [1, 4, 6, 7]),
  (3, [5, 1, 7, 6]),
  (13, [2, 4, 3, 5]),
  (13, [3, 4, 2, 6]),
  (13, [3, 4, 2, 7]),
  (12, [2, 3, 6, 5]),
  (13, [5, 7, 3, 2]),
  (3, [3, 6, 7, 2]),
  (3, [2, 4, 5, 6]),
  (13, [2, 5, 7, 4]),
  (1, [2, 4, 6, 7]),
  (3, [5, 2, 7, 6]),
  (3, [3, 4, 6, 5]),
  (13, [3, 7, 5, 4]),
  (11, [3, 4, 6, 7]),
  (13, [3, 7, 5, 6]),
  (1, [5, 7, 4, 6])
]
theorem tagsOK179_4 : checkFootprintTags host179 4 tags179_4 = true := by decide +kernel
theorem tagLabelsOK179_4 : checkTagLabels models4 tags179_4 = true := by decide +kernel

def tags179_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (94, [0, 3, 1, 6, 2]),
  (86, [0, 3, 1, 7, 2]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (94, [0, 5, 1, 2, 6]),
  (94, [5, 0, 1, 2, 7]),
  (11, [0, 1, 2, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (94, [3, 0, 1, 6, 4]),
  (77, [3, 1, 0, 4, 7]),
  (94, [1, 6, 0, 3, 5]),
  (94, [1, 7, 3, 5, 0]),
  (94, [3, 0, 1, 6, 7]),
  (13, [0, 1, 5, 6, 4]),
  (13, [1, 5, 7, 0, 4]),
  (3, [0, 1, 6, 4, 7]),
  (86, [0, 5, 1, 7, 6]),
  (77, [2, 4, 3, 0, 5]),
  (236, [0, 3, 4, 2, 6]),
  (86, [2, 3, 4, 7, 0]),
  (86, [2, 6, 0, 3, 5]),
  (86, [2, 7, 5, 3, 0]),
  (86, [0, 3, 6, 7, 2]),
  (77, [2, 0, 6, 4, 5]),
  (77, [2, 5, 7, 0, 4]),
  (13, [0, 2, 4, 6, 7]),
  (86, [0, 5, 2, 7, 6]),
  (13, [3, 6, 0, 4, 5]),
  (13, [3, 7, 5, 4, 0]),
  (77, [3, 6, 0, 4, 7]),
  (86, [6, 7, 3, 5, 0]),
  (12, [0, 5, 7, 6, 4]),
  (236, [1, 2, 4, 3, 5]),
  (77, [3, 4, 2, 1, 6]),
  (77, [3, 4, 2, 1, 7]),
  (86, [3, 5, 1, 2, 6]),
  (94, [5, 3, 1, 7, 2]),
  (11, [3, 1, 6, 7, 2]),
  (13, [2, 5, 1, 4, 6]),
  (77, [5, 2, 4, 1, 7]),
  (1, [2, 4, 1, 6, 7]),
  (11, [5, 1, 2, 7, 6]),
  (77, [3, 1, 5, 4, 6]),
  (94, [3, 5, 1, 7, 4]),
  (75, [3, 1, 4, 6, 7]),
  (94, [3, 5, 1, 7, 6]),
  (3, [5, 1, 7, 4, 6]),
  (86, [2, 3, 4, 6, 5]),
  (236, [2, 3, 7, 5, 4]),
  (77, [3, 4, 2, 6, 7]),
  (86, [3, 5, 7, 2, 6]),
  (13, [2, 5, 7, 4, 6]),
  (77, [3, 7, 5, 4, 6])
]
theorem tagsOK179_5 : checkFootprintTags host179 5 tags179_5 = true := by decide +kernel
theorem tagLabelsOK179_5 : checkTagLabels models5 tags179_5 = true := by decide +kernel

def tags179_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [0, 3, 4, 2, 1, 6]),
  (1260, [3, 0, 2, 4, 1, 7]),
  (3448, [0, 3, 5, 1, 2, 6]),
  (3448, [1, 2, 7, 5, 3, 0]),
  (1182, [0, 3, 1, 6, 7, 2]),
  (1197, [0, 2, 5, 1, 4, 6]),
  (1197, [2, 5, 1, 0, 7, 4]),
  (77, [0, 2, 4, 1, 6, 7]),
  (1182, [0, 5, 1, 2, 7, 6]),
  (1197, [1, 3, 6, 0, 4, 5]),
  (1197, [1, 3, 7, 5, 4, 0]),
  (1118, [3, 0, 1, 6, 4, 7]),
  (3448, [1, 6, 7, 3, 5, 0]),
  (86, [0, 5, 1, 7, 6, 4]),
  (1260, [2, 3, 6, 0, 4, 5]),
  (1260, [2, 3, 7, 5, 4, 0]),
  (1260, [3, 0, 2, 4, 6, 7]),
  (3440, [0, 3, 5, 7, 2, 6]),
  (1187, [2, 0, 5, 7, 6, 4]),
  (1187, [3, 6, 7, 5, 0, 4]),
  (1260, [3, 2, 5, 1, 4, 6]),
  (3308, [3, 5, 2, 4, 1, 7]),
  (1101, [3, 4, 2, 1, 6, 7]),
  (1182, [3, 5, 1, 7, 2, 6]),
  (77, [5, 2, 4, 1, 7, 6]),
  (1118, [3, 5, 1, 7, 4, 6]),
  (1260, [3, 2, 5, 7, 4, 6])
]
theorem tagsOK179_6 : checkFootprintTags host179 6 tags179_6 = true := by decide +kernel
theorem tagLabelsOK179_6 : checkTagLabels models6 tags179_6 = true := by decide +kernel

theorem valueTagged179_0 : bTagged0 host179 tags179_4 tags179_5 tags179_6 = 1430192333376000000000000 := by decide +kernel
theorem valueTagged179_1 : bTagged1 host179 tags179_4 tags179_5 tags179_6 = 0 := by decide +kernel
theorem valueTagged179_2 : bTagged2 host179 tags179_4 tags179_5 tags179_6 = -508053979584000000000000 := by decide +kernel
theorem valueTagged179_3 : bTagged3 host179 tags179_4 tags179_5 tags179_6 = 0 := by decide +kernel
theorem valueTagged179_4 : bTagged4 host179 tags179_4 tags179_5 tags179_6 = 0 := by decide +kernel
theorem valueTagged179_5 : bTagged5 host179 tags179_4 tags179_5 tags179_6 = 0 := by decide +kernel
theorem valueTagged179_6 : bTagged6 host179 tags179_4 tags179_5 tags179_6 = -4929350434115462469792000 := by decide +kernel
theorem valueTagged179_7 : bTagged7 host179 tags179_4 tags179_5 tags179_6 = -109841018892378942700800 := by decide +kernel
theorem valueTagged179_8 : bTagged8 host179 tags179_4 tags179_5 tags179_6 = -1614107330102748818131200 := by decide +kernel
theorem valueTagged179_9 : bTagged9 host179 tags179_4 tags179_5 tags179_6 = -796011674839740462556800 := by decide +kernel
theorem valueTagged179_10 : bTagged10 host179 tags179_4 tags179_5 tags179_6 = 0 := by decide +kernel
theorem valueTagged179_11 : bTagged11 host179 tags179_4 tags179_5 tags179_6 = 279087760612915016947200 := by decide +kernel
theorem valueTagged179_12 : bTagged12 host179 tags179_4 tags179_5 tags179_6 = 0 := by decide +kernel
theorem valueTagged179_13 : bTagged13 host179 tags179_4 tags179_5 tags179_6 = 8482872920941497119587200 := by decide +kernel
theorem valueTagged179_14 : bTagged14 host179 tags179_4 tags179_5 tags179_6 = -2007003335205144627100800 := by decide +kernel
theorem valueTagged179_15 : bTagged15 host179 tags179_4 tags179_5 tags179_6 = 0 := by decide +kernel
theorem valueTagged179_16 : bTagged16 host179 tags179_4 tags179_5 tags179_6 = 0 := by decide +kernel
theorem valueTagged179_17 : bTagged17 host179 tags179_4 tags179_5 tags179_6 = -1126759000154074553136000 := by decide +kernel
theorem valueTagged179_18 : bTagged18 host179 tags179_4 tags179_5 tags179_6 = 9649893793629927562560 := by decide +kernel
theorem valueTagged179_19 : bTagged19 host179 tags179_4 tags179_5 tags179_6 = 831166057562621713161600 := by decide +kernel
end Erdos23Certificate103R1H8Core
