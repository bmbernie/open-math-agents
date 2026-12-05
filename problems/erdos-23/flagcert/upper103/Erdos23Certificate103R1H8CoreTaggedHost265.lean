import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags265_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (13, [1, 3, 7, 0]),
  (30, [0, 5, 1, 4]),
  (11, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (13, [0, 1, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (13, [0, 2, 3, 6]),
  (13, [2, 3, 7, 0]),
  (13, [0, 4, 5, 2]),
  (11, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (3, [0, 2, 6, 5]),
  (1, [0, 2, 5, 7]),
  (3, [0, 2, 6, 7]),
  (3, [4, 0, 5, 3]),
  (3, [0, 4, 6, 3]),
  (12, [0, 3, 7, 4]),
  (1, [0, 6, 3, 5]),
  (1, [3, 7, 0, 5]),
  (12, [0, 3, 7, 6]),
  (13, [0, 4, 5, 6]),
  (3, [4, 0, 5, 7]),
  (3, [0, 4, 6, 7]),
  (1, [0, 6, 5, 7]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (3, [3, 1, 2, 6]),
  (11, [3, 1, 2, 7]),
  (3, [5, 1, 4, 2]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (1, [1, 5, 2, 6]),
  (1, [1, 5, 2, 7]),
  (0, [1, 2, 6, 7]),
  (13, [1, 5, 4, 3]),
  (1, [1, 3, 4, 6]),
  (3, [3, 1, 7, 4]),
  (3, [1, 3, 5, 6]),
  (13, [1, 3, 7, 5]),
  (3, [3, 1, 7, 6]),
  (3, [5, 1, 4, 6]),
  (3, [5, 1, 4, 7]),
  (0, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (1, [2, 3, 4, 6]),
  (3, [3, 2, 7, 4]),
  (1, [2, 3, 5, 6]),
  (3, [3, 2, 7, 5]),
  (3, [3, 2, 7, 6]),
  (1, [4, 5, 2, 6]),
  (1, [4, 5, 2, 7]),
  (0, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (1, [4, 5, 3, 6]),
  (12, [3, 4, 5, 7]),
  (1, [3, 7, 4, 6]),
  (1, [3, 7, 5, 6]),
  (1, [4, 5, 6, 7])
]
theorem tagsOK265_4 : checkFootprintTags host265 4 tags265_4 = true := by decide +kernel
theorem tagLabelsOK265_4 : checkTagLabels models4 tags265_4 = true := by decide +kernel

def tags265_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (94, [0, 3, 1, 2, 6]),
  (94, [3, 0, 1, 2, 7]),
  (94, [0, 5, 1, 4, 2]),
  (75, [0, 1, 2, 4, 6]),
  (11, [0, 1, 2, 4, 7]),
  (77, [0, 1, 5, 2, 6]),
  (13, [0, 1, 5, 2, 7]),
  (11, [0, 1, 2, 6, 7]),
  (94, [1, 4, 0, 5, 3]),
  (77, [0, 1, 3, 4, 6]),
  (86, [0, 3, 1, 7, 4]),
  (77, [1, 0, 6, 3, 5]),
  (77, [1, 3, 7, 0, 5]),
  (86, [0, 3, 1, 7, 6]),
  (94, [0, 5, 1, 4, 6]),
  (30, [0, 5, 1, 4, 7]),
  (11, [0, 1, 4, 6, 7]),
  (13, [0, 1, 5, 6, 7]),
  (86, [2, 4, 0, 5, 3]),
  (77, [0, 2, 3, 4, 6]),
  (86, [0, 3, 2, 7, 4]),
  (13, [0, 2, 3, 6, 5]),
  (13, [2, 3, 7, 0, 5]),
  (86, [0, 3, 2, 7, 6]),
  (77, [0, 4, 5, 2, 6]),
  (13, [0, 4, 5, 2, 7]),
  (11, [0, 2, 4, 6, 7]),
  (3, [0, 2, 6, 5, 7]),
  (13, [0, 4, 5, 6, 3]),
  (76, [4, 3, 7, 0, 5]),
  (76, [0, 3, 7, 4, 6]),
  (12, [0, 3, 7, 6, 5]),
  (13, [0, 4, 5, 6, 7]),
  (86, [3, 5, 1, 4, 2]),
  (3, [3, 1, 2, 4, 6]),
  (11, [3, 1, 2, 7, 4]),
  (13, [1, 3, 2, 5, 6]),
  (77, [3, 1, 5, 2, 7]),
  (11, [3, 1, 2, 7, 6]),
  (3, [5, 1, 4, 2, 6]),
  (3, [5, 1, 4, 2, 7]),
  (0, [1, 2, 4, 6, 7]),
  (1, [1, 5, 2, 6, 7]),
  (13, [1, 5, 4, 3, 6]),
  (86, [3, 5, 1, 4, 7]),
  (3, [3, 1, 7, 4, 6]),
  (13, [1, 3, 7, 5, 6]),
  (3, [5, 1, 4, 6, 7]),
  (12, [2, 4, 5, 3, 6]),
  (76, [3, 4, 5, 2, 7]),
  (3, [3, 2, 7, 4, 6]),
  (3, [3, 2, 7, 5, 6]),
  (1, [4, 5, 2, 6, 7]),
  (12, [3, 4, 5, 7, 6])
]
theorem tagsOK265_5 : checkFootprintTags host265 5 tags265_5 = true := by decide +kernel
theorem tagLabelsOK265_5 : checkTagLabels models5 tags265_5 = true := by decide +kernel

def tags265_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (1118, [0, 3, 1, 2, 4, 6]),
  (1182, [0, 3, 1, 2, 7, 4]),
  (1197, [0, 1, 3, 2, 5, 6]),
  (1197, [1, 3, 2, 0, 7, 5]),
  (1182, [0, 3, 1, 2, 7, 6]),
  (1118, [0, 5, 1, 4, 2, 6]),
  (94, [0, 5, 1, 4, 2, 7]),
  (75, [0, 1, 2, 4, 6, 7]),
  (77, [0, 1, 5, 2, 6, 7]),
  (1197, [0, 1, 5, 4, 3, 6]),
  (3298, [1, 4, 3, 7, 0, 5]),
  (1110, [0, 3, 1, 7, 4, 6]),
  (1187, [1, 0, 3, 7, 6, 5]),
  (94, [0, 5, 1, 4, 6, 7]),
  (1187, [0, 2, 4, 5, 3, 6]),
  (1196, [3, 4, 0, 2, 5, 7]),
  (1110, [0, 3, 2, 7, 4, 6]),
  (86, [0, 3, 2, 7, 6, 5]),
  (77, [0, 4, 5, 2, 6, 7]),
  (1185, [0, 4, 3, 7, 5, 6]),
  (86, [3, 5, 1, 4, 2, 6]),
  (1110, [3, 5, 1, 4, 2, 7]),
  (11, [3, 1, 2, 7, 4, 6]),
  (77, [3, 1, 5, 2, 7, 6]),
  (3, [5, 1, 4, 2, 6, 7]),
  (86, [3, 5, 1, 4, 7, 6]),
  (76, [3, 4, 5, 2, 7, 6])
]
theorem tagsOK265_6 : checkFootprintTags host265 6 tags265_6 = true := by decide +kernel
theorem tagLabelsOK265_6 : checkTagLabels models6 tags265_6 = true := by decide +kernel

theorem valueTagged265_0 : bTagged0 host265 tags265_4 tags265_5 tags265_6 = 508820265331200000000000 := by decide +kernel
theorem valueTagged265_1 : bTagged1 host265 tags265_4 tags265_5 tags265_6 = 283830976512000000000000 := by decide +kernel
theorem valueTagged265_2 : bTagged2 host265 tags265_4 tags265_5 tags265_6 = 144649430784000000000000 := by decide +kernel
theorem valueTagged265_3 : bTagged3 host265 tags265_4 tags265_5 tags265_6 = 0 := by decide +kernel
theorem valueTagged265_4 : bTagged4 host265 tags265_4 tags265_5 tags265_6 = 0 := by decide +kernel
theorem valueTagged265_5 : bTagged5 host265 tags265_4 tags265_5 tags265_6 = -788523297262817763254400 := by decide +kernel
theorem valueTagged265_6 : bTagged6 host265 tags265_4 tags265_5 tags265_6 = 5843021890555380870316800 := by decide +kernel
theorem valueTagged265_7 : bTagged7 host265 tags265_4 tags265_5 tags265_6 = 1701574587105084828864000 := by decide +kernel
theorem valueTagged265_8 : bTagged8 host265 tags265_4 tags265_5 tags265_6 = -69607487838440104704000 := by decide +kernel
theorem valueTagged265_9 : bTagged9 host265 tags265_4 tags265_5 tags265_6 = -10997327669917302587188800 := by decide +kernel
theorem valueTagged265_10 : bTagged10 host265 tags265_4 tags265_5 tags265_6 = 3234612655457157487824000 := by decide +kernel
theorem valueTagged265_11 : bTagged11 host265 tags265_4 tags265_5 tags265_6 = -1825228003235714792179200 := by decide +kernel
theorem valueTagged265_12 : bTagged12 host265 tags265_4 tags265_5 tags265_6 = 2978355826161471677184000 := by decide +kernel
theorem valueTagged265_13 : bTagged13 host265 tags265_4 tags265_5 tags265_6 = 0 := by decide +kernel
theorem valueTagged265_14 : bTagged14 host265 tags265_4 tags265_5 tags265_6 = -753874556283459832262400 := by decide +kernel
theorem valueTagged265_15 : bTagged15 host265 tags265_4 tags265_5 tags265_6 = 0 := by decide +kernel
theorem valueTagged265_16 : bTagged16 host265 tags265_4 tags265_5 tags265_6 = 621107767197030834633600 := by decide +kernel
theorem valueTagged265_17 : bTagged17 host265 tags265_4 tags265_5 tags265_6 = -166282174186775572449600 := by decide +kernel
theorem valueTagged265_18 : bTagged18 host265 tags265_4 tags265_5 tags265_6 = -635924738066543538423840 := by decide +kernel
theorem valueTagged265_19 : bTagged19 host265 tags265_4 tags265_5 tags265_6 = -137520420292728535179840 := by decide +kernel
end Erdos23Certificate103R1H8Core
