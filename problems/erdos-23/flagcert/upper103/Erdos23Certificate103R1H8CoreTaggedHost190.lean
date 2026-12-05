import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags190_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (1, [0, 1, 4, 7]),
  (30, [0, 5, 1, 6]),
  (3, [1, 0, 5, 7]),
  (3, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (3, [0, 2, 6, 3]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (30, [0, 5, 2, 6]),
  (3, [2, 0, 5, 7]),
  (3, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (12, [0, 3, 4, 6]),
  (1, [3, 4, 0, 7]),
  (3, [6, 0, 5, 3]),
  (0, [0, 3, 5, 7]),
  (1, [0, 6, 3, 7]),
  (3, [6, 0, 5, 4]),
  (0, [0, 4, 5, 7]),
  (1, [0, 6, 4, 7]),
  (3, [6, 0, 5, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (1, [1, 3, 2, 6]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (11, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (13, [1, 3, 4, 5]),
  (3, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (13, [1, 5, 6, 3]),
  (3, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (3, [5, 1, 6, 4]),
  (1, [1, 5, 4, 7]),
  (0, [1, 4, 6, 7]),
  (3, [5, 1, 6, 7]),
  (13, [2, 4, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (3, [5, 2, 6, 3]),
  (1, [2, 5, 3, 7]),
  (0, [2, 3, 6, 7]),
  (13, [2, 5, 6, 4]),
  (3, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (3, [5, 2, 6, 7]),
  (12, [3, 5, 6, 4]),
  (1, [3, 4, 5, 7]),
  (1, [3, 4, 6, 7]),
  (1, [5, 6, 3, 7]),
  (1, [5, 6, 4, 7])
]
theorem tagsOK190_4 : checkFootprintTags host190 4 tags190_4 = true := by decide +kernel
theorem tagLabelsOK190_4 : checkTagLabels models4 tags190_4 = true := by decide +kernel

def tags190_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (77, [0, 1, 3, 2, 6]),
  (13, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (222, [0, 5, 1, 2, 6]),
  (30, [0, 5, 1, 2, 7]),
  (11, [0, 1, 2, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (86, [0, 3, 1, 4, 6]),
  (13, [1, 3, 4, 0, 7]),
  (94, [1, 6, 0, 5, 3]),
  (11, [1, 0, 3, 5, 7]),
  (13, [0, 1, 3, 6, 7]),
  (30, [0, 5, 1, 6, 4]),
  (3, [1, 0, 5, 4, 7]),
  (3, [0, 1, 6, 4, 7]),
  (30, [0, 5, 1, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (86, [0, 4, 2, 3, 6]),
  (13, [2, 4, 3, 0, 7]),
  (30, [0, 5, 2, 6, 3]),
  (3, [2, 0, 5, 3, 7]),
  (3, [0, 2, 6, 3, 7]),
  (94, [2, 6, 0, 5, 4]),
  (11, [2, 0, 4, 5, 7]),
  (13, [0, 2, 4, 6, 7]),
  (30, [0, 5, 2, 6, 7]),
  (76, [6, 3, 4, 0, 5]),
  (1, [3, 4, 0, 5, 7]),
  (12, [0, 3, 4, 6, 7]),
  (3, [6, 0, 5, 3, 7]),
  (3, [6, 0, 5, 4, 7]),
  (236, [1, 2, 4, 3, 5]),
  (13, [3, 4, 2, 1, 6]),
  (13, [3, 4, 2, 1, 7]),
  (77, [5, 1, 3, 2, 6]),
  (13, [1, 5, 2, 3, 7]),
  (1, [1, 3, 2, 6, 7]),
  (77, [5, 2, 4, 1, 6]),
  (13, [2, 5, 1, 4, 7]),
  (1, [2, 4, 1, 6, 7]),
  (11, [5, 1, 2, 6, 7]),
  (86, [3, 5, 1, 6, 4]),
  (13, [1, 3, 4, 5, 7]),
  (3, [3, 1, 4, 6, 7]),
  (13, [1, 5, 6, 3, 7]),
  (3, [5, 1, 6, 4, 7]),
  (86, [4, 5, 2, 6, 3]),
  (13, [2, 4, 3, 5, 7]),
  (3, [4, 2, 3, 6, 7]),
  (3, [5, 2, 6, 3, 7]),
  (13, [2, 5, 6, 4, 7]),
  (12, [3, 5, 6, 4, 7])
]
theorem tagsOK190_5 : checkFootprintTags host190 5 tags190_5 = true := by decide +kernel
theorem tagLabelsOK190_5 : checkTagLabels models5 tags190_5 = true := by decide +kernel

def tags190_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [0, 3, 4, 2, 1, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (3302, [0, 5, 1, 3, 2, 6]),
  (94, [1, 2, 0, 5, 3, 7]),
  (77, [0, 1, 3, 2, 6, 7]),
  (3302, [0, 5, 2, 4, 1, 6]),
  (94, [2, 1, 0, 5, 4, 7]),
  (77, [0, 2, 4, 1, 6, 7]),
  (222, [0, 5, 1, 2, 6, 7]),
  (3298, [1, 6, 3, 4, 0, 5]),
  (77, [1, 3, 4, 0, 5, 7]),
  (86, [0, 3, 1, 4, 6, 7]),
  (94, [1, 6, 0, 5, 3, 7]),
  (30, [0, 5, 1, 6, 4, 7]),
  (3298, [2, 6, 4, 3, 0, 5]),
  (77, [2, 4, 3, 0, 5, 7]),
  (86, [0, 4, 2, 3, 6, 7]),
  (30, [0, 5, 2, 6, 3, 7]),
  (94, [2, 6, 0, 5, 4, 7]),
  (76, [6, 3, 4, 0, 5, 7]),
  (1260, [5, 3, 4, 2, 1, 6]),
  (236, [1, 2, 4, 3, 5, 7]),
  (13, [3, 4, 2, 1, 6, 7]),
  (77, [5, 1, 3, 2, 6, 7]),
  (77, [5, 2, 4, 1, 6, 7]),
  (86, [3, 5, 1, 6, 4, 7]),
  (86, [4, 5, 2, 6, 3, 7])
]
theorem tagsOK190_6 : checkFootprintTags host190 6 tags190_6 = true := by decide +kernel
theorem tagLabelsOK190_6 : checkTagLabels models6 tags190_6 = true := by decide +kernel

theorem valueTagged190_0 : bTagged0 host190 tags190_4 tags190_5 tags190_6 = 2692011318681600000000000 := by decide +kernel
theorem valueTagged190_1 : bTagged1 host190 tags190_4 tags190_5 tags190_6 = 0 := by decide +kernel
theorem valueTagged190_2 : bTagged2 host190 tags190_4 tags190_5 tags190_6 = 558040546368000000000000 := by decide +kernel
theorem valueTagged190_3 : bTagged3 host190 tags190_4 tags190_5 tags190_6 = 547935072883614532462080 := by decide +kernel
theorem valueTagged190_4 : bTagged4 host190 tags190_4 tags190_5 tags190_6 = 0 := by decide +kernel
theorem valueTagged190_5 : bTagged5 host190 tags190_4 tags190_5 tags190_6 = 0 := by decide +kernel
theorem valueTagged190_6 : bTagged6 host190 tags190_4 tags190_5 tags190_6 = 9737533515867689032416000 := by decide +kernel
theorem valueTagged190_7 : bTagged7 host190 tags190_4 tags190_5 tags190_6 = -1959137827331271394809600 := by decide +kernel
theorem valueTagged190_8 : bTagged8 host190 tags190_4 tags190_5 tags190_6 = 0 := by decide +kernel
theorem valueTagged190_9 : bTagged9 host190 tags190_4 tags190_5 tags190_6 = 0 := by decide +kernel
theorem valueTagged190_10 : bTagged10 host190 tags190_4 tags190_5 tags190_6 = 13747413800102524332652800 := by decide +kernel
theorem valueTagged190_11 : bTagged11 host190 tags190_4 tags190_5 tags190_6 = -15638864506148158327710720 := by decide +kernel
theorem valueTagged190_12 : bTagged12 host190 tags190_4 tags190_5 tags190_6 = -1386526131627683297241600 := by decide +kernel
theorem valueTagged190_13 : bTagged13 host190 tags190_4 tags190_5 tags190_6 = -5310279170455328629718400 := by decide +kernel
theorem valueTagged190_14 : bTagged14 host190 tags190_4 tags190_5 tags190_6 = 0 := by decide +kernel
theorem valueTagged190_15 : bTagged15 host190 tags190_4 tags190_5 tags190_6 = -4711804925411065598035200 := by decide +kernel
theorem valueTagged190_16 : bTagged16 host190 tags190_4 tags190_5 tags190_6 = 0 := by decide +kernel
theorem valueTagged190_17 : bTagged17 host190 tags190_4 tags190_5 tags190_6 = 2243892342939721954921920 := by decide +kernel
theorem valueTagged190_18 : bTagged18 host190 tags190_4 tags190_5 tags190_6 = -1248611517368680322732160 := by decide +kernel
theorem valueTagged190_19 : bTagged19 host190 tags190_4 tags190_5 tags190_6 = 670307001031000770202560 := by decide +kernel
end Erdos23Certificate103R1H8Core
