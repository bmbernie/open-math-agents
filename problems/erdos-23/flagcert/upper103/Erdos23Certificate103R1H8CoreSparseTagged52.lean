import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags52_4 : List (RootTag 8) := [
  (11, [0, 1, 2, 3]),
  (13, [0, 1, 4, 2]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 4, 3]),
  (3, [0, 1, 3, 5]),
  (3, [0, 1, 3, 6]),
  (3, [0, 1, 3, 7]),
  (3, [1, 0, 4, 5]),
  (3, [1, 0, 4, 6]),
  (3, [1, 0, 4, 7]),
  (1, [0, 1, 5, 6]),
  (1, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (3, [0, 2, 3, 4]),
  (3, [0, 2, 3, 5]),
  (3, [0, 2, 3, 6]),
  (3, [0, 2, 3, 7]),
  (1, [0, 2, 4, 5]),
  (1, [0, 2, 4, 6]),
  (1, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [0, 3, 4, 5]),
  (1, [0, 3, 4, 6]),
  (1, [0, 3, 4, 7]),
  (1, [0, 3, 5, 6]),
  (1, [0, 3, 5, 7]),
  (1, [0, 3, 6, 7]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (1, [1, 4, 2, 3]),
  (0, [1, 2, 3, 5]),
  (0, [1, 2, 3, 6]),
  (0, [1, 2, 3, 7]),
  (1, [1, 4, 2, 5]),
  (1, [1, 4, 2, 6]),
  (1, [1, 4, 2, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (1, [1, 4, 3, 5]),
  (1, [1, 4, 3, 6]),
  (1, [1, 4, 3, 7]),
  (0, [1, 3, 5, 6]),
  (0, [1, 3, 5, 7]),
  (0, [1, 3, 6, 7]),
  (1, [1, 4, 5, 6]),
  (1, [1, 4, 5, 7]),
  (1, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (0, [2, 3, 4, 5]),
  (0, [2, 3, 4, 6]),
  (0, [2, 3, 4, 7]),
  (0, [2, 3, 5, 6]),
  (0, [2, 3, 5, 7]),
  (0, [2, 3, 6, 7]),
  (0, [2, 4, 5, 6]),
  (0, [2, 4, 5, 7]),
  (0, [2, 4, 6, 7]),
  (0, [2, 5, 6, 7]),
  (0, [3, 4, 5, 6]),
  (0, [3, 4, 5, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK52_4 : checkFootprintTags host52 4 tags52_4 = true := by decide +kernel
theorem tagLabelsOK52_4 : checkTagLabels models4 tags52_4 = true := by decide +kernel

def tags52_5 : List (RootTag 8) := [
  (77, [0, 1, 4, 2, 3]),
  (11, [0, 1, 2, 3, 5]),
  (11, [0, 1, 2, 3, 6]),
  (11, [0, 1, 2, 3, 7]),
  (13, [0, 1, 4, 2, 5]),
  (13, [0, 1, 4, 2, 6]),
  (13, [0, 1, 4, 2, 7]),
  (3, [0, 1, 2, 5, 6]),
  (3, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (13, [0, 1, 4, 3, 5]),
  (13, [0, 1, 4, 3, 6]),
  (13, [0, 1, 4, 3, 7]),
  (3, [0, 1, 3, 5, 6]),
  (3, [0, 1, 3, 5, 7]),
  (3, [0, 1, 3, 6, 7]),
  (3, [1, 0, 4, 5, 6]),
  (3, [1, 0, 4, 5, 7]),
  (3, [1, 0, 4, 6, 7]),
  (1, [0, 1, 5, 6, 7]),
  (3, [0, 2, 3, 4, 5]),
  (3, [0, 2, 3, 4, 6]),
  (3, [0, 2, 3, 4, 7]),
  (3, [0, 2, 3, 5, 6]),
  (3, [0, 2, 3, 5, 7]),
  (3, [0, 2, 3, 6, 7]),
  (1, [0, 2, 4, 5, 6]),
  (1, [0, 2, 4, 5, 7]),
  (1, [0, 2, 4, 6, 7]),
  (1, [0, 2, 5, 6, 7]),
  (1, [0, 3, 4, 5, 6]),
  (1, [0, 3, 4, 5, 7]),
  (1, [0, 3, 4, 6, 7]),
  (1, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
  (1, [1, 4, 2, 3, 5]),
  (1, [1, 4, 2, 3, 6]),
  (1, [1, 4, 2, 3, 7]),
  (0, [1, 2, 3, 5, 6]),
  (0, [1, 2, 3, 5, 7]),
  (0, [1, 2, 3, 6, 7]),
  (1, [1, 4, 2, 5, 6]),
  (1, [1, 4, 2, 5, 7]),
  (1, [1, 4, 2, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (1, [1, 4, 3, 5, 6]),
  (1, [1, 4, 3, 5, 7]),
  (1, [1, 4, 3, 6, 7]),
  (0, [1, 3, 5, 6, 7]),
  (1, [1, 4, 5, 6, 7]),
  (0, [2, 3, 4, 5, 6]),
  (0, [2, 3, 4, 5, 7]),
  (0, [2, 3, 4, 6, 7]),
  (0, [2, 3, 5, 6, 7]),
  (0, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK52_5 : checkFootprintTags host52 5 tags52_5 = true := by decide +kernel
theorem tagLabelsOK52_5 : checkTagLabels models5 tags52_5 = true := by decide +kernel

def tags52_6 : List (RootTag 8) := [
  (77, [0, 1, 4, 2, 3, 5]),
  (77, [0, 1, 4, 2, 3, 6]),
  (77, [0, 1, 4, 2, 3, 7]),
  (11, [0, 1, 2, 3, 5, 6]),
  (11, [0, 1, 2, 3, 5, 7]),
  (11, [0, 1, 2, 3, 6, 7]),
  (13, [0, 1, 4, 2, 5, 6]),
  (13, [0, 1, 4, 2, 5, 7]),
  (13, [0, 1, 4, 2, 6, 7]),
  (3, [0, 1, 2, 5, 6, 7]),
  (13, [0, 1, 4, 3, 5, 6]),
  (13, [0, 1, 4, 3, 5, 7]),
  (13, [0, 1, 4, 3, 6, 7]),
  (3, [0, 1, 3, 5, 6, 7]),
  (3, [1, 0, 4, 5, 6, 7]),
  (3, [0, 2, 3, 4, 5, 6]),
  (3, [0, 2, 3, 4, 5, 7]),
  (3, [0, 2, 3, 4, 6, 7]),
  (3, [0, 2, 3, 5, 6, 7]),
  (1, [0, 2, 4, 5, 6, 7]),
  (1, [0, 3, 4, 5, 6, 7]),
  (1, [1, 4, 2, 3, 5, 6]),
  (1, [1, 4, 2, 3, 5, 7]),
  (1, [1, 4, 2, 3, 6, 7]),
  (0, [1, 2, 3, 5, 6, 7]),
  (1, [1, 4, 2, 5, 6, 7]),
  (1, [1, 4, 3, 5, 6, 7]),
  (0, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK52_6 : checkFootprintTags host52 6 tags52_6 = true := by decide +kernel
theorem tagLabelsOK52_6 : checkTagLabels models6 tags52_6 = true := by decide +kernel

theorem valueTagged52_0 : bTagged0 host52 tags52_4 tags52_5 tags52_6 = -30427423970112000000000000 := by decide +kernel
theorem valueTagged52_2 : bTagged2 host52 tags52_4 tags52_5 tags52_6 = 0 := by decide +kernel
theorem valueTagged52_3 : bTagged3 host52 tags52_4 tags52_5 tags52_6 = 0 := by decide +kernel
theorem valueTagged52_5 : bTagged5 host52 tags52_4 tags52_5 tags52_6 = -3046519926971536078656000 := by decide +kernel
theorem valueTagged52_6 : bTagged6 host52 tags52_4 tags52_5 tags52_6 = 21464715947542855920806400 := by decide +kernel
theorem valueTagged52_7 : bTagged7 host52 tags52_4 tags52_5 tags52_6 = 0 := by decide +kernel
theorem valueTagged52_8 : bTagged8 host52 tags52_4 tags52_5 tags52_6 = 0 := by decide +kernel
theorem valueTagged52_9 : bTagged9 host52 tags52_4 tags52_5 tags52_6 = 0 := by decide +kernel
theorem valueTagged52_10 : bTagged10 host52 tags52_4 tags52_5 tags52_6 = 0 := by decide +kernel
theorem valueTagged52_11 : bTagged11 host52 tags52_4 tags52_5 tags52_6 = 0 := by decide +kernel
theorem valueTagged52_12 : bTagged12 host52 tags52_4 tags52_5 tags52_6 = 0 := by decide +kernel
theorem valueTagged52_13 : bTagged13 host52 tags52_4 tags52_5 tags52_6 = 0 := by decide +kernel
theorem valueTagged52_14 : bTagged14 host52 tags52_4 tags52_5 tags52_6 = -495730740083321332771200 := by decide +kernel
theorem valueTagged52_15 : bTagged15 host52 tags52_4 tags52_5 tags52_6 = 0 := by decide +kernel
theorem valueTagged52_16 : bTagged16 host52 tags52_4 tags52_5 tags52_6 = 0 := by decide +kernel
theorem valueTagged52_17 : bTagged17 host52 tags52_4 tags52_5 tags52_6 = 126404167184334028751040 := by decide +kernel
theorem valueTagged52_18 : bTagged18 host52 tags52_4 tags52_5 tags52_6 = 880287892790135915188800 := by decide +kernel
theorem valueTagged52_19 : bTagged19 host52 tags52_4 tags52_5 tags52_6 = 7846680638110671720115200 := by decide +kernel
end Erdos23Certificate103R1H8Core
