import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags248_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (13, [1, 3, 5, 0]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [0, 1, 4, 5]),
  (13, [0, 4, 6, 1]),
  (3, [0, 1, 4, 7]),
  (1, [0, 1, 5, 6]),
  (1, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (13, [2, 3, 5, 0]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [0, 2, 4, 5]),
  (13, [0, 4, 6, 2]),
  (3, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (12, [0, 3, 5, 4]),
  (3, [4, 0, 6, 3]),
  (1, [0, 4, 3, 7]),
  (1, [3, 5, 0, 6]),
  (1, [3, 5, 0, 7]),
  (0, [0, 3, 6, 7]),
  (3, [4, 0, 6, 5]),
  (1, [0, 4, 5, 7]),
  (3, [4, 0, 6, 7]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (11, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (1, [4, 6, 1, 2]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (3, [3, 1, 5, 4]),
  (12, [1, 4, 6, 3]),
  (1, [1, 3, 4, 7]),
  (3, [3, 1, 5, 6]),
  (3, [3, 1, 5, 7]),
  (1, [1, 3, 6, 7]),
  (1, [4, 6, 1, 5]),
  (0, [1, 4, 5, 7]),
  (1, [4, 6, 1, 7]),
  (0, [1, 5, 6, 7]),
  (3, [3, 2, 5, 4]),
  (12, [2, 4, 6, 3]),
  (1, [2, 3, 4, 7]),
  (3, [3, 2, 5, 6]),
  (3, [3, 2, 5, 7]),
  (1, [2, 3, 6, 7]),
  (1, [4, 6, 2, 5]),
  (0, [2, 4, 5, 7]),
  (1, [4, 6, 2, 7]),
  (0, [2, 5, 6, 7]),
  (12, [3, 4, 6, 5]),
  (1, [3, 5, 4, 7]),
  (1, [4, 6, 3, 7]),
  (1, [3, 5, 6, 7]),
  (1, [4, 6, 5, 7])
]
theorem tagsOK248_4 : checkFootprintTags host248 4 tags248_4 = true := by decide +kernel
theorem tagLabelsOK248_4 : checkTagLabels models4 tags248_4 = true := by decide +kernel

def tags248_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [3, 0, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (11, [0, 1, 2, 4, 5]),
  (77, [0, 4, 6, 1, 2]),
  (11, [0, 1, 2, 4, 7]),
  (3, [0, 1, 2, 5, 6]),
  (3, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (86, [0, 3, 1, 5, 4]),
  (86, [1, 4, 0, 6, 3]),
  (13, [0, 1, 3, 4, 7]),
  (13, [1, 3, 5, 0, 6]),
  (13, [1, 3, 5, 0, 7]),
  (3, [1, 0, 3, 6, 7]),
  (13, [0, 4, 6, 1, 5]),
  (3, [0, 1, 4, 5, 7]),
  (13, [0, 4, 6, 1, 7]),
  (1, [0, 1, 5, 6, 7]),
  (86, [0, 3, 2, 5, 4]),
  (86, [2, 4, 0, 6, 3]),
  (13, [0, 2, 3, 4, 7]),
  (13, [2, 3, 5, 0, 6]),
  (13, [2, 3, 5, 0, 7]),
  (3, [2, 0, 3, 6, 7]),
  (13, [0, 4, 6, 2, 5]),
  (3, [0, 2, 4, 5, 7]),
  (13, [0, 4, 6, 2, 7]),
  (1, [0, 2, 5, 6, 7]),
  (76, [4, 3, 5, 0, 6]),
  (12, [0, 3, 5, 4, 7]),
  (3, [4, 0, 6, 3, 7]),
  (1, [3, 5, 0, 6, 7]),
  (3, [4, 0, 6, 5, 7]),
  (11, [3, 1, 2, 5, 4]),
  (76, [3, 4, 6, 1, 2]),
  (3, [3, 1, 2, 4, 7]),
  (11, [3, 1, 2, 5, 6]),
  (11, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (1, [4, 6, 1, 2, 5]),
  (0, [1, 2, 4, 5, 7]),
  (1, [4, 6, 1, 2, 7]),
  (0, [1, 2, 5, 6, 7]),
  (76, [3, 4, 6, 1, 5]),
  (3, [3, 1, 5, 4, 7]),
  (12, [1, 4, 6, 3, 7]),
  (3, [3, 1, 5, 6, 7]),
  (1, [4, 6, 1, 5, 7]),
  (76, [3, 4, 6, 2, 5]),
  (3, [3, 2, 5, 4, 7]),
  (12, [2, 4, 6, 3, 7]),
  (3, [3, 2, 5, 6, 7]),
  (1, [4, 6, 2, 5, 7]),
  (12, [3, 4, 6, 5, 7])
]
theorem tagsOK248_5 : checkFootprintTags host248 5 tags248_5 = true := by decide +kernel
theorem tagLabelsOK248_5 : checkTagLabels models5 tags248_5 = true := by decide +kernel

def tags248_6 : List (RootTag 8) := [
  (1182, [0, 3, 1, 2, 5, 4]),
  (3298, [0, 3, 4, 6, 1, 2]),
  (94, [0, 3, 1, 2, 4, 7]),
  (94, [3, 0, 1, 2, 5, 6]),
  (94, [3, 0, 1, 2, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (77, [0, 4, 6, 1, 2, 5]),
  (11, [0, 1, 2, 4, 5, 7]),
  (77, [0, 4, 6, 1, 2, 7]),
  (3, [0, 1, 2, 5, 6, 7]),
  (1196, [3, 4, 0, 1, 6, 5]),
  (86, [0, 3, 1, 5, 4, 7]),
  (86, [1, 4, 0, 6, 3, 7]),
  (13, [1, 3, 5, 0, 6, 7]),
  (13, [0, 4, 6, 1, 5, 7]),
  (1196, [3, 4, 0, 2, 6, 5]),
  (86, [0, 3, 2, 5, 4, 7]),
  (86, [2, 4, 0, 6, 3, 7]),
  (13, [2, 3, 5, 0, 6, 7]),
  (13, [0, 4, 6, 2, 5, 7]),
  (76, [4, 3, 5, 0, 6, 7]),
  (1100, [3, 4, 6, 1, 2, 5]),
  (11, [3, 1, 2, 5, 4, 7]),
  (76, [3, 4, 6, 1, 2, 7]),
  (11, [3, 1, 2, 5, 6, 7]),
  (1, [4, 6, 1, 2, 5, 7]),
  (76, [3, 4, 6, 1, 5, 7]),
  (76, [3, 4, 6, 2, 5, 7])
]
theorem tagsOK248_6 : checkFootprintTags host248 6 tags248_6 = true := by decide +kernel
theorem tagLabelsOK248_6 : checkTagLabels models6 tags248_6 = true := by decide +kernel

theorem valueTagged248_0 : bTagged0 host248 tags248_4 tags248_5 tags248_6 = -8917122641472000000000000 := by decide +kernel
theorem valueTagged248_1 : bTagged1 host248 tags248_4 tags248_5 tags248_6 = 369640341504000000000000 := by decide +kernel
theorem valueTagged248_2 : bTagged2 host248 tags248_4 tags248_5 tags248_6 = 777970918656000000000000 := by decide +kernel
theorem valueTagged248_3 : bTagged3 host248 tags248_4 tags248_5 tags248_6 = 0 := by decide +kernel
theorem valueTagged248_4 : bTagged4 host248 tags248_4 tags248_5 tags248_6 = 0 := by decide +kernel
theorem valueTagged248_5 : bTagged5 host248 tags248_4 tags248_5 tags248_6 = 605075473552376506070400 := by decide +kernel
theorem valueTagged248_6 : bTagged6 host248 tags248_4 tags248_5 tags248_6 = 6612885930941843829696000 := by decide +kernel
theorem valueTagged248_7 : bTagged7 host248 tags248_4 tags248_5 tags248_6 = 11202527698266485673504000 := by decide +kernel
theorem valueTagged248_8 : bTagged8 host248 tags248_4 tags248_5 tags248_6 = 0 := by decide +kernel
theorem valueTagged248_9 : bTagged9 host248 tags248_4 tags248_5 tags248_6 = 112506819188388361113600 := by decide +kernel
theorem valueTagged248_10 : bTagged10 host248 tags248_4 tags248_5 tags248_6 = -4964694517495365170342400 := by decide +kernel
theorem valueTagged248_11 : bTagged11 host248 tags248_4 tags248_5 tags248_6 = 0 := by decide +kernel
theorem valueTagged248_12 : bTagged12 host248 tags248_4 tags248_5 tags248_6 = -1490217793674475796467200 := by decide +kernel
theorem valueTagged248_13 : bTagged13 host248 tags248_4 tags248_5 tags248_6 = 0 := by decide +kernel
theorem valueTagged248_14 : bTagged14 host248 tags248_4 tags248_5 tags248_6 = -269968195594514650660800 := by decide +kernel
theorem valueTagged248_15 : bTagged15 host248 tags248_4 tags248_5 tags248_6 = -6107241454683885113673600 := by decide +kernel
theorem valueTagged248_16 : bTagged16 host248 tags248_4 tags248_5 tags248_6 = 0 := by decide +kernel
theorem valueTagged248_17 : bTagged17 host248 tags248_4 tags248_5 tags248_6 = 40764656750681104722240 := by decide +kernel
theorem valueTagged248_18 : bTagged18 host248 tags248_4 tags248_5 tags248_6 = 512666006187491187774720 := by decide +kernel
theorem valueTagged248_19 : bTagged19 host248 tags248_4 tags248_5 tags248_6 = 1456985861450107726574400 := by decide +kernel
end Erdos23Certificate103R1H8Core
