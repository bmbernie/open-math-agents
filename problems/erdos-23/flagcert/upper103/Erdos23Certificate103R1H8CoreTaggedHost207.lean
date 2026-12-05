import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags207_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (3, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (3, [1, 0, 3, 4]),
  (3, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (12, [0, 4, 5, 1]),
  (12, [0, 4, 6, 1]),
  (1, [0, 1, 4, 7]),
  (1, [0, 1, 5, 6]),
  (1, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (3, [2, 0, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (12, [0, 4, 5, 2]),
  (12, [0, 4, 6, 2]),
  (1, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (1, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [4, 5, 0, 3]),
  (1, [4, 6, 0, 3]),
  (0, [0, 3, 4, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (3, [4, 5, 6, 0]),
  (1, [4, 5, 0, 7]),
  (1, [4, 6, 0, 7]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (1, [4, 5, 1, 2]),
  (1, [4, 6, 1, 2]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (12, [1, 4, 5, 3]),
  (12, [1, 4, 6, 3]),
  (1, [1, 3, 4, 7]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (3, [4, 5, 6, 1]),
  (1, [4, 5, 1, 7]),
  (1, [4, 6, 1, 7]),
  (0, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (12, [2, 4, 6, 3]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (3, [4, 5, 6, 2]),
  (1, [4, 5, 2, 7]),
  (1, [4, 6, 2, 7]),
  (0, [2, 5, 6, 7]),
  (3, [4, 5, 6, 3]),
  (1, [4, 5, 3, 7]),
  (1, [4, 6, 3, 7]),
  (0, [3, 5, 6, 7]),
  (3, [4, 5, 6, 7])
]
theorem tagsOK207_4 : checkFootprintTags host207 4 tags207_4 = true := by decide +kernel
theorem tagLabelsOK207_4 : checkTagLabels models4 tags207_4 = true := by decide +kernel

def tags207_5 : List (RootTag 8) := [
  (30, [0, 3, 1, 2, 4]),
  (30, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (76, [0, 4, 5, 1, 2]),
  (76, [0, 4, 6, 1, 2]),
  (3, [0, 1, 2, 4, 7]),
  (3, [0, 1, 2, 5, 6]),
  (3, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (76, [1, 4, 5, 0, 3]),
  (76, [1, 4, 6, 0, 3]),
  (3, [1, 0, 3, 4, 7]),
  (3, [1, 0, 3, 5, 6]),
  (3, [1, 0, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (76, [4, 0, 1, 5, 6]),
  (12, [0, 4, 5, 1, 7]),
  (12, [0, 4, 6, 1, 7]),
  (1, [0, 1, 5, 6, 7]),
  (76, [2, 4, 5, 0, 3]),
  (76, [2, 4, 6, 0, 3]),
  (3, [2, 0, 3, 4, 7]),
  (3, [2, 0, 3, 5, 6]),
  (3, [2, 0, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (76, [4, 0, 2, 5, 6]),
  (12, [0, 4, 5, 2, 7]),
  (12, [0, 4, 6, 2, 7]),
  (1, [0, 2, 5, 6, 7]),
  (3, [4, 5, 6, 0, 3]),
  (1, [4, 5, 0, 3, 7]),
  (1, [4, 6, 0, 3, 7]),
  (0, [0, 3, 5, 6, 7]),
  (3, [4, 5, 6, 0, 7]),
  (76, [3, 4, 5, 1, 2]),
  (76, [3, 4, 6, 1, 2]),
  (3, [3, 1, 2, 4, 7]),
  (3, [3, 1, 2, 5, 6]),
  (3, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (3, [4, 5, 6, 1, 2]),
  (1, [4, 5, 1, 2, 7]),
  (1, [4, 6, 1, 2, 7]),
  (0, [1, 2, 5, 6, 7]),
  (76, [4, 1, 3, 5, 6]),
  (12, [1, 4, 5, 3, 7]),
  (12, [1, 4, 6, 3, 7]),
  (1, [1, 3, 5, 6, 7]),
  (3, [4, 5, 6, 1, 7]),
  (76, [4, 2, 3, 5, 6]),
  (12, [2, 4, 5, 3, 7]),
  (12, [2, 4, 6, 3, 7]),
  (1, [2, 3, 5, 6, 7]),
  (3, [4, 5, 6, 2, 7]),
  (3, [4, 5, 6, 3, 7])
]
theorem tagsOK207_5 : checkFootprintTags host207 5 tags207_5 = true := by decide +kernel
theorem tagLabelsOK207_5 : checkTagLabels models5 tags207_5 = true := by decide +kernel

def tags207_6 : List (RootTag 8) := [
  (3296, [0, 3, 4, 5, 1, 2]),
  (3296, [0, 3, 4, 6, 1, 2]),
  (30, [0, 3, 1, 2, 4, 7]),
  (30, [0, 3, 1, 2, 5, 6]),
  (30, [0, 3, 1, 2, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (1108, [0, 4, 5, 6, 1, 2]),
  (76, [0, 4, 5, 1, 2, 7]),
  (76, [0, 4, 6, 1, 2, 7]),
  (3, [0, 1, 2, 5, 6, 7]),
  (1108, [1, 4, 5, 6, 0, 3]),
  (76, [1, 4, 5, 0, 3, 7]),
  (76, [1, 4, 6, 0, 3, 7]),
  (3, [1, 0, 3, 5, 6, 7]),
  (76, [4, 0, 1, 5, 6, 7]),
  (1108, [2, 4, 5, 6, 0, 3]),
  (76, [2, 4, 5, 0, 3, 7]),
  (76, [2, 4, 6, 0, 3, 7]),
  (3, [2, 0, 3, 5, 6, 7]),
  (76, [4, 0, 2, 5, 6, 7]),
  (3, [4, 5, 6, 0, 3, 7]),
  (1108, [3, 4, 5, 6, 1, 2]),
  (76, [3, 4, 5, 1, 2, 7]),
  (76, [3, 4, 6, 1, 2, 7]),
  (3, [3, 1, 2, 5, 6, 7]),
  (3, [4, 5, 6, 1, 2, 7]),
  (76, [4, 1, 3, 5, 6, 7]),
  (76, [4, 2, 3, 5, 6, 7])
]
theorem tagsOK207_6 : checkFootprintTags host207 6 tags207_6 = true := by decide +kernel
theorem tagLabelsOK207_6 : checkTagLabels models6 tags207_6 = true := by decide +kernel

theorem valueTagged207_0 : bTagged0 host207 tags207_4 tags207_5 tags207_6 = -18540652531968000000000000 := by decide +kernel
theorem valueTagged207_1 : bTagged1 host207 tags207_4 tags207_5 tags207_6 = 831690768384000000000000 := by decide +kernel
theorem valueTagged207_2 : bTagged2 host207 tags207_4 tags207_5 tags207_6 = 3254906491392000000000000 := by decide +kernel
theorem valueTagged207_3 : bTagged3 host207 tags207_4 tags207_5 tags207_6 = 0 := by decide +kernel
theorem valueTagged207_4 : bTagged4 host207 tags207_4 tags207_5 tags207_6 = 0 := by decide +kernel
theorem valueTagged207_5 : bTagged5 host207 tags207_4 tags207_5 tags207_6 = -9084580646721417310464000 := by decide +kernel
theorem valueTagged207_6 : bTagged6 host207 tags207_4 tags207_5 tags207_6 = -5965495327855086573772800 := by decide +kernel
theorem valueTagged207_7 : bTagged7 host207 tags207_4 tags207_5 tags207_6 = 0 := by decide +kernel
theorem valueTagged207_8 : bTagged8 host207 tags207_4 tags207_5 tags207_6 = -16881067764156063859430400 := by decide +kernel
theorem valueTagged207_9 : bTagged9 host207 tags207_4 tags207_5 tags207_6 = 0 := by decide +kernel
theorem valueTagged207_10 : bTagged10 host207 tags207_4 tags207_5 tags207_6 = 0 := by decide +kernel
theorem valueTagged207_11 : bTagged11 host207 tags207_4 tags207_5 tags207_6 = 0 := by decide +kernel
theorem valueTagged207_12 : bTagged12 host207 tags207_4 tags207_5 tags207_6 = 27463065771140959313088000 := by decide +kernel
theorem valueTagged207_13 : bTagged13 host207 tags207_4 tags207_5 tags207_6 = 0 := by decide +kernel
theorem valueTagged207_14 : bTagged14 host207 tags207_4 tags207_5 tags207_6 = 0 := by decide +kernel
theorem valueTagged207_15 : bTagged15 host207 tags207_4 tags207_5 tags207_6 = 11394692827240595636736000 := by decide +kernel
theorem valueTagged207_16 : bTagged16 host207 tags207_4 tags207_5 tags207_6 = 0 := by decide +kernel
theorem valueTagged207_17 : bTagged17 host207 tags207_4 tags207_5 tags207_6 = -754045250221896168898560 := by decide +kernel
theorem valueTagged207_18 : bTagged18 host207 tags207_4 tags207_5 tags207_6 = 8223405839279028759427200 := by decide +kernel
theorem valueTagged207_19 : bTagged19 host207 tags207_4 tags207_5 tags207_6 = 0 := by decide +kernel
end Erdos23Certificate103R1H8Core
