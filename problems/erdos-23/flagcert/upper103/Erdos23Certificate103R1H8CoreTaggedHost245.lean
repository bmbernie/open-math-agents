import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags245_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (13, [0, 1, 5, 4]),
  (13, [0, 4, 6, 1]),
  (3, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (13, [1, 5, 7, 0]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (3, [0, 2, 4, 5]),
  (13, [0, 4, 6, 2]),
  (3, [0, 2, 4, 7]),
  (1, [0, 2, 5, 6]),
  (12, [0, 5, 7, 2]),
  (1, [0, 2, 6, 7]),
  (1, [0, 4, 3, 5]),
  (3, [4, 0, 6, 3]),
  (1, [0, 4, 3, 7]),
  (0, [0, 3, 5, 6]),
  (1, [5, 7, 0, 3]),
  (0, [0, 3, 6, 7]),
  (3, [4, 0, 6, 5]),
  (12, [0, 5, 7, 4]),
  (3, [4, 0, 6, 7]),
  (1, [5, 7, 0, 6]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (1, [1, 5, 2, 4]),
  (1, [4, 6, 1, 2]),
  (0, [1, 2, 4, 7]),
  (1, [1, 5, 2, 6]),
  (3, [5, 1, 7, 2]),
  (0, [1, 2, 6, 7]),
  (3, [1, 3, 5, 4]),
  (12, [1, 4, 6, 3]),
  (1, [1, 3, 4, 7]),
  (3, [1, 3, 5, 6]),
  (13, [1, 5, 7, 3]),
  (1, [1, 3, 6, 7]),
  (12, [1, 4, 6, 5]),
  (3, [5, 1, 7, 4]),
  (1, [4, 6, 1, 7]),
  (3, [5, 1, 7, 6]),
  (1, [2, 3, 4, 5]),
  (12, [2, 4, 6, 3]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (12, [2, 5, 7, 3]),
  (1, [2, 3, 6, 7]),
  (1, [4, 6, 2, 5]),
  (1, [5, 7, 2, 4]),
  (1, [4, 6, 2, 7]),
  (1, [5, 7, 2, 6]),
  (1, [4, 6, 3, 5]),
  (1, [5, 7, 3, 4]),
  (1, [4, 6, 3, 7]),
  (1, [5, 7, 3, 6]),
  (12, [4, 5, 7, 6])
]
theorem tagsOK245_4 : checkFootprintTags host245 4 tags245_4 = true := by decide +kernel
theorem tagLabelsOK245_4 : checkTagLabels models4 tags245_4 = true := by decide +kernel

def tags245_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (77, [0, 1, 5, 2, 4]),
  (77, [0, 4, 6, 1, 2]),
  (11, [0, 1, 2, 4, 7]),
  (13, [0, 1, 5, 2, 6]),
  (86, [0, 5, 1, 7, 2]),
  (3, [0, 1, 2, 6, 7]),
  (77, [1, 0, 4, 3, 5]),
  (86, [1, 4, 0, 6, 3]),
  (13, [0, 1, 3, 4, 7]),
  (11, [1, 0, 3, 5, 6]),
  (77, [1, 5, 7, 0, 3]),
  (3, [1, 0, 3, 6, 7]),
  (86, [1, 4, 0, 6, 5]),
  (86, [0, 5, 1, 7, 4]),
  (13, [0, 4, 6, 1, 7]),
  (13, [1, 5, 7, 0, 6]),
  (13, [0, 2, 3, 4, 5]),
  (86, [2, 4, 0, 6, 3]),
  (13, [0, 2, 3, 4, 7]),
  (3, [2, 0, 3, 5, 6]),
  (76, [2, 5, 7, 0, 3]),
  (3, [2, 0, 3, 6, 7]),
  (13, [0, 4, 6, 2, 5]),
  (76, [0, 5, 7, 2, 4]),
  (13, [0, 4, 6, 2, 7]),
  (12, [0, 5, 7, 2, 6]),
  (3, [4, 0, 6, 3, 5]),
  (12, [0, 5, 7, 4, 3]),
  (3, [4, 0, 6, 3, 7]),
  (1, [5, 7, 0, 3, 6]),
  (76, [4, 5, 7, 0, 6]),
  (13, [1, 3, 2, 5, 4]),
  (76, [3, 4, 6, 1, 2]),
  (3, [3, 1, 2, 4, 7]),
  (13, [1, 3, 2, 5, 6]),
  (86, [3, 5, 1, 7, 2]),
  (3, [3, 1, 2, 6, 7]),
  (12, [1, 4, 6, 5, 2]),
  (3, [5, 1, 7, 2, 4]),
  (1, [4, 6, 1, 2, 7]),
  (3, [5, 1, 7, 2, 6]),
  (76, [1, 4, 6, 3, 5]),
  (13, [1, 5, 7, 3, 4]),
  (12, [1, 4, 6, 3, 7]),
  (13, [1, 5, 7, 3, 6]),
  (76, [5, 4, 6, 1, 7]),
  (12, [2, 4, 6, 3, 5]),
  (12, [2, 5, 7, 3, 4]),
  (12, [2, 4, 6, 3, 7]),
  (12, [2, 5, 7, 3, 6]),
  (12, [4, 5, 7, 6, 2]),
  (12, [4, 5, 7, 6, 3])
]
theorem tagsOK245_5 : checkFootprintTags host245 5 tags245_5 = true := by decide +kernel
theorem tagLabelsOK245_5 : checkTagLabels models5 tags245_5 = true := by decide +kernel

def tags245_6 : List (RootTag 8) := [
  (1197, [0, 1, 3, 2, 5, 4]),
  (3298, [0, 3, 4, 6, 1, 2]),
  (94, [0, 3, 1, 2, 4, 7]),
  (94, [1, 2, 0, 3, 5, 6]),
  (3298, [1, 2, 5, 7, 0, 3]),
  (30, [0, 3, 1, 2, 6, 7]),
  (1187, [0, 1, 4, 6, 5, 2]),
  (1110, [0, 5, 1, 7, 2, 4]),
  (77, [0, 4, 6, 1, 2, 7]),
  (86, [0, 5, 1, 7, 2, 6]),
  (1110, [1, 4, 0, 6, 3, 5]),
  (1187, [1, 0, 5, 7, 4, 3]),
  (86, [1, 4, 0, 6, 3, 7]),
  (77, [1, 5, 7, 0, 3, 6]),
  (1196, [4, 5, 1, 0, 7, 6]),
  (86, [2, 4, 0, 6, 3, 5]),
  (1185, [0, 2, 5, 7, 3, 4]),
  (86, [2, 4, 0, 6, 3, 7]),
  (76, [2, 5, 7, 0, 3, 6]),
  (1185, [0, 4, 5, 7, 6, 2]),
  (76, [4, 5, 7, 0, 6, 3]),
  (1185, [1, 3, 4, 6, 2, 5]),
  (86, [3, 5, 1, 7, 2, 4]),
  (76, [3, 4, 6, 1, 2, 7]),
  (86, [3, 5, 1, 7, 2, 6]),
  (76, [5, 4, 6, 1, 7, 2]),
  (1185, [1, 5, 4, 6, 7, 3]),
  (1184, [2, 4, 5, 7, 6, 3])
]
theorem tagsOK245_6 : checkFootprintTags host245 6 tags245_6 = true := by decide +kernel
theorem tagLabelsOK245_6 : checkTagLabels models6 tags245_6 = true := by decide +kernel

theorem valueTagged245_0 : bTagged0 host245 tags245_4 tags245_5 tags245_6 = -6937675182489600000000000 := by decide +kernel
theorem valueTagged245_1 : bTagged1 host245 tags245_4 tags245_5 tags245_6 = 0 := by decide +kernel
theorem valueTagged245_2 : bTagged2 host245 tags245_4 tags245_5 tags245_6 = -102250102080000000000000 := by decide +kernel
theorem valueTagged245_3 : bTagged3 host245 tags245_4 tags245_5 tags245_6 = 0 := by decide +kernel
theorem valueTagged245_4 : bTagged4 host245 tags245_4 tags245_5 tags245_6 = 0 := by decide +kernel
theorem valueTagged245_5 : bTagged5 host245 tags245_4 tags245_5 tags245_6 = 0 := by decide +kernel
theorem valueTagged245_6 : bTagged6 host245 tags245_4 tags245_5 tags245_6 = -1322619673525982400211200 := by decide +kernel
theorem valueTagged245_7 : bTagged7 host245 tags245_4 tags245_5 tags245_6 = -2995240041077585446598400 := by decide +kernel
theorem valueTagged245_8 : bTagged8 host245 tags245_4 tags245_5 tags245_6 = 0 := by decide +kernel
theorem valueTagged245_9 : bTagged9 host245 tags245_4 tags245_5 tags245_6 = -4086204862352190053443200 := by decide +kernel
theorem valueTagged245_10 : bTagged10 host245 tags245_4 tags245_5 tags245_6 = -4544045905626239528448000 := by decide +kernel
theorem valueTagged245_11 : bTagged11 host245 tags245_4 tags245_5 tags245_6 = -838378904189500286899200 := by decide +kernel
theorem valueTagged245_12 : bTagged12 host245 tags245_4 tags245_5 tags245_6 = 15408856212854020213824000 := by decide +kernel
theorem valueTagged245_13 : bTagged13 host245 tags245_4 tags245_5 tags245_6 = 0 := by decide +kernel
theorem valueTagged245_14 : bTagged14 host245 tags245_4 tags245_5 tags245_6 = 0 := by decide +kernel
theorem valueTagged245_15 : bTagged15 host245 tags245_4 tags245_5 tags245_6 = -2282834153895203550873600 := by decide +kernel
theorem valueTagged245_16 : bTagged16 host245 tags245_4 tags245_5 tags245_6 = 6065604529321774277068800 := by decide +kernel
theorem valueTagged245_17 : bTagged17 host245 tags245_4 tags245_5 tags245_6 = -87829304408491377590400 := by decide +kernel
theorem valueTagged245_18 : bTagged18 host245 tags245_4 tags245_5 tags245_6 = 1686420558443159724350400 := by decide +kernel
theorem valueTagged245_19 : bTagged19 host245 tags245_4 tags245_5 tags245_6 = -21973730882887314624000 := by decide +kernel
end Erdos23Certificate103R1H8Core
