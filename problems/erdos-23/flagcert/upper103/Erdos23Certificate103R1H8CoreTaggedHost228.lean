import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags228_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (11, [0, 1, 4, 5]),
  (13, [0, 4, 6, 1]),
  (13, [0, 4, 7, 1]),
  (3, [0, 1, 5, 6]),
  (3, [0, 1, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (11, [0, 2, 4, 5]),
  (13, [0, 4, 6, 2]),
  (13, [0, 4, 7, 2]),
  (3, [0, 2, 5, 6]),
  (3, [0, 2, 5, 7]),
  (1, [0, 2, 6, 7]),
  (3, [0, 4, 5, 3]),
  (3, [4, 0, 6, 3]),
  (3, [4, 0, 7, 3]),
  (1, [0, 5, 3, 6]),
  (1, [0, 5, 3, 7]),
  (0, [0, 3, 6, 7]),
  (13, [0, 4, 6, 5]),
  (13, [0, 4, 7, 5]),
  (11, [4, 0, 6, 7]),
  (1, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (1, [4, 6, 1, 2]),
  (1, [4, 7, 1, 2]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (1, [1, 3, 4, 5]),
  (12, [1, 4, 6, 3]),
  (12, [1, 4, 7, 3]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (1, [4, 6, 1, 5]),
  (1, [4, 7, 1, 5]),
  (3, [4, 6, 7, 1]),
  (0, [1, 5, 6, 7]),
  (1, [2, 3, 4, 5]),
  (12, [2, 4, 6, 3]),
  (12, [2, 4, 7, 3]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
  (1, [4, 6, 2, 5]),
  (1, [4, 7, 2, 5]),
  (3, [4, 6, 7, 2]),
  (0, [2, 5, 6, 7]),
  (1, [4, 6, 3, 5]),
  (1, [4, 7, 3, 5]),
  (3, [4, 6, 7, 3]),
  (0, [3, 5, 6, 7]),
  (3, [4, 6, 7, 5])
]
theorem tagsOK228_4 : checkFootprintTags host228 4 tags228_4 = true := by decide +kernel
theorem tagLabelsOK228_4 : checkTagLabels models4 tags228_4 = true := by decide +kernel

def tags228_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (75, [0, 1, 2, 4, 5]),
  (77, [0, 4, 6, 1, 2]),
  (77, [0, 4, 7, 1, 2]),
  (11, [0, 1, 2, 5, 6]),
  (11, [0, 1, 2, 5, 7]),
  (3, [0, 1, 2, 6, 7]),
  (77, [0, 1, 3, 4, 5]),
  (86, [1, 4, 0, 6, 3]),
  (86, [1, 4, 0, 7, 3]),
  (13, [0, 1, 3, 5, 6]),
  (13, [0, 1, 3, 5, 7]),
  (3, [1, 0, 3, 6, 7]),
  (77, [0, 4, 6, 1, 5]),
  (77, [0, 4, 7, 1, 5]),
  (77, [4, 0, 1, 6, 7]),
  (3, [0, 1, 5, 6, 7]),
  (77, [0, 2, 3, 4, 5]),
  (86, [2, 4, 0, 6, 3]),
  (86, [2, 4, 0, 7, 3]),
  (13, [0, 2, 3, 5, 6]),
  (13, [0, 2, 3, 5, 7]),
  (3, [2, 0, 3, 6, 7]),
  (77, [0, 4, 6, 2, 5]),
  (77, [0, 4, 7, 2, 5]),
  (77, [4, 0, 2, 6, 7]),
  (3, [0, 2, 5, 6, 7]),
  (13, [0, 4, 6, 5, 3]),
  (13, [0, 4, 7, 5, 3]),
  (11, [4, 0, 6, 7, 3]),
  (1, [0, 5, 3, 6, 7]),
  (77, [4, 0, 5, 6, 7]),
  (3, [3, 1, 2, 4, 5]),
  (76, [3, 4, 6, 1, 2]),
  (76, [3, 4, 7, 1, 2]),
  (3, [3, 1, 2, 5, 6]),
  (3, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (1, [4, 6, 1, 2, 5]),
  (1, [4, 7, 1, 2, 5]),
  (3, [4, 6, 7, 1, 2]),
  (0, [1, 2, 5, 6, 7]),
  (12, [1, 4, 6, 3, 5]),
  (12, [1, 4, 7, 3, 5]),
  (76, [4, 1, 3, 6, 7]),
  (1, [1, 3, 5, 6, 7]),
  (3, [4, 6, 7, 1, 5]),
  (12, [2, 4, 6, 3, 5]),
  (12, [2, 4, 7, 3, 5]),
  (76, [4, 2, 3, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (3, [4, 6, 7, 2, 5]),
  (3, [4, 6, 7, 3, 5])
]
theorem tagsOK228_5 : checkFootprintTags host228 5 tags228_5 = true := by decide +kernel
theorem tagLabelsOK228_5 : checkTagLabels models5 tags228_5 = true := by decide +kernel

def tags228_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (3298, [0, 3, 4, 6, 1, 2]),
  (3298, [0, 3, 4, 7, 1, 2]),
  (94, [0, 3, 1, 2, 5, 6]),
  (94, [0, 3, 1, 2, 5, 7]),
  (30, [0, 3, 1, 2, 6, 7]),
  (1101, [0, 4, 6, 1, 2, 5]),
  (1101, [0, 4, 7, 1, 2, 5]),
  (1109, [0, 4, 6, 7, 1, 2]),
  (11, [0, 1, 2, 5, 6, 7]),
  (1187, [0, 1, 4, 6, 3, 5]),
  (1187, [0, 1, 4, 7, 3, 5]),
  (1110, [4, 1, 0, 3, 6, 7]),
  (13, [0, 1, 3, 5, 6, 7]),
  (1109, [0, 4, 6, 7, 1, 5]),
  (1187, [0, 2, 4, 6, 3, 5]),
  (1187, [0, 2, 4, 7, 3, 5]),
  (1110, [4, 2, 0, 3, 6, 7]),
  (13, [0, 2, 3, 5, 6, 7]),
  (1109, [0, 4, 6, 7, 2, 5]),
  (77, [4, 0, 5, 6, 7, 3]),
  (76, [3, 4, 6, 1, 2, 5]),
  (76, [3, 4, 7, 1, 2, 5]),
  (1108, [3, 4, 6, 7, 1, 2]),
  (3, [3, 1, 2, 5, 6, 7]),
  (3, [4, 6, 7, 1, 2, 5]),
  (76, [4, 1, 3, 6, 7, 5]),
  (76, [4, 2, 3, 6, 7, 5])
]
theorem tagsOK228_6 : checkFootprintTags host228 6 tags228_6 = true := by decide +kernel
theorem tagLabelsOK228_6 : checkTagLabels models6 tags228_6 = true := by decide +kernel

theorem valueTagged228_0 : bTagged0 host228 tags228_4 tags228_5 tags228_6 = -3092376741004800000000000 := by decide +kernel
theorem valueTagged228_1 : bTagged1 host228 tags228_4 tags228_5 tags228_6 = -46205042688000000000000 := by decide +kernel
theorem valueTagged228_2 : bTagged2 host228 tags228_4 tags228_5 tags228_6 = 247933979808000000000000 := by decide +kernel
theorem valueTagged228_3 : bTagged3 host228 tags228_4 tags228_5 tags228_6 = 0 := by decide +kernel
theorem valueTagged228_4 : bTagged4 host228 tags228_4 tags228_5 tags228_6 = 0 := by decide +kernel
theorem valueTagged228_5 : bTagged5 host228 tags228_4 tags228_5 tags228_6 = 4447238690663405397292800 := by decide +kernel
theorem valueTagged228_6 : bTagged6 host228 tags228_4 tags228_5 tags228_6 = -15232674574229213376576000 := by decide +kernel
theorem valueTagged228_7 : bTagged7 host228 tags228_4 tags228_5 tags228_6 = -570946081388836773369600 := by decide +kernel
theorem valueTagged228_8 : bTagged8 host228 tags228_4 tags228_5 tags228_6 = -1672371984127832518982400 := by decide +kernel
theorem valueTagged228_9 : bTagged9 host228 tags228_4 tags228_5 tags228_6 = 12974298973472838273408000 := by decide +kernel
theorem valueTagged228_10 : bTagged10 host228 tags228_4 tags228_5 tags228_6 = 0 := by decide +kernel
theorem valueTagged228_11 : bTagged11 host228 tags228_4 tags228_5 tags228_6 = 0 := by decide +kernel
theorem valueTagged228_12 : bTagged12 host228 tags228_4 tags228_5 tags228_6 = -470544706036003777747200 := by decide +kernel
theorem valueTagged228_13 : bTagged13 host228 tags228_4 tags228_5 tags228_6 = 0 := by decide +kernel
theorem valueTagged228_14 : bTagged14 host228 tags228_4 tags228_5 tags228_6 = 0 := by decide +kernel
theorem valueTagged228_15 : bTagged15 host228 tags228_4 tags228_5 tags228_6 = 2410813269137198368051200 := by decide +kernel
theorem valueTagged228_16 : bTagged16 host228 tags228_4 tags228_5 tags228_6 = -225174809735349498086400 := by decide +kernel
theorem valueTagged228_17 : bTagged17 host228 tags228_4 tags228_5 tags228_6 = 700919163304013313451200 := by decide +kernel
theorem valueTagged228_18 : bTagged18 host228 tags228_4 tags228_5 tags228_6 = 1441601557421519223395520 := by decide +kernel
theorem valueTagged228_19 : bTagged19 host228 tags228_4 tags228_5 tags228_6 = -970786511505886277907840 := by decide +kernel
end Erdos23Certificate103R1H8Core
