import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags213_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (11, [0, 1, 2, 5]),
  (11, [0, 1, 2, 6]),
  (11, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (13, [0, 1, 3, 5]),
  (13, [0, 1, 3, 6]),
  (13, [0, 1, 3, 7]),
  (11, [0, 1, 4, 5]),
  (11, [0, 1, 4, 6]),
  (11, [0, 1, 4, 7]),
  (11, [0, 1, 5, 6]),
  (11, [0, 1, 5, 7]),
  (11, [0, 1, 6, 7]),
  (13, [0, 2, 3, 4]),
  (13, [0, 2, 3, 5]),
  (13, [0, 2, 3, 6]),
  (13, [0, 2, 3, 7]),
  (11, [0, 2, 4, 5]),
  (11, [0, 2, 4, 6]),
  (11, [0, 2, 4, 7]),
  (11, [0, 2, 5, 6]),
  (11, [0, 2, 5, 7]),
  (11, [0, 2, 6, 7]),
  (3, [0, 4, 5, 3]),
  (3, [0, 4, 6, 3]),
  (3, [0, 4, 7, 3]),
  (3, [0, 5, 6, 3]),
  (3, [0, 5, 7, 3]),
  (3, [0, 6, 7, 3]),
  (11, [0, 4, 5, 6]),
  (11, [0, 4, 5, 7]),
  (11, [0, 4, 6, 7]),
  (11, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (0, [1, 2, 4, 5]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (0, [1, 2, 5, 6]),
  (0, [1, 2, 5, 7]),
  (0, [1, 2, 6, 7]),
  (1, [1, 3, 4, 5]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (1, [1, 3, 5, 6]),
  (1, [1, 3, 5, 7]),
  (1, [1, 3, 6, 7]),
  (0, [1, 4, 5, 6]),
  (0, [1, 4, 5, 7]),
  (0, [1, 4, 6, 7]),
  (0, [1, 5, 6, 7]),
  (1, [2, 3, 4, 5]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (1, [2, 3, 5, 6]),
  (1, [2, 3, 5, 7]),
  (1, [2, 3, 6, 7]),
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
theorem tagsOK213_4 : checkFootprintTags host213 4 tags213_4 = true := by decide +kernel
theorem tagLabelsOK213_4 : checkTagLabels models4 tags213_4 = true := by decide +kernel

def tags213_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [0, 3, 1, 2, 5]),
  (94, [0, 3, 1, 2, 6]),
  (94, [0, 3, 1, 2, 7]),
  (75, [0, 1, 2, 4, 5]),
  (75, [0, 1, 2, 4, 6]),
  (75, [0, 1, 2, 4, 7]),
  (75, [0, 1, 2, 5, 6]),
  (75, [0, 1, 2, 5, 7]),
  (75, [0, 1, 2, 6, 7]),
  (77, [0, 1, 3, 4, 5]),
  (77, [0, 1, 3, 4, 6]),
  (77, [0, 1, 3, 4, 7]),
  (77, [0, 1, 3, 5, 6]),
  (77, [0, 1, 3, 5, 7]),
  (77, [0, 1, 3, 6, 7]),
  (75, [0, 1, 4, 5, 6]),
  (75, [0, 1, 4, 5, 7]),
  (75, [0, 1, 4, 6, 7]),
  (75, [0, 1, 5, 6, 7]),
  (77, [0, 2, 3, 4, 5]),
  (77, [0, 2, 3, 4, 6]),
  (77, [0, 2, 3, 4, 7]),
  (77, [0, 2, 3, 5, 6]),
  (77, [0, 2, 3, 5, 7]),
  (77, [0, 2, 3, 6, 7]),
  (75, [0, 2, 4, 5, 6]),
  (75, [0, 2, 4, 5, 7]),
  (75, [0, 2, 4, 6, 7]),
  (75, [0, 2, 5, 6, 7]),
  (11, [0, 4, 5, 6, 3]),
  (11, [0, 4, 5, 7, 3]),
  (11, [0, 4, 6, 7, 3]),
  (11, [0, 5, 6, 7, 3]),
  (75, [0, 4, 5, 6, 7]),
  (3, [3, 1, 2, 4, 5]),
  (3, [3, 1, 2, 4, 6]),
  (3, [3, 1, 2, 4, 7]),
  (3, [3, 1, 2, 5, 6]),
  (3, [3, 1, 2, 5, 7]),
  (3, [3, 1, 2, 6, 7]),
  (0, [1, 2, 4, 5, 6]),
  (0, [1, 2, 4, 5, 7]),
  (0, [1, 2, 4, 6, 7]),
  (0, [1, 2, 5, 6, 7]),
  (1, [1, 3, 4, 5, 6]),
  (1, [1, 3, 4, 5, 7]),
  (1, [1, 3, 4, 6, 7]),
  (1, [1, 3, 5, 6, 7]),
  (0, [1, 4, 5, 6, 7]),
  (1, [2, 3, 4, 5, 6]),
  (1, [2, 3, 4, 5, 7]),
  (1, [2, 3, 4, 6, 7]),
  (1, [2, 3, 5, 6, 7]),
  (0, [2, 4, 5, 6, 7]),
  (0, [3, 4, 5, 6, 7])
]
theorem tagsOK213_5 : checkFootprintTags host213 5 tags213_5 = true := by decide +kernel
theorem tagLabelsOK213_5 : checkTagLabels models5 tags213_5 = true := by decide +kernel

def tags213_6 : List (RootTag 8) := [
  (1118, [0, 3, 1, 2, 4, 5]),
  (1118, [0, 3, 1, 2, 4, 6]),
  (1118, [0, 3, 1, 2, 4, 7]),
  (1118, [0, 3, 1, 2, 5, 6]),
  (1118, [0, 3, 1, 2, 5, 7]),
  (1118, [0, 3, 1, 2, 6, 7]),
  (1099, [0, 1, 2, 4, 5, 6]),
  (1099, [0, 1, 2, 4, 5, 7]),
  (1099, [0, 1, 2, 4, 6, 7]),
  (1099, [0, 1, 2, 5, 6, 7]),
  (1101, [0, 1, 3, 4, 5, 6]),
  (1101, [0, 1, 3, 4, 5, 7]),
  (1101, [0, 1, 3, 4, 6, 7]),
  (1101, [0, 1, 3, 5, 6, 7]),
  (1099, [0, 1, 4, 5, 6, 7]),
  (1101, [0, 2, 3, 4, 5, 6]),
  (1101, [0, 2, 3, 4, 5, 7]),
  (1101, [0, 2, 3, 4, 6, 7]),
  (1101, [0, 2, 3, 5, 6, 7]),
  (1099, [0, 2, 4, 5, 6, 7]),
  (75, [0, 4, 5, 6, 7, 3]),
  (3, [3, 1, 2, 4, 5, 6]),
  (3, [3, 1, 2, 4, 5, 7]),
  (3, [3, 1, 2, 4, 6, 7]),
  (3, [3, 1, 2, 5, 6, 7]),
  (0, [1, 2, 4, 5, 6, 7]),
  (1, [1, 3, 4, 5, 6, 7]),
  (1, [2, 3, 4, 5, 6, 7])
]
theorem tagsOK213_6 : checkFootprintTags host213 6 tags213_6 = true := by decide +kernel
theorem tagLabelsOK213_6 : checkTagLabels models6 tags213_6 = true := by decide +kernel

theorem valueTagged213_0 : bTagged0 host213 tags213_4 tags213_5 tags213_6 = 9030681107251200000000000 := by decide +kernel
theorem valueTagged213_2 : bTagged2 host213 tags213_4 tags213_5 tags213_6 = 4616817043680000000000000 := by decide +kernel
theorem valueTagged213_3 : bTagged3 host213 tags213_4 tags213_5 tags213_6 = 0 := by decide +kernel
theorem valueTagged213_5 : bTagged5 host213 tags213_4 tags213_5 tags213_6 = -9514182914872642392595200 := by decide +kernel
theorem valueTagged213_6 : bTagged6 host213 tags213_4 tags213_5 tags213_6 = 0 := by decide +kernel
theorem valueTagged213_7 : bTagged7 host213 tags213_4 tags213_5 tags213_6 = -7623498027004966597248000 := by decide +kernel
theorem valueTagged213_8 : bTagged8 host213 tags213_4 tags213_5 tags213_6 = 4792705145564747188608000 := by decide +kernel
theorem valueTagged213_9 : bTagged9 host213 tags213_4 tags213_5 tags213_6 = 0 := by decide +kernel
theorem valueTagged213_10 : bTagged10 host213 tags213_4 tags213_5 tags213_6 = 0 := by decide +kernel
theorem valueTagged213_11 : bTagged11 host213 tags213_4 tags213_5 tags213_6 = 0 := by decide +kernel
theorem valueTagged213_12 : bTagged12 host213 tags213_4 tags213_5 tags213_6 = 0 := by decide +kernel
theorem valueTagged213_13 : bTagged13 host213 tags213_4 tags213_5 tags213_6 = 0 := by decide +kernel
theorem valueTagged213_14 : bTagged14 host213 tags213_4 tags213_5 tags213_6 = -4714136463305183705568000 := by decide +kernel
theorem valueTagged213_15 : bTagged15 host213 tags213_4 tags213_5 tags213_6 = 0 := by decide +kernel
theorem valueTagged213_16 : bTagged16 host213 tags213_4 tags213_5 tags213_6 = 3849146796211200000000000 := by decide +kernel
theorem valueTagged213_17 : bTagged17 host213 tags213_4 tags213_5 tags213_6 = 3302944672043435758137600 := by decide +kernel
theorem valueTagged213_18 : bTagged18 host213 tags213_4 tags213_5 tags213_6 = -2496624285948124877769600 := by decide +kernel
theorem valueTagged213_19 : bTagged19 host213 tags213_4 tags213_5 tags213_6 = 1215293243718663090078720 := by decide +kernel
end Erdos23Certificate103R1H8Core
