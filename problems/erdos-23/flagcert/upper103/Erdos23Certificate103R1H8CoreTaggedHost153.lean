import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags153_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (13, [0, 1, 6, 2]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (3, [1, 0, 6, 4]),
  (1, [0, 1, 4, 7]),
  (11, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (3, [1, 0, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (1, [0, 2, 3, 6]),
  (1, [0, 2, 3, 7]),
  (11, [2, 0, 4, 5]),
  (3, [2, 0, 4, 6]),
  (3, [2, 0, 4, 7]),
  (3, [2, 0, 5, 6]),
  (3, [2, 0, 5, 7]),
  (1, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (1, [3, 4, 0, 6]),
  (1, [3, 4, 0, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (3, [1, 3, 6, 2]),
  (1, [1, 3, 2, 7]),
  (13, [2, 5, 1, 4]),
  (12, [1, 2, 4, 6]),
  (1, [2, 4, 1, 7]),
  (13, [1, 5, 2, 6]),
  (3, [5, 1, 2, 7]),
  (1, [1, 6, 2, 7]),
  (13, [1, 3, 4, 5]),
  (13, [1, 3, 4, 6]),
  (3, [3, 1, 4, 7]),
  (11, [1, 3, 5, 6]),
  (3, [1, 3, 5, 7]),
  (3, [1, 3, 6, 7]),
  (3, [1, 5, 6, 4]),
  (1, [1, 5, 4, 7]),
  (1, [1, 6, 4, 7]),
  (3, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (3, [4, 2, 3, 6]),
  (3, [4, 2, 3, 7]),
  (1, [2, 5, 3, 6]),
  (1, [2, 5, 3, 7]),
  (0, [2, 3, 6, 7]),
  (3, [2, 4, 5, 6]),
  (3, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (1, [2, 5, 6, 7]),
  (1, [3, 4, 5, 6]),
  (1, [3, 4, 5, 7]),
  (1, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK153_4 : checkFootprintTags host153 4 tags153_4 = true := by decide +kernel
theorem tagLabelsOK153_4 : checkTagLabels models4 tags153_4 = true := by decide +kernel

def tags153_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (77, [1, 0, 2, 3, 6]),
  (13, [0, 1, 3, 2, 7]),
  (94, [2, 1, 0, 5, 4]),
  (86, [1, 2, 0, 4, 6]),
  (13, [0, 2, 4, 1, 7]),
  (94, [1, 2, 0, 5, 6]),
  (30, [0, 5, 1, 2, 7]),
  (13, [0, 1, 6, 2, 7]),
  (77, [1, 3, 4, 0, 5]),
  (77, [1, 3, 4, 0, 6]),
  (13, [1, 3, 4, 0, 7]),
  (75, [1, 0, 3, 5, 6]),
  (11, [1, 0, 3, 5, 7]),
  (11, [1, 0, 3, 6, 7]),
  (11, [1, 0, 5, 6, 4]),
  (3, [1, 0, 5, 4, 7]),
  (3, [1, 0, 6, 4, 7]),
  (11, [1, 0, 5, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (13, [2, 4, 3, 0, 6]),
  (13, [2, 4, 3, 0, 7]),
  (3, [2, 0, 5, 3, 6]),
  (3, [2, 0, 5, 3, 7]),
  (1, [0, 2, 3, 6, 7]),
  (11, [2, 0, 4, 5, 6]),
  (11, [2, 0, 4, 5, 7]),
  (3, [2, 0, 4, 6, 7]),
  (3, [2, 0, 5, 6, 7]),
  (1, [3, 4, 0, 5, 6]),
  (1, [3, 4, 0, 5, 7]),
  (1, [3, 4, 0, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (0, [0, 4, 5, 6, 7]),
  (236, [1, 2, 4, 3, 5]),
  (86, [1, 4, 3, 2, 6]),
  (13, [3, 4, 2, 1, 7]),
  (77, [1, 5, 2, 3, 6]),
  (13, [1, 5, 2, 3, 7]),
  (3, [1, 3, 6, 2, 7]),
  (86, [1, 2, 5, 4, 6]),
  (13, [2, 5, 1, 4, 7]),
  (12, [1, 2, 4, 6, 7]),
  (13, [1, 5, 2, 6, 7]),
  (77, [1, 3, 4, 5, 6]),
  (13, [1, 3, 4, 5, 7]),
  (13, [1, 3, 4, 6, 7]),
  (11, [1, 3, 5, 6, 7]),
  (3, [1, 5, 6, 4, 7]),
  (13, [2, 4, 3, 5, 6]),
  (13, [2, 4, 3, 5, 7]),
  (3, [4, 2, 3, 6, 7]),
  (1, [2, 5, 3, 6, 7]),
  (3, [2, 4, 5, 6, 7]),
  (1, [3, 4, 5, 6, 7])
]
theorem tagsOK153_5 : checkFootprintTags host153 5 tags153_5 = true := by decide +kernel
theorem tagLabelsOK153_5 : checkTagLabels models5 tags153_5 = true := by decide +kernel

def tags153_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [1, 2, 4, 3, 0, 6]),
  (236, [0, 3, 4, 2, 1, 7]),
  (1118, [1, 2, 0, 5, 3, 6]),
  (94, [1, 2, 0, 5, 3, 7]),
  (77, [1, 0, 2, 3, 6, 7]),
  (1182, [1, 2, 0, 5, 4, 6]),
  (94, [2, 1, 0, 5, 4, 7]),
  (86, [1, 2, 0, 4, 6, 7]),
  (94, [1, 2, 0, 5, 6, 7]),
  (1101, [1, 3, 4, 0, 5, 6]),
  (77, [1, 3, 4, 0, 5, 7]),
  (77, [1, 3, 4, 0, 6, 7]),
  (75, [1, 0, 3, 5, 6, 7]),
  (11, [1, 0, 5, 6, 4, 7]),
  (77, [2, 4, 3, 0, 5, 6]),
  (77, [2, 4, 3, 0, 5, 7]),
  (13, [2, 4, 3, 0, 6, 7]),
  (3, [2, 0, 5, 3, 6, 7]),
  (11, [2, 0, 4, 5, 6, 7]),
  (1, [3, 4, 0, 5, 6, 7]),
  (1260, [1, 2, 4, 3, 5, 6]),
  (236, [1, 2, 4, 3, 5, 7]),
  (86, [1, 4, 3, 2, 6, 7]),
  (77, [1, 5, 2, 3, 6, 7]),
  (86, [1, 2, 5, 4, 6, 7]),
  (77, [1, 3, 4, 5, 6, 7]),
  (13, [2, 4, 3, 5, 6, 7])
]
theorem tagsOK153_6 : checkFootprintTags host153 6 tags153_6 = true := by decide +kernel
theorem tagLabelsOK153_6 : checkTagLabels models6 tags153_6 = true := by decide +kernel

theorem valueTagged153_0 : bTagged0 host153 tags153_4 tags153_5 tags153_6 = -3674257316121600000000000 := by decide +kernel
theorem valueTagged153_1 : bTagged1 host153 tags153_4 tags153_5 tags153_6 = -92410085376000000000000 := by decide +kernel
theorem valueTagged153_2 : bTagged2 host153 tags153_4 tags153_5 tags153_6 = 2193932736000000000000 := by decide +kernel
theorem valueTagged153_3 : bTagged3 host153 tags153_4 tags153_5 tags153_6 = 0 := by decide +kernel
theorem valueTagged153_4 : bTagged4 host153 tags153_4 tags153_5 tags153_6 = 0 := by decide +kernel
theorem valueTagged153_5 : bTagged5 host153 tags153_4 tags153_5 tags153_6 = -3046405917111807740812800 := by decide +kernel
theorem valueTagged153_6 : bTagged6 host153 tags153_4 tags153_5 tags153_6 = 267759684512857390320000 := by decide +kernel
theorem valueTagged153_7 : bTagged7 host153 tags153_4 tags153_5 tags153_6 = 9234838919100035380204800 := by decide +kernel
theorem valueTagged153_8 : bTagged8 host153 tags153_4 tags153_5 tags153_6 = 407599466088992761094400 := by decide +kernel
theorem valueTagged153_9 : bTagged9 host153 tags153_4 tags153_5 tags153_6 = 125238629802484456560000 := by decide +kernel
theorem valueTagged153_10 : bTagged10 host153 tags153_4 tags153_5 tags153_6 = 0 := by decide +kernel
theorem valueTagged153_11 : bTagged11 host153 tags153_4 tags153_5 tags153_6 = 674861868197477639435520 := by decide +kernel
theorem valueTagged153_12 : bTagged12 host153 tags153_4 tags153_5 tags153_6 = 0 := by decide +kernel
theorem valueTagged153_13 : bTagged13 host153 tags153_4 tags153_5 tags153_6 = -1236587160820148653507200 := by decide +kernel
theorem valueTagged153_14 : bTagged14 host153 tags153_4 tags153_5 tags153_6 = -2123371098168883568152800 := by decide +kernel
theorem valueTagged153_15 : bTagged15 host153 tags153_4 tags153_5 tags153_6 = 0 := by decide +kernel
theorem valueTagged153_16 : bTagged16 host153 tags153_4 tags153_5 tags153_6 = 0 := by decide +kernel
theorem valueTagged153_17 : bTagged17 host153 tags153_4 tags153_5 tags153_6 = -713927386377338592712320 := by decide +kernel
theorem valueTagged153_18 : bTagged18 host153 tags153_4 tags153_5 tags153_6 = -382277572241552186692320 := by decide +kernel
theorem valueTagged153_19 : bTagged19 host153 tags153_4 tags153_5 tags153_6 = 498562697315058554110080 := by decide +kernel
end Erdos23Certificate103R1H8Core
