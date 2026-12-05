import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags188_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (13, [0, 2, 6, 1]),
  (13, [0, 2, 7, 1]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (13, [1, 3, 6, 0]),
  (3, [1, 0, 3, 7]),
  (3, [1, 0, 5, 4]),
  (1, [0, 1, 4, 6]),
  (1, [0, 1, 4, 7]),
  (3, [1, 0, 5, 6]),
  (3, [1, 0, 5, 7]),
  (1, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (13, [2, 6, 3, 0]),
  (3, [2, 0, 7, 3]),
  (11, [2, 0, 4, 5]),
  (11, [2, 0, 4, 6]),
  (11, [2, 0, 4, 7]),
  (11, [2, 0, 5, 6]),
  (11, [2, 0, 5, 7]),
  (11, [2, 0, 6, 7]),
  (1, [3, 4, 0, 5]),
  (3, [3, 4, 6, 0]),
  (1, [3, 4, 0, 7]),
  (1, [3, 6, 0, 5]),
  (0, [0, 3, 5, 7]),
  (1, [3, 6, 0, 7]),
  (0, [0, 4, 5, 6]),
  (0, [0, 4, 5, 7]),
  (0, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (13, [3, 6, 2, 1]),
  (12, [1, 2, 7, 3]),
  (13, [2, 5, 1, 4]),
  (3, [2, 4, 6, 1]),
  (3, [2, 4, 7, 1]),
  (13, [2, 5, 1, 6]),
  (13, [2, 5, 1, 7]),
  (3, [2, 6, 7, 1]),
  (13, [1, 3, 4, 5]),
  (11, [3, 1, 4, 6]),
  (3, [3, 1, 4, 7]),
  (13, [1, 3, 6, 5]),
  (3, [1, 3, 5, 7]),
  (3, [3, 1, 6, 7]),
  (1, [1, 5, 4, 6]),
  (1, [1, 5, 4, 7]),
  (0, [1, 4, 6, 7]),
  (1, [1, 5, 6, 7]),
  (13, [2, 4, 3, 5]),
  (30, [2, 3, 4, 6]),
  (13, [2, 4, 3, 7]),
  (13, [2, 6, 3, 5]),
  (3, [2, 5, 7, 3]),
  (13, [2, 6, 3, 7]),
  (11, [2, 4, 5, 6]),
  (11, [2, 4, 5, 7]),
  (11, [2, 4, 6, 7]),
  (11, [2, 5, 6, 7]),
  (3, [3, 4, 6, 5]),
  (1, [3, 4, 5, 7]),
  (3, [3, 4, 6, 7]),
  (1, [3, 6, 5, 7]),
  (0, [4, 5, 6, 7])
]
theorem tagsOK188_4 : checkFootprintTags host188 4 tags188_4 = true := by decide +kernel
theorem tagLabelsOK188_4 : checkTagLabels models4 tags188_4 = true := by decide +kernel

def tags188_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (236, [0, 3, 6, 2, 1]),
  (86, [1, 2, 0, 7, 3]),
  (94, [2, 1, 0, 5, 4]),
  (77, [2, 0, 1, 4, 6]),
  (77, [2, 0, 1, 4, 7]),
  (94, [2, 1, 0, 5, 6]),
  (94, [2, 1, 0, 5, 7]),
  (77, [2, 0, 1, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (77, [3, 1, 0, 4, 6]),
  (13, [1, 3, 4, 0, 7]),
  (77, [1, 3, 6, 0, 5]),
  (11, [1, 0, 3, 5, 7]),
  (13, [1, 3, 6, 0, 7]),
  (3, [1, 0, 5, 4, 6]),
  (3, [1, 0, 5, 4, 7]),
  (1, [0, 1, 4, 6, 7]),
  (3, [1, 0, 5, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (94, [2, 3, 4, 6, 0]),
  (77, [2, 4, 3, 0, 7]),
  (77, [2, 6, 3, 0, 5]),
  (11, [2, 0, 5, 7, 3]),
  (77, [2, 6, 3, 0, 7]),
  (75, [2, 0, 4, 5, 6]),
  (75, [2, 0, 4, 5, 7]),
  (75, [2, 0, 4, 6, 7]),
  (75, [2, 0, 5, 6, 7]),
  (3, [3, 4, 6, 0, 5]),
  (1, [3, 4, 0, 5, 7]),
  (3, [3, 4, 6, 0, 7]),
  (1, [3, 6, 0, 5, 7]),
  (0, [0, 4, 5, 6, 7]),
  (236, [1, 2, 4, 3, 5]),
  (94, [3, 2, 4, 6, 1]),
  (86, [2, 3, 4, 1, 7]),
  (236, [1, 2, 6, 3, 5]),
  (86, [1, 2, 5, 7, 3]),
  (86, [2, 3, 6, 1, 7]),
  (77, [2, 5, 1, 4, 6]),
  (77, [2, 5, 1, 4, 7]),
  (11, [2, 4, 6, 7, 1]),
  (77, [2, 5, 1, 6, 7]),
  (77, [3, 1, 5, 4, 6]),
  (13, [1, 3, 4, 5, 7]),
  (11, [3, 1, 4, 6, 7]),
  (13, [1, 3, 6, 5, 7]),
  (1, [1, 5, 4, 6, 7]),
  (94, [2, 3, 4, 6, 5]),
  (77, [2, 4, 3, 5, 7]),
  (94, [2, 3, 4, 6, 7]),
  (77, [2, 6, 3, 5, 7]),
  (75, [2, 4, 5, 6, 7]),
  (3, [3, 4, 6, 5, 7])
]
theorem tagsOK188_5 : checkFootprintTags host188 5 tags188_5 = true := by decide +kernel
theorem tagLabelsOK188_5 : checkTagLabels models5 tags188_5 = true := by decide +kernel

def tags188_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (3308, [2, 3, 1, 0, 4, 6]),
  (1260, [2, 1, 3, 4, 0, 7]),
  (3308, [1, 2, 6, 3, 0, 5]),
  (1182, [1, 2, 0, 5, 7, 3]),
  (1260, [2, 1, 3, 6, 0, 7]),
  (1118, [2, 1, 0, 5, 4, 6]),
  (1118, [2, 1, 0, 5, 4, 7]),
  (1101, [2, 0, 1, 4, 6, 7]),
  (1118, [2, 1, 0, 5, 6, 7]),
  (1109, [1, 3, 4, 6, 0, 5]),
  (77, [1, 3, 4, 0, 5, 7]),
  (77, [3, 1, 0, 4, 6, 7]),
  (77, [1, 3, 6, 0, 5, 7]),
  (3, [1, 0, 5, 4, 6, 7]),
  (1118, [2, 3, 4, 6, 0, 5]),
  (1101, [2, 4, 3, 0, 5, 7]),
  (1118, [2, 3, 4, 6, 0, 7]),
  (1101, [2, 6, 3, 0, 5, 7]),
  (1099, [2, 0, 4, 5, 6, 7]),
  (3, [3, 4, 6, 0, 5, 7]),
  (3308, [2, 3, 1, 5, 4, 6]),
  (1260, [2, 1, 3, 4, 5, 7]),
  (1182, [2, 3, 4, 6, 1, 7]),
  (1260, [2, 1, 3, 6, 5, 7]),
  (1101, [2, 5, 1, 4, 6, 7]),
  (77, [3, 1, 5, 4, 6, 7]),
  (1118, [2, 3, 4, 6, 5, 7])
]
theorem tagsOK188_6 : checkFootprintTags host188 6 tags188_6 = true := by decide +kernel
theorem tagLabelsOK188_6 : checkTagLabels models6 tags188_6 = true := by decide +kernel

theorem valueTagged188_0 : bTagged0 host188 tags188_4 tags188_5 tags188_6 = 4249231879219200000000000 := by decide +kernel
theorem valueTagged188_1 : bTagged1 host188 tags188_4 tags188_5 tags188_6 = -134214647808000000000000 := by decide +kernel
theorem valueTagged188_2 : bTagged2 host188 tags188_4 tags188_5 tags188_6 = -1915014143520000000000000 := by decide +kernel
theorem valueTagged188_3 : bTagged3 host188 tags188_4 tags188_5 tags188_6 = 0 := by decide +kernel
theorem valueTagged188_4 : bTagged4 host188 tags188_4 tags188_5 tags188_6 = 0 := by decide +kernel
theorem valueTagged188_5 : bTagged5 host188 tags188_4 tags188_5 tags188_6 = -844037890088999093452800 := by decide +kernel
theorem valueTagged188_6 : bTagged6 host188 tags188_4 tags188_5 tags188_6 = 6637171879624533048345600 := by decide +kernel
theorem valueTagged188_7 : bTagged7 host188 tags188_4 tags188_5 tags188_6 = -4875331648233551992704000 := by decide +kernel
theorem valueTagged188_8 : bTagged8 host188 tags188_4 tags188_5 tags188_6 = -7345014176621562232924800 := by decide +kernel
theorem valueTagged188_9 : bTagged9 host188 tags188_4 tags188_5 tags188_6 = 2216330145948818698560000 := by decide +kernel
theorem valueTagged188_10 : bTagged10 host188 tags188_4 tags188_5 tags188_6 = 0 := by decide +kernel
theorem valueTagged188_11 : bTagged11 host188 tags188_4 tags188_5 tags188_6 = 2260528551462786369177600 := by decide +kernel
theorem valueTagged188_12 : bTagged12 host188 tags188_4 tags188_5 tags188_6 = 0 := by decide +kernel
theorem valueTagged188_13 : bTagged13 host188 tags188_4 tags188_5 tags188_6 = -216520017064071801984000 := by decide +kernel
theorem valueTagged188_14 : bTagged14 host188 tags188_4 tags188_5 tags188_6 = 0 := by decide +kernel
theorem valueTagged188_15 : bTagged15 host188 tags188_4 tags188_5 tags188_6 = 0 := by decide +kernel
theorem valueTagged188_16 : bTagged16 host188 tags188_4 tags188_5 tags188_6 = 3838290540825600000000000 := by decide +kernel
theorem valueTagged188_17 : bTagged17 host188 tags188_4 tags188_5 tags188_6 = -1708914000283404875854080 := by decide +kernel
theorem valueTagged188_18 : bTagged18 host188 tags188_4 tags188_5 tags188_6 = -1678780576489779375068160 := by decide +kernel
theorem valueTagged188_19 : bTagged19 host188 tags188_4 tags188_5 tags188_6 = -541977633122338523556480 := by decide +kernel
end Erdos23Certificate103R1H8Core
