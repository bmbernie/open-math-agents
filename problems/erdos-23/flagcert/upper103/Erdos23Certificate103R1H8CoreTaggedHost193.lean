import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags193_4 : List (RootTag 8) := [
  (13, [0, 1, 3, 2]),
  (13, [0, 2, 4, 1]),
  (30, [0, 5, 1, 2]),
  (11, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [1, 3, 4, 0]),
  (11, [1, 0, 3, 5]),
  (13, [0, 1, 3, 6]),
  (13, [1, 3, 7, 0]),
  (3, [1, 0, 5, 4]),
  (3, [0, 1, 6, 4]),
  (1, [0, 1, 4, 7]),
  (30, [0, 5, 1, 6]),
  (3, [1, 0, 5, 7]),
  (3, [0, 1, 6, 7]),
  (13, [2, 4, 3, 0]),
  (3, [2, 0, 5, 3]),
  (3, [0, 2, 6, 3]),
  (12, [0, 3, 7, 2]),
  (11, [2, 0, 4, 5]),
  (13, [0, 2, 4, 6]),
  (3, [2, 0, 4, 7]),
  (30, [0, 5, 2, 6]),
  (3, [2, 0, 5, 7]),
  (3, [0, 2, 6, 7]),
  (1, [3, 4, 0, 5]),
  (12, [0, 3, 4, 6]),
  (3, [3, 4, 7, 0]),
  (3, [6, 0, 5, 3]),
  (1, [3, 7, 0, 5]),
  (12, [0, 3, 7, 6]),
  (3, [6, 0, 5, 4]),
  (0, [0, 4, 5, 7]),
  (1, [0, 6, 4, 7]),
  (3, [6, 0, 5, 7]),
  (13, [3, 4, 2, 1]),
  (13, [1, 5, 2, 3]),
  (1, [1, 3, 2, 6]),
  (3, [3, 1, 7, 2]),
  (13, [2, 5, 1, 4]),
  (1, [2, 4, 1, 6]),
  (1, [2, 4, 1, 7]),
  (11, [5, 1, 2, 6]),
  (3, [5, 1, 2, 7]),
  (0, [1, 2, 6, 7]),
  (13, [1, 3, 4, 5]),
  (3, [3, 1, 4, 6]),
  (11, [3, 1, 4, 7]),
  (13, [1, 5, 6, 3]),
  (13, [1, 3, 7, 5]),
  (3, [3, 1, 7, 6]),
  (3, [5, 1, 6, 4]),
  (1, [1, 5, 4, 7]),
  (0, [1, 4, 6, 7]),
  (3, [5, 1, 6, 7]),
  (13, [2, 4, 3, 5]),
  (3, [4, 2, 3, 6]),
  (13, [3, 4, 2, 7]),
  (3, [5, 2, 6, 3]),
  (12, [2, 3, 7, 5]),
  (1, [3, 7, 2, 6]),
  (13, [2, 5, 6, 4]),
  (3, [2, 4, 5, 7]),
  (1, [2, 4, 6, 7]),
  (3, [5, 2, 6, 7]),
  (12, [3, 5, 6, 4]),
  (3, [3, 4, 7, 5]),
  (3, [3, 4, 7, 6]),
  (12, [3, 5, 6, 7]),
  (1, [5, 6, 4, 7])
]
theorem tagsOK193_4 : checkFootprintTags host193 4 tags193_4 = true := by decide +kernel
theorem tagLabelsOK193_4 : checkTagLabels models4 tags193_4 = true := by decide +kernel

def tags193_5 : List (RootTag 8) := [
  (236, [0, 3, 4, 2, 1]),
  (94, [1, 2, 0, 5, 3]),
  (77, [0, 1, 3, 2, 6]),
  (86, [0, 3, 1, 7, 2]),
  (94, [2, 1, 0, 5, 4]),
  (77, [0, 2, 4, 1, 6]),
  (13, [0, 2, 4, 1, 7]),
  (222, [0, 5, 1, 2, 6]),
  (30, [0, 5, 1, 2, 7]),
  (11, [0, 1, 2, 6, 7]),
  (77, [1, 3, 4, 0, 5]),
  (86, [0, 3, 1, 4, 6]),
  (77, [3, 1, 0, 4, 7]),
  (94, [1, 6, 0, 5, 3]),
  (77, [1, 3, 7, 0, 5]),
  (86, [0, 3, 1, 7, 6]),
  (30, [0, 5, 1, 6, 4]),
  (3, [1, 0, 5, 4, 7]),
  (3, [0, 1, 6, 4, 7]),
  (30, [0, 5, 1, 6, 7]),
  (77, [2, 4, 3, 0, 5]),
  (86, [0, 4, 2, 3, 6]),
  (86, [2, 3, 4, 7, 0]),
  (30, [0, 5, 2, 6, 3]),
  (76, [2, 3, 7, 0, 5]),
  (76, [0, 3, 7, 2, 6]),
  (94, [2, 6, 0, 5, 4]),
  (11, [2, 0, 4, 5, 7]),
  (13, [0, 2, 4, 6, 7]),
  (30, [0, 5, 2, 6, 7]),
  (76, [6, 3, 4, 0, 5]),
  (3, [3, 4, 7, 0, 5]),
  (76, [3, 0, 6, 4, 7]),
  (76, [6, 3, 7, 0, 5]),
  (3, [6, 0, 5, 4, 7]),
  (236, [1, 2, 4, 3, 5]),
  (13, [3, 4, 2, 1, 6]),
  (77, [3, 4, 2, 1, 7]),
  (77, [5, 1, 3, 2, 6]),
  (86, [3, 5, 1, 2, 7]),
  (3, [3, 1, 7, 2, 6]),
  (77, [5, 2, 4, 1, 6]),
  (13, [2, 5, 1, 4, 7]),
  (1, [2, 4, 1, 6, 7]),
  (11, [5, 1, 2, 6, 7]),
  (86, [3, 5, 1, 6, 4]),
  (77, [3, 1, 5, 4, 7]),
  (11, [3, 1, 4, 7, 6]),
  (86, [3, 5, 1, 6, 7]),
  (3, [5, 1, 6, 4, 7]),
  (86, [4, 5, 2, 6, 3]),
  (86, [2, 3, 4, 7, 5]),
  (13, [3, 4, 2, 7, 6]),
  (76, [5, 3, 7, 2, 6]),
  (13, [2, 5, 6, 4, 7]),
  (76, [3, 5, 6, 4, 7])
]
theorem tagsOK193_5 : checkFootprintTags host193 5 tags193_5 = true := by decide +kernel
theorem tagLabelsOK193_5 : checkTagLabels models5 tags193_5 = true := by decide +kernel

def tags193_6 : List (RootTag 8) := [
  (3308, [1, 2, 4, 3, 0, 5]),
  (1260, [0, 3, 4, 2, 1, 6]),
  (1260, [3, 0, 2, 4, 1, 7]),
  (3302, [0, 5, 1, 3, 2, 6]),
  (3298, [1, 2, 3, 7, 0, 5]),
  (1110, [0, 3, 1, 7, 2, 6]),
  (3302, [0, 5, 2, 4, 1, 6]),
  (94, [2, 1, 0, 5, 4, 7]),
  (77, [0, 2, 4, 1, 6, 7]),
  (222, [0, 5, 1, 2, 6, 7]),
  (3298, [1, 6, 3, 4, 0, 5]),
  (1109, [1, 3, 4, 7, 0, 5]),
  (1110, [3, 0, 1, 6, 4, 7]),
  (3298, [1, 6, 3, 7, 0, 5]),
  (30, [0, 5, 1, 6, 4, 7]),
  (3298, [2, 6, 4, 3, 0, 5]),
  (1110, [2, 3, 4, 7, 0, 5]),
  (1196, [0, 3, 4, 2, 7, 6]),
  (3296, [0, 5, 3, 7, 2, 6]),
  (94, [2, 6, 0, 5, 4, 7]),
  (1108, [3, 6, 0, 5, 4, 7]),
  (1260, [5, 3, 4, 2, 1, 6]),
  (1260, [3, 2, 5, 1, 4, 7]),
  (77, [3, 4, 2, 1, 7, 6]),
  (1110, [5, 3, 1, 7, 2, 6]),
  (77, [5, 2, 4, 1, 6, 7]),
  (1110, [3, 5, 1, 6, 4, 7]),
  (1196, [3, 5, 2, 4, 6, 7])
]
theorem tagsOK193_6 : checkFootprintTags host193 6 tags193_6 = true := by decide +kernel
theorem tagLabelsOK193_6 : checkTagLabels models6 tags193_6 = true := by decide +kernel

theorem valueTagged193_0 : bTagged0 host193 tags193_4 tags193_5 tags193_6 = -58082513356800000000000 := by decide +kernel
theorem valueTagged193_1 : bTagged1 host193 tags193_4 tags193_5 tags193_6 = 0 := by decide +kernel
theorem valueTagged193_2 : bTagged2 host193 tags193_4 tags193_5 tags193_6 = -113690740800000000000000 := by decide +kernel
theorem valueTagged193_3 : bTagged3 host193 tags193_4 tags193_5 tags193_6 = -752656435276385467537920 := by decide +kernel
theorem valueTagged193_4 : bTagged4 host193 tags193_4 tags193_5 tags193_6 = 0 := by decide +kernel
theorem valueTagged193_5 : bTagged5 host193 tags193_4 tags193_5 tags193_6 = 0 := by decide +kernel
theorem valueTagged193_6 : bTagged6 host193 tags193_4 tags193_5 tags193_6 = 5853202859007012519187200 := by decide +kernel
theorem valueTagged193_7 : bTagged7 host193 tags193_4 tags193_5 tags193_6 = 186503342236064886384000 := by decide +kernel
theorem valueTagged193_8 : bTagged8 host193 tags193_4 tags193_5 tags193_6 = -5669112416828794531948800 := by decide +kernel
theorem valueTagged193_9 : bTagged9 host193 tags193_4 tags193_5 tags193_6 = 0 := by decide +kernel
theorem valueTagged193_10 : bTagged10 host193 tags193_4 tags193_5 tags193_6 = -3561817281074477823456000 := by decide +kernel
theorem valueTagged193_11 : bTagged11 host193 tags193_4 tags193_5 tags193_6 = -3516550352639545355539200 := by decide +kernel
theorem valueTagged193_12 : bTagged12 host193 tags193_4 tags193_5 tags193_6 = 13656027424722902379100800 := by decide +kernel
theorem valueTagged193_13 : bTagged13 host193 tags193_4 tags193_5 tags193_6 = -5252259720529583061552000 := by decide +kernel
theorem valueTagged193_14 : bTagged14 host193 tags193_4 tags193_5 tags193_6 = 0 := by decide +kernel
theorem valueTagged193_15 : bTagged15 host193 tags193_4 tags193_5 tags193_6 = -2951424436218526280361600 := by decide +kernel
theorem valueTagged193_16 : bTagged16 host193 tags193_4 tags193_5 tags193_6 = -786133869610655098195200 := by decide +kernel
theorem valueTagged193_17 : bTagged17 host193 tags193_4 tags193_5 tags193_6 = 3217587245551270421436480 := by decide +kernel
theorem valueTagged193_18 : bTagged18 host193 tags193_4 tags193_5 tags193_6 = -564595713101942437010880 := by decide +kernel
theorem valueTagged193_19 : bTagged19 host193 tags193_4 tags193_5 tags193_6 = 254791074924701702261760 := by decide +kernel
end Erdos23Certificate103R1H8Core
