import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags258_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (3, [0, 1, 2, 5]),
  (3, [0, 1, 2, 6]),
  (3, [0, 1, 2, 7]),
  (13, [0, 1, 3, 4]),
  (3, [1, 0, 3, 5]),
  (3, [1, 0, 3, 6]),
  (3, [1, 0, 3, 7]),
  (13, [0, 4, 5, 1]),
  (3, [0, 1, 4, 6]),
  (3, [0, 1, 4, 7]),
  (12, [0, 5, 6, 1]),
  (1, [0, 1, 5, 7]),
  (12, [0, 6, 7, 1]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (3, [2, 0, 3, 6]),
  (3, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (3, [0, 2, 4, 6]),
  (3, [0, 2, 4, 7]),
  (12, [0, 5, 6, 2]),
  (1, [0, 2, 5, 7]),
  (12, [0, 6, 7, 2]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (1, [0, 4, 3, 7]),
  (1, [5, 6, 0, 3]),
  (0, [0, 3, 5, 7]),
  (1, [6, 7, 0, 3]),
  (13, [4, 5, 6, 0]),
  (3, [4, 0, 5, 7]),
  (12, [0, 6, 7, 4]),
  (3, [6, 5, 7, 0]),
  (3, [3, 1, 2, 4]),
  (3, [3, 1, 2, 5]),
  (3, [3, 1, 2, 6]),
  (3, [3, 1, 2, 7]),
  (1, [4, 5, 1, 2]),
  (0, [1, 2, 4, 6]),
  (0, [1, 2, 4, 7]),
  (1, [5, 6, 1, 2]),
  (0, [1, 2, 5, 7]),
  (1, [6, 7, 1, 2]),
  (12, [1, 4, 5, 3]),
  (1, [1, 3, 4, 6]),
  (1, [1, 3, 4, 7]),
  (12, [1, 5, 6, 3]),
  (1, [1, 3, 5, 7]),
  (12, [1, 6, 7, 3]),
  (3, [5, 4, 6, 1]),
  (1, [4, 5, 1, 7]),
  (1, [6, 7, 1, 4]),
  (3, [6, 5, 7, 1]),
  (12, [2, 4, 5, 3]),
  (1, [2, 3, 4, 6]),
  (1, [2, 3, 4, 7]),
  (12, [2, 5, 6, 3]),
  (1, [2, 3, 5, 7]),
  (12, [2, 6, 7, 3]),
  (3, [5, 4, 6, 2]),
  (1, [4, 5, 2, 7]),
  (1, [6, 7, 2, 4]),
  (3, [6, 5, 7, 2]),
  (3, [5, 4, 6, 3]),
  (1, [4, 5, 3, 7]),
  (1, [6, 7, 3, 4]),
  (3, [6, 5, 7, 3]),
  (13, [5, 6, 7, 4])
]
theorem tagsOK258_4 : checkFootprintTags host258 4 tags258_4 = true := by decide +kernel
theorem tagLabelsOK258_4 : checkTagLabels models4 tags258_4 = true := by decide +kernel

def tags258_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (30, [0, 3, 1, 2, 5]),
  (30, [0, 3, 1, 2, 6]),
  (30, [0, 3, 1, 2, 7]),
  (77, [0, 4, 5, 1, 2]),
  (11, [0, 1, 2, 4, 6]),
  (11, [0, 1, 2, 4, 7]),
  (76, [0, 5, 6, 1, 2]),
  (3, [0, 1, 2, 5, 7]),
  (76, [0, 6, 7, 1, 2]),
  (86, [1, 4, 0, 5, 3]),
  (13, [0, 1, 3, 4, 6]),
  (13, [0, 1, 3, 4, 7]),
  (76, [1, 5, 6, 0, 3]),
  (3, [1, 0, 3, 5, 7]),
  (76, [1, 6, 7, 0, 3]),
  (86, [0, 5, 4, 6, 1]),
  (13, [0, 4, 5, 1, 7]),
  (76, [0, 6, 7, 1, 4]),
  (76, [6, 0, 1, 5, 7]),
  (86, [2, 4, 0, 5, 3]),
  (13, [0, 2, 3, 4, 6]),
  (13, [0, 2, 3, 4, 7]),
  (76, [2, 5, 6, 0, 3]),
  (3, [2, 0, 3, 5, 7]),
  (76, [2, 6, 7, 0, 3]),
  (86, [0, 5, 4, 6, 2]),
  (13, [0, 4, 5, 2, 7]),
  (76, [0, 6, 7, 2, 4]),
  (76, [6, 0, 2, 5, 7]),
  (13, [4, 5, 6, 0, 3]),
  (3, [4, 0, 5, 3, 7]),
  (12, [0, 6, 7, 4, 3]),
  (3, [6, 5, 7, 0, 3]),
  (86, [4, 6, 5, 7, 0]),
  (76, [3, 4, 5, 1, 2]),
  (3, [3, 1, 2, 4, 6]),
  (3, [3, 1, 2, 4, 7]),
  (76, [3, 5, 6, 1, 2]),
  (3, [3, 1, 2, 5, 7]),
  (76, [3, 6, 7, 1, 2]),
  (3, [5, 4, 6, 1, 2]),
  (1, [4, 5, 1, 2, 7]),
  (1, [6, 7, 1, 2, 4]),
  (3, [6, 5, 7, 1, 2]),
  (76, [5, 1, 3, 4, 6]),
  (12, [1, 4, 5, 3, 7]),
  (12, [1, 6, 7, 3, 4]),
  (76, [6, 1, 3, 5, 7]),
  (13, [5, 6, 7, 4, 1]),
  (76, [5, 2, 3, 4, 6]),
  (12, [2, 4, 5, 3, 7]),
  (12, [2, 6, 7, 3, 4]),
  (76, [6, 2, 3, 5, 7]),
  (13, [5, 6, 7, 4, 2]),
  (13, [5, 6, 7, 4, 3])
]
theorem tagsOK258_5 : checkFootprintTags host258 5 tags258_5 = true := by decide +kernel
theorem tagLabelsOK258_5 : checkTagLabels models5 tags258_5 = true := by decide +kernel

def tags258_6 : List (RootTag 8) := [
  (3298, [0, 3, 4, 5, 1, 2]),
  (94, [0, 3, 1, 2, 4, 6]),
  (94, [0, 3, 1, 2, 4, 7]),
  (3296, [0, 3, 5, 6, 1, 2]),
  (30, [0, 3, 1, 2, 5, 7]),
  (3296, [0, 3, 6, 7, 1, 2]),
  (1110, [0, 5, 4, 6, 1, 2]),
  (77, [0, 4, 5, 1, 2, 7]),
  (1100, [0, 6, 7, 1, 2, 4]),
  (1108, [0, 6, 5, 7, 1, 2]),
  (1196, [1, 5, 4, 0, 6, 3]),
  (86, [1, 4, 0, 5, 3, 7]),
  (1185, [0, 1, 6, 7, 3, 4]),
  (1108, [1, 6, 5, 7, 0, 3]),
  (1196, [0, 6, 5, 4, 7, 1]),
  (1196, [2, 5, 4, 0, 6, 3]),
  (86, [2, 4, 0, 5, 3, 7]),
  (1185, [0, 2, 6, 7, 3, 4]),
  (1108, [2, 6, 5, 7, 0, 3]),
  (1196, [0, 6, 5, 4, 7, 2]),
  (86, [4, 6, 5, 7, 0, 3]),
  (1108, [3, 5, 4, 6, 1, 2]),
  (76, [3, 4, 5, 1, 2, 7]),
  (76, [3, 6, 7, 1, 2, 4]),
  (1108, [3, 6, 5, 7, 1, 2]),
  (13, [5, 6, 7, 4, 1, 2]),
  (1185, [5, 6, 1, 3, 7, 4]),
  (1185, [5, 6, 2, 3, 7, 4])
]
theorem tagsOK258_6 : checkFootprintTags host258 6 tags258_6 = true := by decide +kernel
theorem tagLabelsOK258_6 : checkTagLabels models6 tags258_6 = true := by decide +kernel

theorem valueTagged258_0 : bTagged0 host258 tags258_4 tags258_5 tags258_6 = -9343132602739200000000000 := by decide +kernel
theorem valueTagged258_1 : bTagged1 host258 tags258_4 tags258_5 tags258_6 = 0 := by decide +kernel
theorem valueTagged258_2 : bTagged2 host258 tags258_4 tags258_5 tags258_6 = 651940181280000000000000 := by decide +kernel
theorem valueTagged258_3 : bTagged3 host258 tags258_4 tags258_5 tags258_6 = 0 := by decide +kernel
theorem valueTagged258_4 : bTagged4 host258 tags258_4 tags258_5 tags258_6 = 0 := by decide +kernel
theorem valueTagged258_5 : bTagged5 host258 tags258_4 tags258_5 tags258_6 = 0 := by decide +kernel
theorem valueTagged258_6 : bTagged6 host258 tags258_4 tags258_5 tags258_6 = -22855519495372315185417600 := by decide +kernel
theorem valueTagged258_7 : bTagged7 host258 tags258_4 tags258_5 tags258_6 = 3978078333581093168188800 := by decide +kernel
theorem valueTagged258_8 : bTagged8 host258 tags258_4 tags258_5 tags258_6 = 2052292602384255335601600 := by decide +kernel
theorem valueTagged258_9 : bTagged9 host258 tags258_4 tags258_5 tags258_6 = 3911049662184465675436800 := by decide +kernel
theorem valueTagged258_10 : bTagged10 host258 tags258_4 tags258_5 tags258_6 = -786524680818231464736000 := by decide +kernel
theorem valueTagged258_11 : bTagged11 host258 tags258_4 tags258_5 tags258_6 = 0 := by decide +kernel
theorem valueTagged258_12 : bTagged12 host258 tags258_4 tags258_5 tags258_6 = 17823879968478202035302400 := by decide +kernel
theorem valueTagged258_13 : bTagged13 host258 tags258_4 tags258_5 tags258_6 = 0 := by decide +kernel
theorem valueTagged258_14 : bTagged14 host258 tags258_4 tags258_5 tags258_6 = 0 := by decide +kernel
theorem valueTagged258_15 : bTagged15 host258 tags258_4 tags258_5 tags258_6 = -3320686091100361263552000 := by decide +kernel
theorem valueTagged258_16 : bTagged16 host258 tags258_4 tags258_5 tags258_6 = 2930253775379159104512000 := by decide +kernel
theorem valueTagged258_17 : bTagged17 host258 tags258_4 tags258_5 tags258_6 = 3403007984293072686720 := by decide +kernel
theorem valueTagged258_18 : bTagged18 host258 tags258_4 tags258_5 tags258_6 = -231034051240580423187360 := by decide +kernel
theorem valueTagged258_19 : bTagged19 host258 tags258_4 tags258_5 tags258_6 = -399311976102029350462080 := by decide +kernel
end Erdos23Certificate103R1H8Core
