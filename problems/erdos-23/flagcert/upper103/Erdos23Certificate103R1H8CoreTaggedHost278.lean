import Erdos23Certificate103R1H8CoreTaggedData
import Erdos23Certificate103R1H8CoreTagModelData
import Erdos23Certificate103R1H8CorePadding

namespace Erdos23Certificate103R1H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def tags278_4 : List (RootTag 8) := [
  (30, [0, 3, 1, 2]),
  (11, [0, 1, 2, 4]),
  (13, [0, 1, 5, 2]),
  (30, [0, 6, 1, 2]),
  (30, [0, 7, 1, 2]),
  (13, [0, 1, 3, 4]),
  (11, [1, 0, 3, 5]),
  (11, [1, 0, 3, 6]),
  (11, [1, 0, 3, 7]),
  (30, [0, 5, 1, 4]),
  (13, [0, 1, 6, 4]),
  (13, [0, 1, 7, 4]),
  (11, [1, 0, 5, 6]),
  (11, [1, 0, 5, 7]),
  (11, [1, 0, 6, 7]),
  (13, [0, 2, 3, 4]),
  (3, [2, 0, 3, 5]),
  (11, [2, 0, 3, 6]),
  (11, [2, 0, 3, 7]),
  (13, [0, 4, 5, 2]),
  (13, [0, 2, 6, 4]),
  (13, [0, 2, 7, 4]),
  (3, [2, 0, 6, 5]),
  (3, [2, 0, 7, 5]),
  (11, [2, 0, 6, 7]),
  (3, [4, 0, 5, 3]),
  (1, [0, 4, 3, 6]),
  (1, [0, 4, 3, 7]),
  (0, [0, 3, 5, 6]),
  (0, [0, 3, 5, 7]),
  (0, [0, 3, 6, 7]),
  (3, [4, 0, 5, 6]),
  (3, [4, 0, 5, 7]),
  (1, [0, 4, 6, 7]),
  (0, [0, 5, 6, 7]),
  (3, [3, 1, 2, 4]),
  (13, [1, 3, 2, 5]),
  (30, [1, 2, 3, 6]),
  (30, [1, 2, 3, 7]),
  (3, [5, 1, 4, 2]),
  (3, [6, 1, 2, 4]),
  (3, [7, 1, 2, 4]),
  (13, [1, 6, 2, 5]),
  (13, [1, 7, 2, 5]),
  (30, [1, 2, 6, 7]),
  (13, [1, 5, 4, 3]),
  (3, [1, 3, 6, 4]),
  (3, [1, 3, 7, 4]),
  (11, [1, 3, 5, 6]),
  (11, [1, 3, 5, 7]),
  (11, [1, 3, 6, 7]),
  (13, [1, 5, 4, 6]),
  (13, [1, 5, 4, 7]),
  (3, [1, 6, 7, 4]),
  (11, [1, 5, 6, 7]),
  (12, [2, 4, 5, 3]),
  (3, [2, 3, 6, 4]),
  (3, [2, 3, 7, 4]),
  (3, [2, 3, 6, 5]),
  (3, [2, 3, 7, 5]),
  (11, [2, 3, 6, 7]),
  (12, [2, 4, 5, 6]),
  (12, [2, 4, 5, 7]),
  (3, [2, 6, 7, 4]),
  (3, [2, 6, 7, 5]),
  (1, [4, 5, 3, 6]),
  (1, [4, 5, 3, 7]),
  (0, [3, 4, 6, 7]),
  (0, [3, 5, 6, 7]),
  (1, [4, 5, 6, 7])
]
theorem tagsOK278_4 : checkFootprintTags host278 4 tags278_4 = true := by decide +kernel
theorem tagLabelsOK278_4 : checkTagLabels models4 tags278_4 = true := by decide +kernel

def tags278_5 : List (RootTag 8) := [
  (94, [0, 3, 1, 2, 4]),
  (94, [1, 2, 0, 3, 5]),
  (222, [1, 2, 0, 3, 6]),
  (222, [1, 2, 0, 3, 7]),
  (94, [0, 5, 1, 4, 2]),
  (94, [0, 6, 1, 2, 4]),
  (94, [0, 7, 1, 2, 4]),
  (94, [1, 2, 0, 6, 5]),
  (94, [1, 2, 0, 7, 5]),
  (222, [1, 2, 0, 6, 7]),
  (94, [1, 4, 0, 5, 3]),
  (77, [1, 0, 4, 3, 6]),
  (77, [1, 0, 4, 3, 7]),
  (75, [1, 0, 3, 5, 6]),
  (75, [1, 0, 3, 5, 7]),
  (75, [1, 0, 3, 6, 7]),
  (94, [1, 4, 0, 5, 6]),
  (94, [1, 4, 0, 5, 7]),
  (77, [1, 0, 4, 6, 7]),
  (75, [1, 0, 5, 6, 7]),
  (86, [2, 4, 0, 5, 3]),
  (77, [2, 0, 4, 3, 6]),
  (77, [2, 0, 4, 3, 7]),
  (11, [2, 0, 3, 6, 5]),
  (11, [2, 0, 3, 7, 5]),
  (75, [2, 0, 3, 6, 7]),
  (86, [2, 4, 0, 5, 6]),
  (86, [2, 4, 0, 5, 7]),
  (77, [2, 0, 4, 6, 7]),
  (11, [2, 0, 6, 7, 5]),
  (3, [4, 0, 5, 3, 6]),
  (3, [4, 0, 5, 3, 7]),
  (1, [0, 4, 3, 6, 7]),
  (0, [0, 3, 5, 6, 7]),
  (3, [4, 0, 5, 6, 7]),
  (86, [3, 5, 1, 4, 2]),
  (30, [1, 2, 3, 6, 4]),
  (30, [1, 2, 3, 7, 4]),
  (94, [1, 2, 3, 6, 5]),
  (94, [1, 2, 3, 7, 5]),
  (222, [1, 2, 3, 6, 7]),
  (86, [5, 6, 1, 2, 4]),
  (86, [5, 7, 1, 2, 4]),
  (30, [1, 2, 6, 7, 4]),
  (94, [1, 2, 6, 7, 5]),
  (77, [1, 5, 4, 3, 6]),
  (77, [1, 5, 4, 3, 7]),
  (11, [1, 3, 6, 7, 4]),
  (75, [1, 3, 5, 6, 7]),
  (77, [1, 5, 4, 6, 7]),
  (76, [2, 4, 5, 3, 6]),
  (76, [2, 4, 5, 3, 7]),
  (11, [2, 3, 6, 7, 4]),
  (11, [2, 3, 6, 7, 5]),
  (76, [2, 4, 5, 6, 7]),
  (1, [4, 5, 3, 6, 7])
]
theorem tagsOK278_5 : checkFootprintTags host278 5 tags278_5 = true := by decide +kernel
theorem tagLabelsOK278_5 : checkTagLabels models5 tags278_5 = true := by decide +kernel

def tags278_6 : List (RootTag 8) := [
  (3448, [0, 3, 5, 1, 4, 2]),
  (3302, [1, 2, 0, 4, 3, 6]),
  (3302, [1, 2, 0, 4, 3, 7]),
  (1246, [1, 2, 0, 3, 6, 5]),
  (1246, [1, 2, 0, 3, 7, 5]),
  (3294, [1, 2, 0, 3, 6, 7]),
  (3448, [0, 5, 6, 1, 2, 4]),
  (3448, [0, 5, 7, 1, 2, 4]),
  (3302, [1, 2, 0, 4, 6, 7]),
  (1246, [1, 2, 0, 6, 7, 5]),
  (1118, [1, 4, 0, 5, 3, 6]),
  (1118, [1, 4, 0, 5, 3, 7]),
  (1101, [1, 0, 4, 3, 6, 7]),
  (1099, [1, 0, 3, 5, 6, 7]),
  (1118, [1, 4, 0, 5, 6, 7]),
  (1110, [2, 4, 0, 5, 3, 6]),
  (1110, [2, 4, 0, 5, 3, 7]),
  (1101, [2, 0, 4, 3, 6, 7]),
  (75, [2, 0, 3, 6, 7, 5]),
  (1110, [2, 4, 0, 5, 6, 7]),
  (3, [4, 0, 5, 3, 6, 7]),
  (3298, [1, 2, 5, 4, 3, 6]),
  (3298, [1, 2, 5, 4, 3, 7]),
  (222, [1, 2, 3, 6, 7, 4]),
  (1246, [1, 2, 3, 6, 7, 5]),
  (3298, [1, 2, 5, 4, 6, 7]),
  (1101, [1, 5, 4, 3, 6, 7]),
  (1100, [2, 4, 5, 3, 6, 7])
]
theorem tagsOK278_6 : checkFootprintTags host278 6 tags278_6 = true := by decide +kernel
theorem tagLabelsOK278_6 : checkTagLabels models6 tags278_6 = true := by decide +kernel

theorem valueTagged278_0 : bTagged0 host278 tags278_4 tags278_5 tags278_6 = 4911295487040000000000000 := by decide +kernel
theorem valueTagged278_1 : bTagged1 host278 tags278_4 tags278_5 tags278_6 = 195821371392000000000000 := by decide +kernel
theorem valueTagged278_2 : bTagged2 host278 tags278_4 tags278_5 tags278_6 = -2215539989568000000000000 := by decide +kernel
theorem valueTagged278_3 : bTagged3 host278 tags278_4 tags278_5 tags278_6 = -687704309234084955520320 := by decide +kernel
theorem valueTagged278_4 : bTagged4 host278 tags278_4 tags278_5 tags278_6 = 0 := by decide +kernel
theorem valueTagged278_5 : bTagged5 host278 tags278_4 tags278_5 tags278_6 = 1141481729879101585987200 := by decide +kernel
theorem valueTagged278_6 : bTagged6 host278 tags278_4 tags278_5 tags278_6 = 0 := by decide +kernel
theorem valueTagged278_7 : bTagged7 host278 tags278_4 tags278_5 tags278_6 = -3602210465388532092912000 := by decide +kernel
theorem valueTagged278_8 : bTagged8 host278 tags278_4 tags278_5 tags278_6 = -2278933557685551758793600 := by decide +kernel
theorem valueTagged278_9 : bTagged9 host278 tags278_4 tags278_5 tags278_6 = 0 := by decide +kernel
theorem valueTagged278_10 : bTagged10 host278 tags278_4 tags278_5 tags278_6 = 830013707437167537504000 := by decide +kernel
theorem valueTagged278_11 : bTagged11 host278 tags278_4 tags278_5 tags278_6 = 0 := by decide +kernel
theorem valueTagged278_12 : bTagged12 host278 tags278_4 tags278_5 tags278_6 = -6106347723263446406246400 := by decide +kernel
theorem valueTagged278_13 : bTagged13 host278 tags278_4 tags278_5 tags278_6 = -91179321944674760582400 := by decide +kernel
theorem valueTagged278_14 : bTagged14 host278 tags278_4 tags278_5 tags278_6 = 10321427352059137621324800 := by decide +kernel
theorem valueTagged278_15 : bTagged15 host278 tags278_4 tags278_5 tags278_6 = -2190091306141421161488000 := by decide +kernel
theorem valueTagged278_16 : bTagged16 host278 tags278_4 tags278_5 tags278_6 = 3748404850273500817824000 := by decide +kernel
theorem valueTagged278_17 : bTagged17 host278 tags278_4 tags278_5 tags278_6 = -1140637863627739175474880 := by decide +kernel
theorem valueTagged278_18 : bTagged18 host278 tags278_4 tags278_5 tags278_6 = -1422732043147884056038080 := by decide +kernel
theorem valueTagged278_19 : bTagged19 host278 tags278_4 tags278_5 tags278_6 = -1471348010475276742530240 := by decide +kernel
end Erdos23Certificate103R1H8Core
