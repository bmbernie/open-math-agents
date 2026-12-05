import Erdos23Certificate100H9CoreAll

namespace Erdos23Certificate100H9Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

def tags1620 : List (RootTag 9) := [(0x4ac, [0, 6, 1, 5, 2, 4, 3]), (0x84a4, [7, 0, 5, 1, 4, 2, 3]), (0x4ac, [8, 5, 0, 4, 1, 3, 2]), (0x88e0, [7, 6, 0, 4, 2, 1, 3]), (0x84a4, [6, 8, 4, 0, 3, 1, 2]), (0x4ac, [7, 4, 8, 3, 0, 2, 1]), (0x8970, [7, 5, 6, 1, 2, 0, 3]), (0x88e0, [6, 5, 3, 8, 1, 0, 2]), (0x84a4, [5, 3, 7, 2, 8, 0, 1]), (0x4ac, [3, 6, 2, 7, 1, 8, 0]), (0x8970, [0, 2, 1, 6, 5, 7, 4]), (0x8970, [6, 4, 5, 0, 1, 8, 2]), (0x88e0, [4, 5, 2, 7, 0, 1, 8]), (0x84a4, [4, 2, 6, 1, 7, 0, 8]), (0x4ac, [2, 5, 1, 6, 0, 7, 8]), (0x88e0, [0, 1, 3, 7, 5, 6, 4]), (0x8970, [1, 8, 0, 4, 5, 3, 6]), (0x8970, [3, 5, 4, 0, 8, 1, 7]), (0x88e0, [3, 4, 1, 6, 8, 0, 7]), (0x84a4, [3, 1, 5, 0, 6, 7, 8]), (0x4ac, [1, 4, 0, 5, 8, 6, 7]), (0x84a4, [0, 2, 7, 3, 6, 4, 5]), (0x88e0, [0, 8, 2, 6, 4, 3, 5]), (0x8970, [0, 7, 8, 3, 4, 2, 5]), (0x8970, [2, 4, 3, 8, 7, 0, 6]), (0x88e0, [2, 3, 0, 5, 7, 8, 6]), (0x84a4, [2, 0, 4, 8, 5, 6, 7]), (0x4ac, [0, 3, 8, 4, 7, 5, 6]), (0x4ac, [1, 7, 2, 6, 3, 5, 4]), (0x84a4, [8, 1, 6, 2, 5, 3, 4]), (0x88e0, [8, 7, 1, 5, 3, 2, 4]), (0x8970, [8, 6, 7, 2, 3, 1, 4]), (0x8970, [1, 3, 2, 7, 6, 8, 5]), (0x88e0, [1, 2, 4, 8, 6, 7, 5]), (0x84a4, [1, 3, 8, 4, 7, 5, 6]), (0x4ac, [2, 8, 3, 7, 4, 6, 5])]

def B1620 : Matrix 9 := fromRows 9 #[0x30, 0x60, 0xc0, 0x180, 0x101, 0x3, 0x6, 0xc, 0x18]

theorem valid1620 : checkFootprintTags B1620 7 tags1620 = true := by decide +kernel
theorem known1620 : checkTagLabels models tags1620 = true := by decide +kernel

theorem score1620_0 : block0 B1620 tags1620 = (0) := by decide +kernel
theorem score1620_10 : block10 B1620 tags1620 = (0) := by decide +kernel
theorem score1620_20 : block20 B1620 tags1620 = (-5564976683566219845831306482985953280000) := by decide +kernel
theorem score1620_30 : block30 B1620 tags1620 = (0) := by decide +kernel
theorem score1620_40 : block40 B1620 tags1620 = (0) := by decide +kernel
theorem score1620_50 : block50 B1620 tags1620 = (791379819327486823211773827144327168000) := by decide +kernel
theorem score1620_60 : block60 B1620 tags1620 = (10170686192371098734068108651460496384000) := by decide +kernel
theorem score1620_70 : block70 B1620 tags1620 = (0) := by decide +kernel
theorem score1620_80 : block80 B1620 tags1620 = (0) := by decide +kernel
theorem score1620_90 : block90 B1620 tags1620 = (0) := by decide +kernel
theorem score1620_100 : block100 B1620 tags1620 = (0) := by decide +kernel

end Erdos23Certificate100H9Core
