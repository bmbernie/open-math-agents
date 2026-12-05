import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B55 : Matrix 8 := fromRows 8 #[14, 49, 193, 1, 2, 2, 4, 4]

def tags55_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (1, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK55_2 : checkFootprintTags B55 2 tags55_2 = true := by decide +kernel
theorem labelsOK55_2 : checkTagLabels models2 tags55_2 = true := by decide +kernel

def tags55_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (1, [0, 2, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (3, [2, 0, 7]), (1, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (0, [1, 2, 3]), (1, [1, 4, 2]), (1, [1, 5, 2]), (1, [2, 6, 1]), (1, [2, 7, 1]), (1, [1, 4, 3]), (1, [1, 5, 3]), (0, [1, 3, 6]), (0, [1, 3, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (1, [2, 6, 3]), (1, [2, 7, 3]), (0, [2, 4, 5]), (1, [2, 6, 4]), (1, [2, 7, 4]), (1, [2, 6, 5]), (1, [2, 7, 5]), (3, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK55_3 : checkFootprintTags B55 3 tags55_3 = true := by decide +kernel
theorem labelsOK55_3 : checkTagLabels models3 tags55_3 = true := by decide +kernel

def tags55_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (13, [0, 1, 4, 2]), (13, [0, 1, 5, 2]), (13, [0, 2, 6, 1]), (13, [0, 2, 7, 1]), (13, [0, 1, 4, 3]), (13, [0, 1, 5, 3]), (3, [0, 1, 3, 6]), (3, [0, 1, 3, 7]), (11, [1, 0, 4, 5]), (3, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (3, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (1, [0, 1, 6, 7]), (3, [0, 2, 3, 4]), (3, [0, 2, 3, 5]), (13, [0, 2, 6, 3]), (13, [0, 2, 7, 3]), (1, [0, 2, 4, 5]), (3, [2, 0, 6, 4]), (3, [2, 0, 7, 4]), (3, [2, 0, 6, 5]), (3, [2, 0, 7, 5]), (11, [2, 0, 6, 7]), (1, [0, 3, 4, 5]), (1, [0, 3, 4, 6]), (1, [0, 3, 4, 7]), (1, [0, 3, 5, 6]), (1, [0, 3, 5, 7]), (1, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (1, [1, 4, 2, 3]), (1, [1, 5, 2, 3]), (1, [2, 6, 1, 3]), (1, [2, 7, 1, 3]), (3, [1, 4, 5, 2]), (12, [1, 2, 6, 4]), (12, [1, 2, 7, 4]), (12, [1, 2, 6, 5]), (12, [1, 2, 7, 5]), (3, [2, 6, 7, 1]), (3, [1, 4, 5, 3]), (1, [1, 4, 3, 6]), (1, [1, 4, 3, 7]), (1, [1, 5, 3, 6]), (1, [1, 5, 3, 7]), (0, [1, 3, 6, 7]), (3, [1, 4, 5, 6]), (3, [1, 4, 5, 7]), (1, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (0, [2, 3, 4, 5]), (1, [2, 6, 3, 4]), (1, [2, 7, 3, 4]), (1, [2, 6, 3, 5]), (1, [2, 7, 3, 5]), (3, [2, 6, 7, 3]), (1, [2, 6, 4, 5]), (1, [2, 7, 4, 5]), (3, [2, 6, 7, 4]), (3, [2, 6, 7, 5]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK55_4 : checkFootprintTags B55 4 tags55_4 = true := by decide +kernel
theorem labelsOK55_4 : checkTagLabels models4 tags55_4 = true := by decide +kernel

def tags55_6 : List (RootTag 8) := [(1109, [0, 1, 4, 5, 2, 3]), (1187, [0, 1, 2, 6, 4, 3]), (1187, [0, 1, 2, 7, 4, 3]), (1187, [0, 1, 2, 6, 5, 3]), (1187, [0, 1, 2, 7, 5, 3]), (1109, [0, 2, 6, 7, 1, 3]), (1110, [1, 2, 0, 6, 4, 5]), (1110, [1, 2, 0, 7, 4, 5]), (1110, [2, 1, 0, 4, 6, 7]), (1110, [2, 1, 0, 5, 6, 7]), (77, [1, 0, 3, 4, 5, 6]), (77, [1, 0, 3, 4, 5, 7]), (13, [0, 1, 4, 3, 6, 7]), (13, [0, 1, 5, 3, 6, 7]), (11, [1, 0, 4, 5, 6, 7]), (13, [0, 2, 6, 3, 4, 5]), (13, [0, 2, 7, 3, 4, 5]), (77, [2, 0, 3, 6, 7, 4]), (77, [2, 0, 3, 6, 7, 5]), (11, [2, 0, 6, 7, 4, 5]), (1, [0, 3, 4, 5, 6, 7]), (76, [1, 2, 6, 4, 5, 3]), (76, [1, 2, 7, 4, 5, 3]), (76, [2, 1, 4, 6, 7, 3]), (76, [2, 1, 5, 6, 7, 3]), (1108, [1, 2, 6, 7, 4, 5]), (3, [1, 4, 5, 3, 6, 7]), (3, [2, 6, 7, 3, 4, 5])]
theorem tagsOK55_6 : checkFootprintTags B55 6 tags55_6 = true := by decide +kernel
theorem labelsOK55_6 : checkTagLabels models6 tags55_6 = true := by decide +kernel


theorem score55_0 : Erdos23Certificate89H8.block0 B55 = (16819487603784391680000000000000) := by decide +kernel


theorem score55_1 : fastTagged1 B55 tags55_4 + 0 = (10650274681441808747059055447040) := by decide +kernel


theorem score55_2 : Erdos23Certificate89H8.independentPairScore B55 + (tg3 B55 tags55_6 + 0) = (0) := by decide +kernel


theorem score55_3 : fastTagged4 B55 tags55_4 + 0 = (-7435726547611186787613496433280) := by decide +kernel


theorem score55_4 : taggedBlock4 B55 tags55_6 = (0) := by decide +kernel


theorem score55_5 : Erdos23Certificate89H8.block5 B55 = (-551508645988016640000000000000) := by decide +kernel


theorem score55_6 : taggedBlock6 B55 tags55_6 = (93358040625863354880000000000000) := by decide +kernel


theorem score55_7 : taggedBlock7 B55 tags55_6 = (0) := by decide +kernel


theorem score55_8 : fastTagged15 B55 tags55_4 + 0 = (0) := by decide +kernel


theorem score55_9 : taggedBlock9 B55 tags55_6 = (-42807601010735890560000000000000) := by decide +kernel


theorem score55_10 : fastTagged21 B55 tags55_4 + 0 = (1014232312246069419649764710400) := by decide +kernel


theorem score55_11 : taggedBlock11 B55 tags55_6 = (-27337135180440878747030327328000) := by decide +kernel


theorem score55_12 : taggedBlock12 B55 tags55_6 = (0) := by decide +kernel


theorem score55_13 : fastTagged29 B55 tags55_3 + 0 = (-1915722060512861219934969561600) := by decide +kernel


theorem score55_14 : fastTagged30 B55 tags55_4 + 0 = (-24141209508320706349313153794560) := by decide +kernel


theorem score55_15 : fastTagged31 B55 tags55_4 + 0 = (5375772913001168746099744796160) := by decide +kernel


theorem score55_16 : taggedBlock16 B55 tags55_6 = (-10745379395884869120000000000000) := by decide +kernel


theorem score55_17 : fastTagged37 B55 tags55_3 + 0 = (7091395474902045014300654476800) := by decide +kernel


theorem score55_18 : taggedBlock18 B55 tags55_6 = (-26238334922260876800000000000000) := by decide +kernel


theorem score55_19 : fastTagged43 B55 tags55_4 + 0 = (-25729741513392003158817658429440) := by decide +kernel


theorem score55_20 : taggedBlock20 B55 tags55_6 = (36894378839304349440000000000000) := by decide +kernel


theorem score55_21 : fastTagged48 B55 tags55_3 + 0 = (-5233500702994912292238223776000) := by decide +kernel


theorem score55_22 : quadFast49 B55 tags55_2 + 0 = (-3329617570130210946211747584000) := by decide +kernel


theorem score55_23 : taggedBlock23 B55 tags55_6 = (0) := by decide +kernel


theorem score55_24 : fastTagged51 B55 tags55_2 + 0 = (5387731827131669978674976140800) := by decide +kernel


theorem score55_25 : Erdos23Certificate89H8.block25 B55 = (485729872474049280000000000000) := by decide +kernel


theorem score55_26 : taggedBlock26 B55 tags55_6 = (0) := by decide +kernel


theorem score55_27 : Erdos23Certificate89H8.compressedBlock27 B55 = (-1730165657894150400000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked55 : score (Erdos23Enumeration.matrix 8 0x82088b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B55 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B55 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B55 x y = Erdos23Certificate89H8Core.B55 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B55 symmetric Erdos23Certificate89H8Core.tags55_2  Erdos23Certificate89H8Core.tags55_3  Erdos23Certificate89H8Core.tags55_4  Erdos23Certificate89H8Core.tags55_6
    Erdos23Certificate89H8Core.tagsOK55_2 Erdos23Certificate89H8Core.labelsOK55_2 Erdos23Certificate89H8Core.tagsOK55_3 Erdos23Certificate89H8Core.labelsOK55_3 Erdos23Certificate89H8Core.tagsOK55_4 Erdos23Certificate89H8Core.labelsOK55_4 Erdos23Certificate89H8Core.tagsOK55_6 Erdos23Certificate89H8Core.labelsOK55_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score55_0, Erdos23Certificate89H8Core.score55_1, Erdos23Certificate89H8Core.score55_2, Erdos23Certificate89H8Core.score55_3, Erdos23Certificate89H8Core.score55_4, Erdos23Certificate89H8Core.score55_5, Erdos23Certificate89H8Core.score55_6, Erdos23Certificate89H8Core.score55_7, Erdos23Certificate89H8Core.score55_8, Erdos23Certificate89H8Core.score55_9, Erdos23Certificate89H8Core.score55_10, Erdos23Certificate89H8Core.score55_11, Erdos23Certificate89H8Core.score55_12, Erdos23Certificate89H8Core.score55_13, Erdos23Certificate89H8Core.score55_14, Erdos23Certificate89H8Core.score55_15, Erdos23Certificate89H8Core.score55_16, Erdos23Certificate89H8Core.score55_17, Erdos23Certificate89H8Core.score55_18, Erdos23Certificate89H8Core.score55_19, Erdos23Certificate89H8Core.score55_20, Erdos23Certificate89H8Core.score55_21, Erdos23Certificate89H8Core.score55_22, Erdos23Certificate89H8Core.score55_23, Erdos23Certificate89H8Core.score55_24, Erdos23Certificate89H8Core.score55_25, Erdos23Certificate89H8Core.score55_26, Erdos23Certificate89H8Core.score55_27]
  decide +kernel

end Erdos23Certificate89H8

