import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B364 : Matrix 8 := fromRows 8 #[38, 25, 25, 38, 70, 9, 144, 64]

def tags364_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK364_2 : checkFootprintTags B364 2 tags364_2 = true := by decide +kernel
theorem labelsOK364_2 : checkTagLabels models2 tags364_2 = true := by decide +kernel

def tags364_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (1, [4, 6, 0]), (0, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (1, [6, 7, 0]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 4, 5]), (3, [4, 1, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (1, [6, 7, 1]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (3, [4, 2, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (1, [6, 7, 2]), (1, [3, 5, 4]), (1, [4, 6, 3]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (1, [6, 7, 3]), (1, [4, 6, 5]), (0, [4, 5, 7]), (3, [6, 4, 7]), (1, [6, 7, 5])]
theorem tagsOK364_3 : checkFootprintTags B364 3 tags364_3 = true := by decide +kernel
theorem labelsOK364_3 : checkTagLabels models3 tags364_3 = true := by decide +kernel

def tags364_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (13, [0, 1, 4, 5]), (13, [1, 4, 6, 0]), (3, [1, 0, 4, 7]), (3, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (12, [0, 6, 7, 1]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (13, [0, 2, 4, 5]), (13, [2, 4, 6, 0]), (3, [2, 0, 4, 7]), (3, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (12, [0, 6, 7, 2]), (3, [5, 0, 3, 4]), (1, [4, 6, 0, 3]), (0, [0, 3, 4, 7]), (3, [5, 0, 3, 6]), (3, [5, 0, 3, 7]), (1, [6, 7, 0, 3]), (12, [0, 4, 6, 5]), (1, [0, 5, 4, 7]), (3, [6, 4, 7, 0]), (12, [0, 6, 7, 5]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (3, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (1, [6, 7, 1, 2]), (13, [1, 3, 5, 4]), (13, [1, 4, 6, 3]), (3, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (3, [3, 1, 5, 7]), (12, [1, 6, 7, 3]), (3, [4, 1, 6, 5]), (1, [1, 4, 5, 7]), (13, [4, 6, 7, 1]), (1, [6, 7, 1, 5]), (13, [2, 3, 5, 4]), (13, [2, 4, 6, 3]), (3, [2, 3, 4, 7]), (3, [3, 2, 5, 6]), (3, [3, 2, 5, 7]), (12, [2, 6, 7, 3]), (3, [4, 2, 6, 5]), (1, [2, 4, 5, 7]), (13, [4, 6, 7, 2]), (1, [6, 7, 2, 5]), (12, [3, 4, 6, 5]), (1, [3, 5, 4, 7]), (3, [6, 4, 7, 3]), (12, [3, 6, 7, 5]), (3, [6, 4, 7, 5])]
theorem tagsOK364_4 : checkFootprintTags B364 4 tags364_4 = true := by decide +kernel
theorem labelsOK364_4 : checkTagLabels models4 tags364_4 = true := by decide +kernel

def tags364_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (3302, [1, 2, 4, 6, 0, 3]), (222, [1, 2, 0, 3, 4, 7]), (222, [0, 3, 1, 2, 5, 6]), (222, [0, 3, 1, 2, 5, 7]), (3296, [0, 3, 6, 7, 1, 2]), (1182, [0, 4, 1, 2, 6, 5]), (94, [0, 4, 1, 2, 5, 7]), (3298, [4, 0, 6, 7, 1, 2]), (1100, [0, 6, 7, 1, 2, 5]), (3298, [1, 5, 4, 6, 0, 3]), (94, [1, 5, 0, 3, 4, 7]), (1110, [1, 6, 4, 7, 0, 3]), (3296, [0, 3, 6, 7, 1, 5]), (1196, [0, 6, 4, 1, 7, 5]), (3298, [2, 5, 4, 6, 0, 3]), (94, [2, 5, 0, 3, 4, 7]), (1110, [2, 6, 4, 7, 0, 3]), (3296, [0, 3, 6, 7, 2, 5]), (1196, [0, 6, 4, 2, 7, 5]), (1108, [5, 6, 4, 7, 0, 3]), (1182, [3, 4, 1, 2, 6, 5]), (94, [3, 4, 1, 2, 5, 7]), (3298, [4, 3, 6, 7, 1, 2]), (1100, [3, 6, 7, 1, 2, 5]), (77, [4, 6, 7, 1, 2, 5]), (1196, [3, 6, 4, 1, 7, 5]), (1196, [3, 6, 4, 2, 7, 5])]
theorem tagsOK364_6 : checkFootprintTags B364 6 tags364_6 = true := by decide +kernel
theorem labelsOK364_6 : checkTagLabels models6 tags364_6 = true := by decide +kernel


theorem score364_0 : Erdos23Certificate89H8.block0 B364 = (-21796682915108344320000000000000) := by decide +kernel


theorem score364_1 : fastTagged1 B364 tags364_4 + 0 = (-11633651026006644383802887433600) := by decide +kernel


theorem score364_2 : Erdos23Certificate89H8.independentPairScore B364 + (tg3 B364 tags364_6 + 0) = (0) := by decide +kernel


theorem score364_3 : fastTagged4 B364 tags364_4 + 0 = (-640265776045521658415917934400) := by decide +kernel


theorem score364_4 : taggedBlock4 B364 tags364_6 = (65520217168219564450352985024000) := by decide +kernel


theorem score364_5 : Erdos23Certificate89H8.block5 B364 = (-640237598363341440000000000000) := by decide +kernel


theorem score364_6 : taggedBlock6 B364 tags364_6 = (16219540352413330996964060160000) := by decide +kernel


theorem score364_7 : taggedBlock7 B364 tags364_6 = (0) := by decide +kernel


theorem score364_8 : fastTagged15 B364 tags364_4 + 0 = (4363918847183195437630381701120) := by decide +kernel


theorem score364_9 : taggedBlock9 B364 tags364_6 = (0) := by decide +kernel


theorem score364_10 : fastTagged21 B364 tags364_4 + 0 = (-10696938758187673242104368542720) := by decide +kernel


theorem score364_11 : taggedBlock11 B364 tags364_6 = (29402424747154881874792948608000) := by decide +kernel


theorem score364_12 : taggedBlock12 B364 tags364_6 = (-11367544238382028658771158272000) := by decide +kernel


theorem score364_13 : fastTagged29 B364 tags364_3 + 0 = (734579299480435552527494140800) := by decide +kernel


theorem score364_14 : fastTagged30 B364 tags364_4 + 0 = (-7879752572984910804476777034240) := by decide +kernel


theorem score364_15 : fastTagged31 B364 tags364_4 + 0 = (1780843532175677992329720779520) := by decide +kernel


theorem score364_16 : taggedBlock16 B364 tags364_6 = (-5152447448733962100360954240000) := by decide +kernel


theorem score364_17 : fastTagged37 B364 tags364_3 + 0 = (7148274415570767079043695929600) := by decide +kernel


theorem score364_18 : taggedBlock18 B364 tags364_6 = (-5287345554555187200000000000000) := by decide +kernel


theorem score364_19 : fastTagged43 B364 tags364_4 + 0 = (-7824628889940568757348773808640) := by decide +kernel


theorem score364_20 : taggedBlock20 B364 tags364_6 = (-18350047358231339520000000000000) := by decide +kernel


theorem score364_21 : fastTagged48 B364 tags364_3 + 0 = (-3906525329635441346082293721600) := by decide +kernel


theorem score364_22 : fastTagged49 B364 tags364_2 + 0 = (-3920729252296616233085348352000) := by decide +kernel


theorem score364_23 : taggedBlock23 B364 tags364_6 = (0) := by decide +kernel


theorem score364_24 : fastTagged51 B364 tags364_2 + 0 = (2030123159814815088702590419200) := by decide +kernel


theorem score364_25 : Erdos23Certificate89H8.block25 B364 = (-21030784772196874752000000000000) := by decide +kernel


theorem score364_26 : taggedBlock26 B364 tags364_6 = (0) := by decide +kernel


theorem score364_27 : Erdos23Certificate89H8.compressedBlock27 B364 = (767715765772697280000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked364 : score (Erdos23Enumeration.matrix 8 0x80825b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B364 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B364 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B364 x y = Erdos23Certificate89H8Core.B364 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B364 symmetric Erdos23Certificate89H8Core.tags364_2  Erdos23Certificate89H8Core.tags364_3  Erdos23Certificate89H8Core.tags364_4  Erdos23Certificate89H8Core.tags364_6
    Erdos23Certificate89H8Core.tagsOK364_2 Erdos23Certificate89H8Core.labelsOK364_2 Erdos23Certificate89H8Core.tagsOK364_3 Erdos23Certificate89H8Core.labelsOK364_3 Erdos23Certificate89H8Core.tagsOK364_4 Erdos23Certificate89H8Core.labelsOK364_4 Erdos23Certificate89H8Core.tagsOK364_6 Erdos23Certificate89H8Core.labelsOK364_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score364_0, Erdos23Certificate89H8Core.score364_1, Erdos23Certificate89H8Core.score364_2, Erdos23Certificate89H8Core.score364_3, Erdos23Certificate89H8Core.score364_4, Erdos23Certificate89H8Core.score364_5, Erdos23Certificate89H8Core.score364_6, Erdos23Certificate89H8Core.score364_7, Erdos23Certificate89H8Core.score364_8, Erdos23Certificate89H8Core.score364_9, Erdos23Certificate89H8Core.score364_10, Erdos23Certificate89H8Core.score364_11, Erdos23Certificate89H8Core.score364_12, Erdos23Certificate89H8Core.score364_13, Erdos23Certificate89H8Core.score364_14, Erdos23Certificate89H8Core.score364_15, Erdos23Certificate89H8Core.score364_16, Erdos23Certificate89H8Core.score364_17, Erdos23Certificate89H8Core.score364_18, Erdos23Certificate89H8Core.score364_19, Erdos23Certificate89H8Core.score364_20, Erdos23Certificate89H8Core.score364_21, Erdos23Certificate89H8Core.score364_22, Erdos23Certificate89H8Core.score364_23, Erdos23Certificate89H8Core.score364_24, Erdos23Certificate89H8Core.score364_25, Erdos23Certificate89H8Core.score364_26, Erdos23Certificate89H8Core.score364_27]
  decide +kernel

end Erdos23Certificate89H8
