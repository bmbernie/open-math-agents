import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B72 : Matrix 8 := fromRows 8 #[6, 9, 17, 2, 4, 0, 0, 0]

def tags72_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK72_2 : checkFootprintTags B72 2 tags72_2 = true := by decide +kernel
theorem labelsOK72_2 : checkTagLabels models2 tags72_2 = true := by decide +kernel

def tags72_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (1, [1, 3, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 4, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK72_3 : checkFootprintTags B72 3 tags72_3 = true := by decide +kernel
theorem labelsOK72_3 : checkTagLabels models3 tags72_3 = true := by decide +kernel

def tags72_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (3, [1, 0, 3, 4]), (3, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (1, [0, 1, 4, 5]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (1, [0, 1, 5, 6]), (1, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (3, [2, 0, 4, 3]), (1, [0, 2, 3, 5]), (1, [0, 2, 3, 6]), (1, [0, 2, 3, 7]), (3, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (1, [0, 2, 5, 6]), (1, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (12, [1, 2, 4, 3]), (1, [1, 3, 2, 5]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (1, [1, 3, 4, 5]), (1, [1, 3, 4, 6]), (1, [1, 3, 4, 7]), (1, [1, 3, 5, 6]), (1, [1, 3, 5, 7]), (1, [1, 3, 6, 7]), (0, [1, 4, 5, 6]), (0, [1, 4, 5, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (1, [2, 4, 3, 5]), (1, [2, 4, 3, 6]), (1, [2, 4, 3, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (1, [2, 4, 5, 6]), (1, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK72_4 : checkFootprintTags B72 4 tags72_4 = true := by decide +kernel
theorem labelsOK72_4 : checkTagLabels models4 tags72_4 = true := by decide +kernel

def tags72_6 : List (RootTag 8) := [(86, [1, 2, 0, 4, 3, 5]), (86, [1, 2, 0, 4, 3, 6]), (86, [1, 2, 0, 4, 3, 7]), (13, [0, 1, 3, 2, 5, 6]), (13, [0, 1, 3, 2, 5, 7]), (13, [0, 1, 3, 2, 6, 7]), (13, [0, 2, 4, 1, 5, 6]), (13, [0, 2, 4, 1, 5, 7]), (13, [0, 2, 4, 1, 6, 7]), (3, [0, 1, 2, 5, 6, 7]), (3, [1, 0, 3, 4, 5, 6]), (3, [1, 0, 3, 4, 5, 7]), (3, [1, 0, 3, 4, 6, 7]), (3, [1, 0, 3, 5, 6, 7]), (1, [0, 1, 4, 5, 6, 7]), (3, [2, 0, 4, 3, 5, 6]), (3, [2, 0, 4, 3, 5, 7]), (3, [2, 0, 4, 3, 6, 7]), (1, [0, 2, 3, 5, 6, 7]), (3, [2, 0, 4, 5, 6, 7]), (0, [0, 3, 4, 5, 6, 7]), (12, [1, 2, 4, 3, 5, 6]), (12, [1, 2, 4, 3, 5, 7]), (12, [1, 2, 4, 3, 6, 7]), (1, [1, 3, 2, 5, 6, 7]), (1, [2, 4, 1, 5, 6, 7]), (1, [1, 3, 4, 5, 6, 7]), (1, [2, 4, 3, 5, 6, 7])]
theorem tagsOK72_6 : checkFootprintTags B72 6 tags72_6 = true := by decide +kernel
theorem labelsOK72_6 : checkTagLabels models6 tags72_6 = true := by decide +kernel


theorem score72_0 : Erdos23Certificate89H8.block0 B72 = (55435658122677127680000000000000) := by decide +kernel


theorem score72_1 : fastTagged1 B72 tags72_4 + 0 = (-3265036032611613410741774937600) := by decide +kernel


theorem score72_2 : Erdos23Certificate89H8.independentPairScore B72 + (tg3 B72 tags72_6 + 0) = (-57134088750636817920000000000000) := by decide +kernel


theorem score72_3 : fastTagged4 B72 tags72_4 + 0 = (2171293561161526301166315559680) := by decide +kernel


theorem score72_4 : taggedBlock4 B72 tags72_6 = (0) := by decide +kernel


theorem score72_5 : Erdos23Certificate89H8.block5 B72 = (0) := by decide +kernel


theorem score72_6 : taggedBlock6 B72 tags72_6 = (536300334068597626869567072000) := by decide +kernel


theorem score72_7 : taggedBlock7 B72 tags72_6 = (0) := by decide +kernel


theorem score72_8 : fastTagged15 B72 tags72_4 + 0 = (0) := by decide +kernel


theorem score72_9 : taggedBlock9 B72 tags72_6 = (-14228553281000224320000000000000) := by decide +kernel


theorem score72_10 : fastTagged21 B72 tags72_4 + 0 = (-5090768725311642354118841088000) := by decide +kernel


theorem score72_11 : taggedBlock11 B72 tags72_6 = (222780262316568042240000000000000) := by decide +kernel


theorem score72_12 : taggedBlock12 B72 tags72_6 = (0) := by decide +kernel


theorem score72_13 : fastTagged29 B72 tags72_3 + 0 = (-1477793440620032968651177728000) := by decide +kernel


theorem score72_14 : fastTagged30 B72 tags72_4 + 0 = (-113269664284160421830501924328960) := by decide +kernel


theorem score72_15 : fastTagged31 B72 tags72_4 + 0 = (0) := by decide +kernel


theorem score72_16 : taggedBlock16 B72 tags72_6 = (0) := by decide +kernel


theorem score72_17 : fastTagged37 B72 tags72_3 + 0 = (-18051142618140041887285618656000) := by decide +kernel


theorem score72_18 : taggedBlock18 B72 tags72_6 = (0) := by decide +kernel


theorem score72_19 : fastTagged43 B72 tags72_4 + 0 = (-61246455029234034208371793002240) := by decide +kernel


theorem score72_20 : taggedBlock20 B72 tags72_6 = (0) := by decide +kernel


theorem score72_21 : fastTagged48 B72 tags72_3 + 0 = (6923583074601092890590180134400) := by decide +kernel


theorem score72_22 : quadFast49 B72 tags72_2 + 0 = (5090944408524263032374841056000) := by decide +kernel


theorem score72_23 : taggedBlock23 B72 tags72_6 = (0) := by decide +kernel


theorem score72_24 : fastTagged51 B72 tags72_2 + 0 = (-1273502769635475759014383795200) := by decide +kernel


theorem score72_25 : Erdos23Certificate89H8.block25 B72 = (-41368795014846676608000000000000) := by decide +kernel


theorem score72_26 : taggedBlock26 B72 tags72_6 = (0) := by decide +kernel


theorem score72_27 : Erdos23Certificate89H8.compressedBlock27 B72 = (23333347064955755520000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked72 : score (Erdos23Enumeration.matrix 8 0x113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B72 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B72 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B72 x y = Erdos23Certificate89H8Core.B72 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B72 symmetric Erdos23Certificate89H8Core.tags72_2  Erdos23Certificate89H8Core.tags72_3  Erdos23Certificate89H8Core.tags72_4  Erdos23Certificate89H8Core.tags72_6
    Erdos23Certificate89H8Core.tagsOK72_2 Erdos23Certificate89H8Core.labelsOK72_2 Erdos23Certificate89H8Core.tagsOK72_3 Erdos23Certificate89H8Core.labelsOK72_3 Erdos23Certificate89H8Core.tagsOK72_4 Erdos23Certificate89H8Core.labelsOK72_4 Erdos23Certificate89H8Core.tagsOK72_6 Erdos23Certificate89H8Core.labelsOK72_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score72_0, Erdos23Certificate89H8Core.score72_1, Erdos23Certificate89H8Core.score72_2, Erdos23Certificate89H8Core.score72_3, Erdos23Certificate89H8Core.score72_4, Erdos23Certificate89H8Core.score72_5, Erdos23Certificate89H8Core.score72_6, Erdos23Certificate89H8Core.score72_7, Erdos23Certificate89H8Core.score72_8, Erdos23Certificate89H8Core.score72_9, Erdos23Certificate89H8Core.score72_10, Erdos23Certificate89H8Core.score72_11, Erdos23Certificate89H8Core.score72_12, Erdos23Certificate89H8Core.score72_13, Erdos23Certificate89H8Core.score72_14, Erdos23Certificate89H8Core.score72_15, Erdos23Certificate89H8Core.score72_16, Erdos23Certificate89H8Core.score72_17, Erdos23Certificate89H8Core.score72_18, Erdos23Certificate89H8Core.score72_19, Erdos23Certificate89H8Core.score72_20, Erdos23Certificate89H8Core.score72_21, Erdos23Certificate89H8Core.score72_22, Erdos23Certificate89H8Core.score72_23, Erdos23Certificate89H8Core.score72_24, Erdos23Certificate89H8Core.score72_25, Erdos23Certificate89H8Core.score72_26, Erdos23Certificate89H8Core.score72_27]
  decide +kernel

end Erdos23Certificate89H8

