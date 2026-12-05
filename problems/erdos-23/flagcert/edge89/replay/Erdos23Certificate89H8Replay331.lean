import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B331 : Matrix 8 := fromRows 8 #[70, 57, 57, 6, 6, 6, 129, 64]

def tags331_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK331_2 : checkFootprintTags B331 2 tags331_2 = true := by decide +kernel
theorem labelsOK331_2 : checkTagLabels models2 tags331_2 = true := by decide +kernel

def tags331_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (1, [0, 6, 3]), (0, [0, 3, 7]), (0, [0, 4, 5]), (1, [0, 6, 4]), (0, [0, 4, 7]), (1, [0, 6, 5]), (0, [0, 5, 7]), (3, [6, 0, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (1, [6, 7, 1]), (3, [2, 3, 4]), (3, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (1, [6, 7, 2]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (1, [6, 7, 3]), (0, [4, 5, 6]), (0, [4, 5, 7]), (1, [6, 7, 4]), (1, [6, 7, 5])]
theorem tagsOK331_3 : checkFootprintTags B331 3 tags331_3 = true := by decide +kernel
theorem labelsOK331_3 : checkTagLabels models3 tags331_3 = true := by decide +kernel

def tags331_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (13, [0, 1, 3, 6]), (3, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (13, [0, 1, 4, 6]), (3, [1, 0, 4, 7]), (13, [0, 1, 5, 6]), (3, [1, 0, 5, 7]), (13, [0, 6, 7, 1]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (13, [0, 2, 3, 6]), (3, [2, 0, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 2, 5, 6]), (3, [2, 0, 5, 7]), (13, [0, 6, 7, 2]), (0, [0, 3, 4, 5]), (1, [0, 6, 3, 4]), (0, [0, 3, 4, 7]), (1, [0, 6, 3, 5]), (0, [0, 3, 5, 7]), (3, [6, 0, 7, 3]), (1, [0, 6, 4, 5]), (0, [0, 4, 5, 7]), (3, [6, 0, 7, 4]), (3, [6, 0, 7, 5]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (30, [1, 2, 4, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (3, [5, 1, 2, 6]), (3, [5, 1, 2, 7]), (1, [6, 7, 1, 2]), (11, [1, 3, 4, 5]), (3, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (3, [1, 3, 5, 6]), (3, [1, 3, 5, 7]), (12, [1, 6, 7, 3]), (3, [1, 4, 5, 6]), (3, [1, 4, 5, 7]), (12, [1, 6, 7, 4]), (12, [1, 6, 7, 5]), (11, [2, 3, 4, 5]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (3, [2, 3, 5, 6]), (3, [2, 3, 5, 7]), (12, [2, 6, 7, 3]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (12, [2, 6, 7, 4]), (12, [2, 6, 7, 5]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (1, [6, 7, 3, 4]), (1, [6, 7, 3, 5]), (1, [6, 7, 4, 5])]
theorem tagsOK331_4 : checkFootprintTags B331 4 tags331_4 = true := by decide +kernel
theorem labelsOK331_4 : checkTagLabels models4 tags331_4 = true := by decide +kernel

def tags331_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (3302, [1, 2, 0, 6, 3, 4]), (222, [1, 2, 0, 3, 4, 7]), (3302, [1, 2, 0, 6, 3, 5]), (222, [1, 2, 0, 3, 5, 7]), (3298, [0, 3, 6, 7, 1, 2]), (3302, [1, 2, 0, 6, 4, 5]), (222, [1, 2, 0, 4, 5, 7]), (3298, [0, 4, 6, 7, 1, 2]), (3298, [0, 5, 6, 7, 1, 2]), (1101, [1, 0, 6, 3, 4, 5]), (75, [1, 0, 3, 4, 5, 7]), (1110, [1, 6, 0, 7, 3, 4]), (1110, [1, 6, 0, 7, 3, 5]), (1110, [1, 6, 0, 7, 4, 5]), (1101, [2, 0, 6, 3, 4, 5]), (75, [2, 0, 3, 4, 5, 7]), (1110, [2, 6, 0, 7, 3, 4]), (1110, [2, 6, 0, 7, 3, 5]), (1110, [2, 6, 0, 7, 4, 5]), (3, [6, 0, 7, 3, 4, 5]), (222, [1, 2, 3, 4, 5, 6]), (222, [1, 2, 3, 4, 5, 7]), (3296, [1, 2, 6, 7, 3, 4]), (3296, [1, 2, 6, 7, 3, 5]), (3296, [1, 2, 6, 7, 4, 5]), (1100, [1, 6, 7, 3, 4, 5]), (1100, [2, 6, 7, 3, 4, 5])]
theorem tagsOK331_6 : checkFootprintTags B331 6 tags331_6 = true := by decide +kernel
theorem labelsOK331_6 : checkTagLabels models6 tags331_6 = true := by decide +kernel


theorem score331_0 : Erdos23Certificate89H8.block0 B331 = (-21796682915108344320000000000000) := by decide +kernel


theorem score331_1 : fastTagged1 B331 tags331_4 + 0 = (15771341982236417632621730545920) := by decide +kernel


theorem score331_2 : Erdos23Certificate89H8.independentPairScore B331 + (tg3 B331 tags331_6 + 0) = (0) := by decide +kernel


theorem score331_3 : fastTagged4 B331 tags331_4 + 0 = (599343995034051735788893077120) := by decide +kernel


theorem score331_4 : taggedBlock4 B331 tags331_6 = (-3220973949601636478228984544000) := by decide +kernel


theorem score331_5 : Erdos23Certificate89H8.block5 B331 = (-301071911610032640000000000000) := by decide +kernel


theorem score331_6 : taggedBlock6 B331 tags331_6 = (-30852974544254744018999178240000) := by decide +kernel


theorem score331_7 : taggedBlock7 B331 tags331_6 = (0) := by decide +kernel


theorem score331_8 : fastTagged15 B331 tags331_4 + 0 = (9671014099546734447604024053120) := by decide +kernel


theorem score331_9 : taggedBlock9 B331 tags331_6 = (0) := by decide +kernel


theorem score331_10 : fastTagged21 B331 tags331_4 + 0 = (-6847781988397849212429043130880) := by decide +kernel


theorem score331_11 : taggedBlock11 B331 tags331_6 = (-17351379570004340494112607744000) := by decide +kernel


theorem score331_12 : taggedBlock12 B331 tags331_6 = (-30760782124305119040000000000000) := by decide +kernel


theorem score331_13 : fastTagged29 B331 tags331_3 + 0 = (8586671448120714712837772899200) := by decide +kernel


theorem score331_14 : fastTagged30 B331 tags331_4 + 0 = (-11471443705313298496157856364800) := by decide +kernel


theorem score331_15 : fastTagged31 B331 tags331_4 + 0 = (-15140576870406807564690889574400) := by decide +kernel


theorem score331_16 : taggedBlock16 B331 tags331_6 = (6065162417761108145474538240000) := by decide +kernel


theorem score331_17 : fastTagged37 B331 tags331_3 + 0 = (23679896028956061902766635184000) := by decide +kernel


theorem score331_18 : taggedBlock18 B331 tags331_6 = (46404249149773801440000000000000) := by decide +kernel


theorem score331_19 : fastTagged43 B331 tags331_4 + 0 = (9184885111286089279722019975680) := by decide +kernel


theorem score331_20 : taggedBlock20 B331 tags331_6 = (-2291818948161462720000000000000) := by decide +kernel


theorem score331_21 : fastTagged48 B331 tags331_3 + 0 = (-3858108557635923796193935161600) := by decide +kernel


theorem score331_22 : fastTagged49 B331 tags331_2 + 0 = (3911057957034041757314595840000) := by decide +kernel


theorem score331_23 : taggedBlock23 B331 tags331_6 = (0) := by decide +kernel


theorem score331_24 : fastTagged51 B331 tags331_2 + 0 = (-212980856716539204191041651200) := by decide +kernel


theorem score331_25 : Erdos23Certificate89H8.block25 B331 = (-7811583487978330368000000000000) := by decide +kernel


theorem score331_26 : taggedBlock26 B331 tags331_6 = (0) := by decide +kernel


theorem score331_27 : Erdos23Certificate89H8.compressedBlock27 B331 = (-46330795859927040000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked331 : score (Erdos23Enumeration.matrix 8 0x80099b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B331 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B331 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B331 x y = Erdos23Certificate89H8Core.B331 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B331 symmetric Erdos23Certificate89H8Core.tags331_2  Erdos23Certificate89H8Core.tags331_3  Erdos23Certificate89H8Core.tags331_4  Erdos23Certificate89H8Core.tags331_6
    Erdos23Certificate89H8Core.tagsOK331_2 Erdos23Certificate89H8Core.labelsOK331_2 Erdos23Certificate89H8Core.tagsOK331_3 Erdos23Certificate89H8Core.labelsOK331_3 Erdos23Certificate89H8Core.tagsOK331_4 Erdos23Certificate89H8Core.labelsOK331_4 Erdos23Certificate89H8Core.tagsOK331_6 Erdos23Certificate89H8Core.labelsOK331_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score331_0, Erdos23Certificate89H8Core.score331_1, Erdos23Certificate89H8Core.score331_2, Erdos23Certificate89H8Core.score331_3, Erdos23Certificate89H8Core.score331_4, Erdos23Certificate89H8Core.score331_5, Erdos23Certificate89H8Core.score331_6, Erdos23Certificate89H8Core.score331_7, Erdos23Certificate89H8Core.score331_8, Erdos23Certificate89H8Core.score331_9, Erdos23Certificate89H8Core.score331_10, Erdos23Certificate89H8Core.score331_11, Erdos23Certificate89H8Core.score331_12, Erdos23Certificate89H8Core.score331_13, Erdos23Certificate89H8Core.score331_14, Erdos23Certificate89H8Core.score331_15, Erdos23Certificate89H8Core.score331_16, Erdos23Certificate89H8Core.score331_17, Erdos23Certificate89H8Core.score331_18, Erdos23Certificate89H8Core.score331_19, Erdos23Certificate89H8Core.score331_20, Erdos23Certificate89H8Core.score331_21, Erdos23Certificate89H8Core.score331_22, Erdos23Certificate89H8Core.score331_23, Erdos23Certificate89H8Core.score331_24, Erdos23Certificate89H8Core.score331_25, Erdos23Certificate89H8Core.score331_26, Erdos23Certificate89H8Core.score331_27]
  decide +kernel

end Erdos23Certificate89H8
