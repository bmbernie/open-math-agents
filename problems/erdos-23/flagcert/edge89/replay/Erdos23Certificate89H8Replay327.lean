import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B327 : Matrix 8 := fromRows 8 #[70, 57, 57, 6, 6, 6, 1, 0]

def tags327_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK327_2 : checkFootprintTags B327 2 tags327_2 = true := by decide +kernel
theorem labelsOK327_2 : checkTagLabels models2 tags327_2 = true := by decide +kernel

def tags327_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (1, [0, 6, 3]), (0, [0, 3, 7]), (0, [0, 4, 5]), (1, [0, 6, 4]), (0, [0, 4, 7]), (1, [0, 6, 5]), (0, [0, 5, 7]), (1, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK327_3 : checkFootprintTags B327 3 tags327_3 = true := by decide +kernel
theorem labelsOK327_3 : checkTagLabels models3 tags327_3 = true := by decide +kernel

def tags327_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (13, [0, 1, 3, 6]), (3, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (13, [0, 1, 4, 6]), (3, [1, 0, 4, 7]), (13, [0, 1, 5, 6]), (3, [1, 0, 5, 7]), (3, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (13, [0, 2, 3, 6]), (3, [2, 0, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 2, 5, 6]), (3, [2, 0, 5, 7]), (3, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (1, [0, 6, 3, 4]), (0, [0, 3, 4, 7]), (1, [0, 6, 3, 5]), (0, [0, 3, 5, 7]), (1, [0, 6, 3, 7]), (1, [0, 6, 4, 5]), (0, [0, 4, 5, 7]), (1, [0, 6, 4, 7]), (1, [0, 6, 5, 7]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (30, [1, 2, 4, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (3, [5, 1, 2, 6]), (3, [5, 1, 2, 7]), (0, [1, 2, 6, 7]), (11, [1, 3, 4, 5]), (3, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (3, [1, 3, 5, 6]), (3, [1, 3, 5, 7]), (1, [1, 3, 6, 7]), (3, [1, 4, 5, 6]), (3, [1, 4, 5, 7]), (1, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (11, [2, 3, 4, 5]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (3, [2, 3, 5, 6]), (3, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (1, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK327_4 : checkFootprintTags B327 4 tags327_4 = true := by decide +kernel
theorem labelsOK327_4 : checkTagLabels models4 tags327_4 = true := by decide +kernel

def tags327_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (3302, [1, 2, 0, 6, 3, 4]), (222, [1, 2, 0, 3, 4, 7]), (3302, [1, 2, 0, 6, 3, 5]), (222, [1, 2, 0, 3, 5, 7]), (94, [0, 3, 1, 2, 6, 7]), (3302, [1, 2, 0, 6, 4, 5]), (222, [1, 2, 0, 4, 5, 7]), (94, [0, 4, 1, 2, 6, 7]), (94, [0, 5, 1, 2, 6, 7]), (1101, [1, 0, 6, 3, 4, 5]), (75, [1, 0, 3, 4, 5, 7]), (77, [1, 0, 6, 3, 4, 7]), (77, [1, 0, 6, 3, 5, 7]), (77, [1, 0, 6, 4, 5, 7]), (1101, [2, 0, 6, 3, 4, 5]), (75, [2, 0, 3, 4, 5, 7]), (77, [2, 0, 6, 3, 4, 7]), (77, [2, 0, 6, 3, 5, 7]), (77, [2, 0, 6, 4, 5, 7]), (1, [0, 6, 3, 4, 5, 7]), (222, [1, 2, 3, 4, 5, 6]), (222, [1, 2, 3, 4, 5, 7]), (30, [1, 2, 3, 4, 6, 7]), (30, [1, 2, 3, 5, 6, 7]), (30, [1, 2, 4, 5, 6, 7]), (11, [1, 3, 4, 5, 6, 7]), (11, [2, 3, 4, 5, 6, 7])]
theorem tagsOK327_6 : checkFootprintTags B327 6 tags327_6 = true := by decide +kernel
theorem labelsOK327_6 : checkTagLabels models6 tags327_6 = true := by decide +kernel


theorem score327_0 : Erdos23Certificate89H8.block0 B327 = (-8924626075477432320000000000000) := by decide +kernel


theorem score327_1 : fastTagged1 B327 tags327_4 + 0 = (0) := by decide +kernel


theorem score327_2 : Erdos23Certificate89H8.independentPairScore B327 + (tg3 B327 tags327_6 + 0) = (0) := by decide +kernel


theorem score327_3 : fastTagged4 B327 tags327_4 + 0 = (-2343367389879965095738110391680) := by decide +kernel


theorem score327_4 : taggedBlock4 B327 tags327_6 = (0) := by decide +kernel


theorem score327_5 : Erdos23Certificate89H8.block5 B327 = (-2693662297303824000000000000000) := by decide +kernel


theorem score327_6 : taggedBlock6 B327 tags327_6 = (17187271699124341333068802560000) := by decide +kernel


theorem score327_7 : taggedBlock7 B327 tags327_6 = (0) := by decide +kernel


theorem score327_8 : fastTagged15 B327 tags327_4 + 0 = (4257002907817971252689915354880) := by decide +kernel


theorem score327_9 : taggedBlock9 B327 tags327_6 = (0) := by decide +kernel


theorem score327_10 : fastTagged21 B327 tags327_4 + 0 = (-10682684827923238600313461685760) := by decide +kernel


theorem score327_11 : taggedBlock11 B327 tags327_6 = (-36363296439464037120000000000000) := by decide +kernel


theorem score327_12 : taggedBlock12 B327 tags327_6 = (-27025332360043691520000000000000) := by decide +kernel


theorem score327_13 : fastTagged29 B327 tags327_3 + 0 = (1160011229948167601271813638400) := by decide +kernel


theorem score327_14 : fastTagged30 B327 tags327_4 + 0 = (27923236460961894657213166736640) := by decide +kernel


theorem score327_15 : fastTagged31 B327 tags327_4 + 0 = (-9290952415915417392050530437120) := by decide +kernel


theorem score327_16 : taggedBlock16 B327 tags327_6 = (-3546396932189625360000000000000) := by decide +kernel


theorem score327_17 : fastTagged37 B327 tags327_3 + 0 = (-16756773350198326832063649772800) := by decide +kernel


theorem score327_18 : taggedBlock18 B327 tags327_6 = (-365089801835404800000000000000) := by decide +kernel


theorem score327_19 : fastTagged43 B327 tags327_4 + 0 = (6097355817898300304978440627200) := by decide +kernel


theorem score327_20 : taggedBlock20 B327 tags327_6 = (15559017997753137600000000000000) := by decide +kernel


theorem score327_21 : fastTagged48 B327 tags327_3 + 0 = (8643124717410526342816598812800) := by decide +kernel


theorem score327_22 : fastTagged49 B327 tags327_2 + 0 = (-3103137002665139833508822784000) := by decide +kernel


theorem score327_23 : taggedBlock23 B327 tags327_6 = (0) := by decide +kernel


theorem score327_24 : fastTagged51 B327 tags327_2 + 0 = (702100520776376599091350752000) := by decide +kernel


theorem score327_25 : Erdos23Certificate89H8.block25 B327 = (13454404421613192576000000000000) := by decide +kernel


theorem score327_26 : taggedBlock26 B327 tags327_6 = (0) := by decide +kernel


theorem score327_27 : Erdos23Certificate89H8.compressedBlock27 B327 = (-6795786658360392000000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked327 : score (Erdos23Enumeration.matrix 8 0x99b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B327 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B327 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B327 x y = Erdos23Certificate89H8Core.B327 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B327 symmetric Erdos23Certificate89H8Core.tags327_2  Erdos23Certificate89H8Core.tags327_3  Erdos23Certificate89H8Core.tags327_4  Erdos23Certificate89H8Core.tags327_6
    Erdos23Certificate89H8Core.tagsOK327_2 Erdos23Certificate89H8Core.labelsOK327_2 Erdos23Certificate89H8Core.tagsOK327_3 Erdos23Certificate89H8Core.labelsOK327_3 Erdos23Certificate89H8Core.tagsOK327_4 Erdos23Certificate89H8Core.labelsOK327_4 Erdos23Certificate89H8Core.tagsOK327_6 Erdos23Certificate89H8Core.labelsOK327_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score327_0, Erdos23Certificate89H8Core.score327_1, Erdos23Certificate89H8Core.score327_2, Erdos23Certificate89H8Core.score327_3, Erdos23Certificate89H8Core.score327_4, Erdos23Certificate89H8Core.score327_5, Erdos23Certificate89H8Core.score327_6, Erdos23Certificate89H8Core.score327_7, Erdos23Certificate89H8Core.score327_8, Erdos23Certificate89H8Core.score327_9, Erdos23Certificate89H8Core.score327_10, Erdos23Certificate89H8Core.score327_11, Erdos23Certificate89H8Core.score327_12, Erdos23Certificate89H8Core.score327_13, Erdos23Certificate89H8Core.score327_14, Erdos23Certificate89H8Core.score327_15, Erdos23Certificate89H8Core.score327_16, Erdos23Certificate89H8Core.score327_17, Erdos23Certificate89H8Core.score327_18, Erdos23Certificate89H8Core.score327_19, Erdos23Certificate89H8Core.score327_20, Erdos23Certificate89H8Core.score327_21, Erdos23Certificate89H8Core.score327_22, Erdos23Certificate89H8Core.score327_23, Erdos23Certificate89H8Core.score327_24, Erdos23Certificate89H8Core.score327_25, Erdos23Certificate89H8Core.score327_26, Erdos23Certificate89H8Core.score327_27]
  decide +kernel

end Erdos23Certificate89H8
