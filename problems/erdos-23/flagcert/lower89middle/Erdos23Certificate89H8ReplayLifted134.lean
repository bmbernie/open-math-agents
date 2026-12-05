import Erdos23Certificate89H7SmallLookup134
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B134 : Matrix 8 := fromRows 8 #[166, 73, 17, 18, 12, 65, 34, 1]

def tags134_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK134_2 : checkFootprintTags B134 2 tags134_2 = true := by decide +kernel
theorem labelsOK134_2 : checkTagLabels models2 tags134_2 = true := by decide +kernel

def tags134_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (3, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (3, [0, 2, 7]), (1, [3, 4, 0]), (1, [0, 5, 3]), (0, [0, 3, 6]), (1, [0, 7, 3]), (1, [0, 5, 4]), (0, [0, 4, 6]), (1, [0, 7, 4]), (3, [5, 0, 6]), (3, [0, 5, 7]), (1, [0, 7, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (1, [1, 6, 2]), (0, [1, 2, 7]), (3, [3, 1, 4]), (1, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (1, [1, 6, 4]), (0, [1, 4, 7]), (3, [6, 1, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (3, [4, 2, 3]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [5, 6, 2]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (1, [5, 6, 3]), (0, [3, 5, 7]), (0, [3, 6, 7]), (1, [5, 6, 4]), (0, [4, 5, 7]), (0, [4, 6, 7]), (1, [5, 6, 7])]
theorem tagsOK134_3 : checkFootprintTags B134 3 tags134_3 = true := by decide +kernel
theorem labelsOK134_3 : checkTagLabels models3 tags134_3 = true := by decide +kernel

def tags134_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (11, [0, 1, 2, 5]), (13, [0, 1, 6, 2]), (11, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (13, [0, 1, 3, 5]), (11, [1, 0, 3, 6]), (13, [0, 1, 3, 7]), (3, [0, 1, 5, 4]), (3, [1, 0, 6, 4]), (3, [0, 1, 7, 4]), (30, [0, 6, 1, 5]), (11, [0, 1, 5, 7]), (13, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [0, 2, 5, 3]), (1, [0, 2, 3, 6]), (3, [0, 2, 7, 3]), (13, [0, 2, 4, 5]), (3, [2, 0, 4, 6]), (13, [0, 2, 4, 7]), (13, [0, 5, 6, 2]), (11, [0, 2, 5, 7]), (3, [0, 2, 7, 6]), (12, [0, 3, 4, 5]), (1, [3, 4, 0, 6]), (12, [0, 3, 4, 7]), (3, [5, 0, 6, 3]), (3, [0, 5, 7, 3]), (1, [0, 7, 3, 6]), (3, [5, 0, 6, 4]), (3, [0, 5, 7, 4]), (1, [0, 7, 4, 6]), (13, [0, 5, 6, 7]), (13, [3, 4, 2, 1]), (1, [1, 3, 2, 5]), (3, [1, 3, 6, 2]), (1, [1, 3, 2, 7]), (1, [2, 4, 1, 5]), (12, [1, 2, 4, 6]), (1, [2, 4, 1, 7]), (3, [6, 1, 5, 2]), (0, [1, 2, 5, 7]), (1, [1, 6, 2, 7]), (3, [3, 1, 4, 5]), (13, [1, 3, 4, 6]), (3, [3, 1, 4, 7]), (13, [1, 6, 5, 3]), (1, [1, 3, 5, 7]), (3, [1, 3, 6, 7]), (3, [6, 1, 5, 4]), (0, [1, 4, 5, 7]), (1, [1, 6, 4, 7]), (3, [6, 1, 5, 7]), (3, [4, 2, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (1, [5, 6, 2, 3]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (12, [2, 5, 6, 4]), (1, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (1, [5, 6, 2, 7]), (12, [3, 5, 6, 4]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (1, [5, 6, 3, 7]), (1, [5, 6, 4, 7])]
theorem tagsOK134_4 : checkFootprintTags B134 4 tags134_4 = true := by decide +kernel
theorem labelsOK134_4 : checkTagLabels models4 tags134_4 = true := by decide +kernel

def tags134_6 : List (RootTag 8) := [(1260, [0, 3, 4, 2, 1, 5]), (1260, [1, 2, 4, 3, 0, 6]), (1260, [0, 3, 4, 2, 1, 7]), (1197, [0, 1, 6, 5, 3, 2]), (1101, [0, 1, 3, 2, 5, 7]), (1109, [0, 1, 3, 6, 2, 7]), (3298, [0, 6, 2, 4, 1, 5]), (1101, [0, 2, 4, 1, 5, 7]), (1187, [0, 1, 2, 4, 6, 7]), (1118, [0, 6, 1, 5, 2, 7]), (3298, [1, 5, 3, 4, 0, 6]), (1110, [0, 3, 1, 4, 5, 7]), (1187, [1, 0, 3, 4, 7, 6]), (1197, [0, 1, 6, 5, 3, 7]), (94, [0, 6, 1, 5, 7, 4]), (1196, [4, 5, 0, 2, 6, 3]), (1110, [0, 4, 2, 3, 5, 7]), (86, [0, 4, 2, 3, 7, 6]), (77, [0, 5, 6, 2, 7, 3]), (1187, [0, 2, 5, 6, 4, 7]), (1185, [0, 5, 3, 4, 6, 7]), (1196, [4, 6, 1, 3, 5, 2]), (13, [3, 4, 2, 1, 5, 7]), (86, [1, 4, 3, 2, 6, 7]), (13, [1, 6, 5, 3, 2, 7]), (76, [6, 2, 4, 1, 5, 7]), (86, [3, 6, 1, 5, 4, 7]), (76, [4, 5, 6, 2, 3, 7])]
theorem tagsOK134_6 : checkFootprintTags B134 6 tags134_6 = true := by decide +kernel
theorem labelsOK134_6 : checkTagLabels models6 tags134_6 = true := by decide +kernel


theorem score134_0 : Erdos23Certificate89H8.block0 B134 = (-8924626075477432320000000000000) := by decide +kernel


theorem score134_1 : fastTagged1 B134 tags134_4 + 0 = (-8686051361349487416585015986880) := by decide +kernel


theorem score134_2 : Erdos23Certificate89H8.independentPairScore B134 + (tg3 B134 tags134_6 + 0) = (0) := by decide +kernel


theorem score134_3 : fastTagged4 B134 tags134_4 + 0 = (663978345259672854770110678080) := by decide +kernel


theorem score134_4 : taggedBlock4 B134 tags134_6 = (0) := by decide +kernel


theorem score134_5 : Erdos23Certificate89H8.block5 B134 = (-275754322994008320000000000000) := by decide +kernel


theorem score134_6 : taggedBlock6 B134 tags134_6 = (0) := by decide +kernel


theorem score134_7 : taggedBlock7 B134 tags134_6 = (0) := by decide +kernel


theorem score134_8 : fastTagged15 B134 tags134_4 + 0 = (3662104047436380622002853006080) := by decide +kernel


theorem score134_9 : taggedBlock9 B134 tags134_6 = (-3115325366127817920000000000000) := by decide +kernel


theorem score134_10 : fastTagged21 B134 tags134_4 + 0 = (1150289916526572721323340815360) := by decide +kernel


theorem score134_11 : taggedBlock11 B134 tags134_6 = (-10752552580341688142248474560000) := by decide +kernel


theorem score134_12 : taggedBlock12 B134 tags134_6 = (-7018794504425168169573518496000) := by decide +kernel


theorem score134_13 : memoGram29 B134 tags134_3 + 0 = (-761632018269429515186059804800) := by
  have symm : Symmetric B134 := by
    change ∀ a b : Fin 8, B134 a b = B134 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B134 tags134_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B134 symm tags134_3 tagsOK134_3 labelsOK134_3,
    ← Erdos23Certificate89H8.coreBlock13 B134 symm]
  have same : B134 = Erdos23Enumeration.matrix 8 0x310713 := packedMatrix_eq 8 0x310713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_134


theorem score134_14 : fusedGram30 B134 tags134_4 + 0 = (223460215856295470021688364800) := by decide +kernel


theorem score134_15 : fastTagged31 B134 tags134_4 + 0 = (2200169879031716516588150256000) := by decide +kernel


theorem score134_16 : taggedBlock16 B134 tags134_6 = (21285564751234285946772916896000) := by decide +kernel


theorem score134_17 : memoGram37 B134 tags134_3 + 0 = (13458714843125144567567732832000) := by
  have symm : Symmetric B134 := by
    change ∀ a b : Fin 8, B134 a b = B134 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B134 tags134_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B134 symm tags134_3 tagsOK134_3 labelsOK134_3,
    ← Erdos23Certificate89H8.coreBlock17 B134 symm]
  have same : B134 = Erdos23Enumeration.matrix 8 0x310713 := packedMatrix_eq 8 0x310713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_134


theorem score134_18 : taggedBlock18 B134 tags134_6 = (7835079540659152320000000000000) := by decide +kernel


theorem score134_19 : fastTagged43 B134 tags134_4 + 0 = (-4321416400689413116169171976960) := by decide +kernel


theorem score134_20 : taggedBlock20 B134 tags134_6 = (-13304089554487744320000000000000) := by decide +kernel


theorem score134_21 : memoGram48 B134 tags134_3 + 0 = (384067810730392644246445824000) := by
  have symm : Symmetric B134 := by
    change ∀ a b : Fin 8, B134 a b = B134 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B134 tags134_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B134 symm tags134_3 tagsOK134_3 labelsOK134_3,
    ← Erdos23Certificate89H8.coreBlock21 B134 symm]
  have same : B134 = Erdos23Enumeration.matrix 8 0x310713 := packedMatrix_eq 8 0x310713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_134


theorem score134_22 : quadFast49 B134 tags134_2 + 0 = (2310711326423951517104334912000) := by
  have symm : Symmetric B134 := by
    change ∀ a b : Fin 8, B134 a b = B134 b a
    decide +kernel
  rw [quadFast_eq49 B134 symm tags134_2 tagsOK134_2]
  change taggedBlock22 B134 tags134_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B134 symm tags134_2 tagsOK134_2 labelsOK134_2,
    ← Erdos23Certificate89H8.coreBlock22 B134 symm]
  have same : B134 = Erdos23Enumeration.matrix 8 0x310713 := packedMatrix_eq 8 0x310713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_134


theorem score134_23 : taggedBlock23 B134 tags134_6 = (4410484372944397440000000000000) := by decide +kernel


theorem score134_24 : memoGram51 B134 tags134_2 + 0 = (-2517715707863266987673228755200) := by
  have symm : Symmetric B134 := by
    change ∀ a b : Fin 8, B134 a b = B134 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B134 tags134_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B134 symm tags134_2 tagsOK134_2 labelsOK134_2,
    ← Erdos23Certificate89H8.coreBlock24 B134 symm]
  have same : B134 = Erdos23Enumeration.matrix 8 0x310713 := packedMatrix_eq 8 0x310713
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_134


theorem score134_25 : Erdos23Certificate89H8.block25 B134 = (3222471201164861184000000000000) := by decide +kernel


theorem score134_26 : taggedBlock26 B134 tags134_6 = (0) := by decide +kernel


theorem score134_27 : Erdos23Certificate89H8.compressedBlock27 B134 = (-1244876006242249920000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked134 : score (Erdos23Enumeration.matrix 8 0x310713) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B134 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B134 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B134 x y = Erdos23Certificate89H8Core.B134 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B134 symmetric Erdos23Certificate89H8Core.tags134_2  Erdos23Certificate89H8Core.tags134_3  Erdos23Certificate89H8Core.tags134_4  Erdos23Certificate89H8Core.tags134_6
    Erdos23Certificate89H8Core.tagsOK134_2 Erdos23Certificate89H8Core.labelsOK134_2 Erdos23Certificate89H8Core.tagsOK134_3 Erdos23Certificate89H8Core.labelsOK134_3 Erdos23Certificate89H8Core.tagsOK134_4 Erdos23Certificate89H8Core.labelsOK134_4 Erdos23Certificate89H8Core.tagsOK134_6 Erdos23Certificate89H8Core.labelsOK134_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score134_0, Erdos23Certificate89H8Core.score134_1, Erdos23Certificate89H8Core.score134_2, Erdos23Certificate89H8Core.score134_3, Erdos23Certificate89H8Core.score134_4, Erdos23Certificate89H8Core.score134_5, Erdos23Certificate89H8Core.score134_6, Erdos23Certificate89H8Core.score134_7, Erdos23Certificate89H8Core.score134_8, Erdos23Certificate89H8Core.score134_9, Erdos23Certificate89H8Core.score134_10, Erdos23Certificate89H8Core.score134_11, Erdos23Certificate89H8Core.score134_12, Erdos23Certificate89H8Core.score134_13, Erdos23Certificate89H8Core.score134_14, Erdos23Certificate89H8Core.score134_15, Erdos23Certificate89H8Core.score134_16, Erdos23Certificate89H8Core.score134_17, Erdos23Certificate89H8Core.score134_18, Erdos23Certificate89H8Core.score134_19, Erdos23Certificate89H8Core.score134_20, Erdos23Certificate89H8Core.score134_21, Erdos23Certificate89H8Core.score134_22, Erdos23Certificate89H8Core.score134_23, Erdos23Certificate89H8Core.score134_24, Erdos23Certificate89H8Core.score134_25, Erdos23Certificate89H8Core.score134_26, Erdos23Certificate89H8Core.score134_27]
  decide +kernel

end Erdos23Certificate89H8
