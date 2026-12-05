import Erdos23Certificate89H7SmallLookup191
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B191 : Matrix 8 := fromRows 8 #[198, 41, 49, 18, 12, 70, 33, 1]

def tags191_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (1, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK191_2 : checkFootprintTags B191 2 tags191_2 = true := by decide +kernel
theorem labelsOK191_2 : checkTagLabels models2 tags191_2 = true := by decide +kernel

def tags191_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (3, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (3, [0, 2, 7]), (1, [3, 4, 0]), (0, [0, 3, 5]), (1, [0, 6, 3]), (1, [0, 7, 3]), (0, [0, 4, 5]), (1, [0, 6, 4]), (1, [0, 7, 4]), (3, [6, 0, 5]), (1, [0, 7, 5]), (3, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [3, 1, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (3, [5, 1, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (3, [4, 2, 3]), (1, [2, 5, 3]), (0, [2, 3, 6]), (0, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (3, [5, 2, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 4, 6]), (1, [3, 4, 7]), (1, [5, 6, 3]), (0, [3, 5, 7]), (0, [3, 6, 7]), (1, [5, 6, 4]), (0, [4, 5, 7]), (0, [4, 6, 7]), (1, [5, 6, 7])]
theorem tagsOK191_3 : checkFootprintTags B191 3 tags191_3 = true := by decide +kernel
theorem labelsOK191_3 : checkTagLabels models3 tags191_3 = true := by decide +kernel

def tags191_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (11, [0, 1, 2, 7]), (13, [1, 3, 4, 0]), (11, [1, 0, 3, 5]), (13, [0, 1, 3, 6]), (13, [0, 1, 3, 7]), (3, [1, 0, 5, 4]), (3, [0, 1, 6, 4]), (3, [0, 1, 7, 4]), (30, [0, 5, 1, 6]), (13, [0, 1, 5, 7]), (11, [0, 1, 6, 7]), (13, [2, 4, 3, 0]), (3, [2, 0, 5, 3]), (3, [0, 2, 6, 3]), (3, [0, 2, 7, 3]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (13, [0, 2, 4, 7]), (30, [0, 5, 2, 6]), (13, [0, 2, 5, 7]), (11, [0, 2, 6, 7]), (1, [3, 4, 0, 5]), (12, [0, 3, 4, 6]), (12, [0, 3, 4, 7]), (3, [6, 0, 5, 3]), (1, [0, 7, 3, 5]), (3, [0, 6, 7, 3]), (3, [6, 0, 5, 4]), (1, [0, 7, 4, 5]), (3, [0, 6, 7, 4]), (13, [0, 6, 5, 7]), (13, [3, 4, 2, 1]), (13, [1, 5, 2, 3]), (1, [1, 3, 2, 6]), (1, [1, 3, 2, 7]), (13, [2, 5, 1, 4]), (1, [2, 4, 1, 6]), (1, [2, 4, 1, 7]), (11, [5, 1, 2, 6]), (3, [5, 1, 2, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 4, 5]), (3, [3, 1, 4, 6]), (3, [3, 1, 4, 7]), (13, [1, 5, 6, 3]), (3, [1, 3, 5, 7]), (1, [1, 3, 6, 7]), (3, [5, 1, 6, 4]), (1, [1, 5, 4, 7]), (0, [1, 4, 6, 7]), (3, [5, 1, 6, 7]), (13, [2, 4, 3, 5]), (3, [4, 2, 3, 6]), (3, [4, 2, 3, 7]), (3, [5, 2, 6, 3]), (1, [2, 5, 3, 7]), (0, [2, 3, 6, 7]), (13, [2, 5, 6, 4]), (3, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (3, [5, 2, 6, 7]), (12, [3, 5, 6, 4]), (1, [3, 4, 5, 7]), (1, [3, 4, 6, 7]), (1, [5, 6, 3, 7]), (1, [5, 6, 4, 7])]
theorem tagsOK191_4 : checkFootprintTags B191 4 tags191_4 = true := by decide +kernel
theorem labelsOK191_4 : checkTagLabels models4 tags191_4 = true := by decide +kernel

def tags191_6 : List (RootTag 8) := [(3308, [1, 2, 4, 3, 0, 5]), (1260, [0, 3, 4, 2, 1, 6]), (1260, [0, 3, 4, 2, 1, 7]), (3302, [0, 5, 1, 3, 2, 6]), (1197, [0, 1, 5, 2, 3, 7]), (1101, [0, 1, 3, 2, 6, 7]), (3302, [0, 5, 2, 4, 1, 6]), (1197, [0, 2, 5, 1, 4, 7]), (1101, [0, 2, 4, 1, 6, 7]), (1246, [0, 5, 1, 2, 6, 7]), (3298, [1, 6, 3, 4, 0, 5]), (1187, [1, 0, 3, 4, 7, 5]), (1110, [0, 3, 1, 4, 6, 7]), (1197, [0, 1, 5, 6, 3, 7]), (94, [0, 5, 1, 6, 7, 4]), (3298, [2, 6, 4, 3, 0, 5]), (1187, [2, 0, 4, 3, 7, 5]), (1110, [0, 4, 2, 3, 6, 7]), (94, [0, 5, 2, 6, 7, 3]), (1197, [0, 2, 5, 6, 4, 7]), (1185, [0, 6, 3, 4, 5, 7]), (1260, [5, 3, 4, 2, 1, 6]), (236, [1, 2, 4, 3, 5, 7]), (13, [3, 4, 2, 1, 6, 7]), (77, [5, 1, 3, 2, 6, 7]), (77, [5, 2, 4, 1, 6, 7]), (86, [3, 5, 1, 6, 4, 7]), (86, [4, 5, 2, 6, 3, 7])]
theorem tagsOK191_6 : checkFootprintTags B191 6 tags191_6 = true := by decide +kernel
theorem labelsOK191_6 : checkTagLabels models6 tags191_6 = true := by decide +kernel


theorem score191_0 : Erdos23Certificate89H8.block0 B191 = (-21796682915108344320000000000000) := by decide +kernel


theorem score191_1 : fastTagged1 B191 tags191_4 + 0 = (-3066924592534386462265545459840) := by decide +kernel


theorem score191_2 : Erdos23Certificate89H8.independentPairScore B191 + (tg3 B191 tags191_6 + 0) = (0) := by decide +kernel


theorem score191_3 : fastTagged4 B191 tags191_4 + 0 = (-365745016929133981265971891200) := by decide +kernel


theorem score191_4 : taggedBlock4 B191 tags191_6 = (0) := by decide +kernel


theorem score191_5 : Erdos23Certificate89H8.block5 B191 = (638457149704872960000000000000) := by decide +kernel


theorem score191_6 : taggedBlock6 B191 tags191_6 = (-6712487096124902400000000000000) := by decide +kernel


theorem score191_7 : taggedBlock7 B191 tags191_6 = (0) := by decide +kernel


theorem score191_8 : fastTagged15 B191 tags191_4 + 0 = (12297381620845038975092815056000) := by decide +kernel


theorem score191_9 : taggedBlock9 B191 tags191_6 = (35628297885193438656000000000000) := by decide +kernel


theorem score191_10 : fastTagged21 B191 tags191_4 + 0 = (12552698928022927242795934202880) := by decide +kernel


theorem score191_11 : taggedBlock11 B191 tags191_6 = (-6247290509290403825169367296000) := by decide +kernel


theorem score191_12 : taggedBlock12 B191 tags191_6 = (-19658501033876812800000000000000) := by decide +kernel


theorem score191_13 : memoGram29 B191 tags191_3 + 0 = (5368524973483033130462199475200) := by
  have symm : Symmetric B191 := by
    change ∀ a b : Fin 8, B191 a b = B191 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B191 tags191_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B191 symm tags191_3 tagsOK191_3 labelsOK191_3,
    ← Erdos23Certificate89H8.coreBlock13 B191 symm]
  have same : B191 = Erdos23Enumeration.matrix 8 0x309b13 := packedMatrix_eq 8 0x309b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_191


theorem score191_14 : fusedGram30 B191 tags191_4 + 0 = (-2290390777989342208652958984960) := by decide +kernel


theorem score191_15 : fastTagged31 B191 tags191_4 + 0 = (-6837551494327843454683300231680) := by decide +kernel


theorem score191_16 : taggedBlock16 B191 tags191_6 = (-1109084296809062539584489024000) := by decide +kernel


theorem score191_17 : memoGram37 B191 tags191_3 + 0 = (19038141208812744360640107532800) := by
  have symm : Symmetric B191 := by
    change ∀ a b : Fin 8, B191 a b = B191 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B191 tags191_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B191 symm tags191_3 tagsOK191_3 labelsOK191_3,
    ← Erdos23Certificate89H8.coreBlock17 B191 symm]
  have same : B191 = Erdos23Enumeration.matrix 8 0x309b13 := packedMatrix_eq 8 0x309b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_191


theorem score191_18 : taggedBlock18 B191 tags191_6 = (11771064563436763200000000000000) := by decide +kernel


theorem score191_19 : fastTagged43 B191 tags191_4 + 0 = (4619021040953579154826504742400) := by decide +kernel


theorem score191_20 : taggedBlock20 B191 tags191_6 = (-17140966196172255360000000000000) := by decide +kernel


theorem score191_21 : memoGram48 B191 tags191_3 + 0 = (-5646825419991945870945416275200) := by
  have symm : Symmetric B191 := by
    change ∀ a b : Fin 8, B191 a b = B191 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B191 tags191_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B191 symm tags191_3 tagsOK191_3 labelsOK191_3,
    ← Erdos23Certificate89H8.coreBlock21 B191 symm]
  have same : B191 = Erdos23Enumeration.matrix 8 0x309b13 := packedMatrix_eq 8 0x309b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_191


theorem score191_22 : quadFast49 B191 tags191_2 + 0 = (2966573171179434182986597824000) := by
  have symm : Symmetric B191 := by
    change ∀ a b : Fin 8, B191 a b = B191 b a
    decide +kernel
  rw [quadFast_eq49 B191 symm tags191_2 tagsOK191_2]
  change taggedBlock22 B191 tags191_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B191 symm tags191_2 tagsOK191_2 labelsOK191_2,
    ← Erdos23Certificate89H8.coreBlock22 B191 symm]
  have same : B191 = Erdos23Enumeration.matrix 8 0x309b13 := packedMatrix_eq 8 0x309b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_191


theorem score191_23 : taggedBlock23 B191 tags191_6 = (0) := by decide +kernel


theorem score191_24 : memoGram51 B191 tags191_2 + 0 = (-94678051800135622977221817600) := by
  have symm : Symmetric B191 := by
    change ∀ a b : Fin 8, B191 a b = B191 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B191 tags191_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B191 symm tags191_2 tagsOK191_2 labelsOK191_2,
    ← Erdos23Certificate89H8.coreBlock24 B191 symm]
  have same : B191 = Erdos23Enumeration.matrix 8 0x309b13 := packedMatrix_eq 8 0x309b13
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_191


theorem score191_25 : Erdos23Certificate89H8.block25 B191 = (-6810591773743502976000000000000) := by decide +kernel


theorem score191_26 : taggedBlock26 B191 tags191_6 = (0) := by decide +kernel


theorem score191_27 : Erdos23Certificate89H8.compressedBlock27 B191 = (-7217527988663879040000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked191 : score (Erdos23Enumeration.matrix 8 0x309b13) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B191 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B191 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B191 x y = Erdos23Certificate89H8Core.B191 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B191 symmetric Erdos23Certificate89H8Core.tags191_2  Erdos23Certificate89H8Core.tags191_3  Erdos23Certificate89H8Core.tags191_4  Erdos23Certificate89H8Core.tags191_6
    Erdos23Certificate89H8Core.tagsOK191_2 Erdos23Certificate89H8Core.labelsOK191_2 Erdos23Certificate89H8Core.tagsOK191_3 Erdos23Certificate89H8Core.labelsOK191_3 Erdos23Certificate89H8Core.tagsOK191_4 Erdos23Certificate89H8Core.labelsOK191_4 Erdos23Certificate89H8Core.tagsOK191_6 Erdos23Certificate89H8Core.labelsOK191_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score191_0, Erdos23Certificate89H8Core.score191_1, Erdos23Certificate89H8Core.score191_2, Erdos23Certificate89H8Core.score191_3, Erdos23Certificate89H8Core.score191_4, Erdos23Certificate89H8Core.score191_5, Erdos23Certificate89H8Core.score191_6, Erdos23Certificate89H8Core.score191_7, Erdos23Certificate89H8Core.score191_8, Erdos23Certificate89H8Core.score191_9, Erdos23Certificate89H8Core.score191_10, Erdos23Certificate89H8Core.score191_11, Erdos23Certificate89H8Core.score191_12, Erdos23Certificate89H8Core.score191_13, Erdos23Certificate89H8Core.score191_14, Erdos23Certificate89H8Core.score191_15, Erdos23Certificate89H8Core.score191_16, Erdos23Certificate89H8Core.score191_17, Erdos23Certificate89H8Core.score191_18, Erdos23Certificate89H8Core.score191_19, Erdos23Certificate89H8Core.score191_20, Erdos23Certificate89H8Core.score191_21, Erdos23Certificate89H8Core.score191_22, Erdos23Certificate89H8Core.score191_23, Erdos23Certificate89H8Core.score191_24, Erdos23Certificate89H8Core.score191_25, Erdos23Certificate89H8Core.score191_26, Erdos23Certificate89H8Core.score191_27]
  decide +kernel

end Erdos23Certificate89H8
