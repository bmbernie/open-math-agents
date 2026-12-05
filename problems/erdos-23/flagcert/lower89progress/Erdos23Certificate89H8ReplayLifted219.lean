import Erdos23Certificate89H7SmallLookup219
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B219 : Matrix 8 := fromRows 8 #[54, 73, 137, 6, 1, 1, 2, 4]

def tags219_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (1, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK219_2 : checkFootprintTags B219 2 tags219_2 = true := by decide +kernel
theorem labelsOK219_2 : checkTagLabels models2 tags219_2 = true := by decide +kernel

def tags219_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [0, 2, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (3, [2, 0, 7]), (1, [0, 4, 3]), (1, [0, 5, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (3, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (0, [1, 2, 4]), (0, [1, 2, 5]), (1, [1, 6, 2]), (1, [2, 7, 1]), (1, [1, 3, 4]), (1, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (0, [1, 4, 5]), (1, [1, 6, 4]), (0, [1, 4, 7]), (1, [1, 6, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (1, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (3, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (1, [2, 7, 4]), (0, [2, 5, 6]), (1, [2, 7, 5]), (1, [2, 7, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK219_3 : checkFootprintTags B219 3 tags219_3 = true := by decide +kernel
theorem labelsOK219_3 : checkTagLabels models3 tags219_3 = true := by decide +kernel

def tags219_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (11, [0, 1, 2, 4]), (11, [0, 1, 2, 5]), (13, [0, 1, 6, 2]), (13, [0, 2, 7, 1]), (13, [0, 1, 3, 4]), (13, [0, 1, 3, 5]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (11, [0, 1, 4, 5]), (13, [0, 1, 6, 4]), (3, [0, 1, 4, 7]), (13, [0, 1, 6, 5]), (3, [0, 1, 5, 7]), (3, [1, 0, 6, 7]), (13, [0, 2, 3, 4]), (13, [0, 2, 3, 5]), (3, [2, 0, 3, 6]), (11, [2, 0, 3, 7]), (11, [0, 2, 4, 5]), (3, [0, 2, 4, 6]), (13, [0, 2, 7, 4]), (3, [0, 2, 5, 6]), (13, [0, 2, 7, 5]), (3, [2, 0, 7, 6]), (3, [0, 4, 5, 3]), (1, [0, 4, 3, 6]), (1, [0, 4, 3, 7]), (1, [0, 5, 3, 6]), (1, [0, 5, 3, 7]), (0, [0, 3, 6, 7]), (3, [0, 4, 5, 6]), (3, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (1, [0, 5, 6, 7]), (3, [3, 1, 2, 4]), (3, [3, 1, 2, 5]), (13, [1, 3, 2, 6]), (13, [2, 3, 1, 7]), (0, [1, 2, 4, 5]), (1, [1, 6, 2, 4]), (1, [2, 7, 1, 4]), (1, [1, 6, 2, 5]), (1, [2, 7, 1, 5]), (12, [1, 2, 7, 6]), (1, [1, 3, 4, 5]), (3, [1, 3, 6, 4]), (1, [1, 3, 4, 7]), (3, [1, 3, 6, 5]), (1, [1, 3, 5, 7]), (3, [1, 3, 6, 7]), (1, [1, 6, 4, 5]), (0, [1, 4, 5, 7]), (1, [1, 6, 4, 7]), (1, [1, 6, 5, 7]), (1, [2, 3, 4, 5]), (1, [2, 3, 4, 6]), (3, [2, 3, 7, 4]), (1, [2, 3, 5, 6]), (3, [2, 3, 7, 5]), (3, [2, 3, 7, 6]), (0, [2, 4, 5, 6]), (1, [2, 7, 4, 5]), (1, [2, 7, 4, 6]), (1, [2, 7, 5, 6]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK219_4 : checkFootprintTags B219 4 tags219_4 = true := by decide +kernel
theorem labelsOK219_4 : checkTagLabels models4 tags219_4 = true := by decide +kernel

def tags219_6 : List (RootTag 8) := [(1118, [0, 3, 1, 2, 4, 5]), (1197, [0, 1, 3, 2, 6, 4]), (1197, [0, 2, 3, 1, 7, 4]), (1197, [0, 1, 3, 2, 6, 5]), (1197, [0, 2, 3, 1, 7, 5]), (1182, [1, 2, 0, 3, 7, 6]), (1101, [0, 1, 6, 2, 4, 5]), (1101, [0, 2, 7, 1, 4, 5]), (1187, [0, 1, 2, 7, 6, 4]), (1187, [0, 1, 2, 7, 6, 5]), (1109, [0, 1, 3, 6, 4, 5]), (77, [0, 1, 3, 4, 5, 7]), (77, [1, 0, 4, 3, 6, 7]), (77, [1, 0, 5, 3, 6, 7]), (77, [0, 1, 6, 4, 5, 7]), (77, [0, 2, 3, 4, 5, 6]), (1109, [0, 2, 3, 7, 4, 5]), (77, [2, 0, 4, 3, 7, 6]), (77, [2, 0, 5, 3, 7, 6]), (77, [0, 2, 7, 4, 5, 6]), (3, [0, 4, 5, 3, 6, 7]), (13, [1, 3, 2, 6, 4, 5]), (13, [2, 3, 1, 7, 4, 5]), (86, [1, 2, 3, 7, 6, 4]), (86, [1, 2, 3, 7, 6, 5]), (12, [1, 2, 7, 6, 4, 5]), (3, [1, 3, 6, 4, 5, 7]), (3, [2, 3, 7, 4, 5, 6])]
theorem tagsOK219_6 : checkFootprintTags B219 6 tags219_6 = true := by decide +kernel
theorem labelsOK219_6 : checkTagLabels models6 tags219_6 = true := by decide +kernel


theorem score219_0 : Erdos23Certificate89H8.block0 B219 = (3947430764153479680000000000000) := by decide +kernel


theorem score219_1 : fastTagged1 B219 tags219_4 + 0 = (-4394657743041457438375766192640) := by decide +kernel


theorem score219_2 : Erdos23Certificate89H8.independentPairScore B219 + (tg3 B219 tags219_6 + 0) = (0) := by decide +kernel


theorem score219_3 : fastTagged4 B219 tags219_4 + 0 = (-2102585548891530917181543058560) := by decide +kernel


theorem score219_4 : taggedBlock4 B219 tags219_6 = (0) := by decide +kernel


theorem score219_5 : Erdos23Certificate89H8.block5 B219 = (-551508645988016640000000000000) := by decide +kernel


theorem score219_6 : taggedBlock6 B219 tags219_6 = (59260037956902170795738225664000) := by decide +kernel


theorem score219_7 : taggedBlock7 B219 tags219_6 = (0) := by decide +kernel


theorem score219_8 : fastTagged15 B219 tags219_4 + 0 = (-33501733434792733257618926273280) := by decide +kernel


theorem score219_9 : taggedBlock9 B219 tags219_6 = (29902967830265967360000000000000) := by decide +kernel


theorem score219_10 : fastTagged21 B219 tags219_4 + 0 = (-5280336960147763324660816243200) := by decide +kernel


theorem score219_11 : taggedBlock11 B219 tags219_6 = (0) := by decide +kernel


theorem score219_12 : taggedBlock12 B219 tags219_6 = (0) := by decide +kernel


theorem score219_13 : memoGram29 B219 tags219_3 + 0 = (-8093540916463507948883332569600) := by
  have symm : Symmetric B219 := by
    change ∀ a b : Fin 8, B219 a b = B219 b a
    decide +kernel
  rw [memoGram_eq29, fastTagged_eq29]
  change taggedBlock13 B219 tags219_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq13 B219 symm tags219_3 tagsOK219_3 labelsOK219_3,
    ← Erdos23Certificate89H8.coreBlock13 B219 symm]
  have same : B219 = Erdos23Enumeration.matrix 8 0x810473 := packedMatrix_eq 8 0x810473
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue29_219


theorem score219_14 : fusedGram30 B219 tags219_4 + 0 = (1726256447289835888874005278720) := by decide +kernel


theorem score219_15 : fastTagged31 B219 tags219_4 + 0 = (-6470655710736920199063232807680) := by decide +kernel


theorem score219_16 : taggedBlock16 B219 tags219_6 = (-679935733836226560000000000000) := by decide +kernel


theorem score219_17 : memoGram37 B219 tags219_3 + 0 = (-15820594541157377135608749043200) := by
  have symm : Symmetric B219 := by
    change ∀ a b : Fin 8, B219 a b = B219 b a
    decide +kernel
  rw [memoGram_eq37, fastTagged_eq37]
  change taggedBlock17 B219 tags219_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq17 B219 symm tags219_3 tagsOK219_3 labelsOK219_3,
    ← Erdos23Certificate89H8.coreBlock17 B219 symm]
  have same : B219 = Erdos23Enumeration.matrix 8 0x810473 := packedMatrix_eq 8 0x810473
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue37_219


theorem score219_18 : taggedBlock18 B219 tags219_6 = (-3406604810116273920000000000000) := by decide +kernel


theorem score219_19 : fastTagged43 B219 tags219_4 + 0 = (11305836482238338136851496994560) := by decide +kernel


theorem score219_20 : taggedBlock20 B219 tags219_6 = (-13666215202787347200000000000000) := by decide +kernel


theorem score219_21 : memoGram48 B219 tags219_3 + 0 = (-6783961513027072853180969836800) := by
  have symm : Symmetric B219 := by
    change ∀ a b : Fin 8, B219 a b = B219 b a
    decide +kernel
  rw [memoGram_eq48, fastTagged_eq48]
  change taggedBlock21 B219 tags219_3 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq21 B219 symm tags219_3 tagsOK219_3 labelsOK219_3,
    ← Erdos23Certificate89H8.coreBlock21 B219 symm]
  have same : B219 = Erdos23Enumeration.matrix 8 0x810473 := packedMatrix_eq 8 0x810473
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue48_219


theorem score219_22 : quadFast49 B219 tags219_2 + 0 = (-4929917587492865392633291776000) := by
  have symm : Symmetric B219 := by
    change ∀ a b : Fin 8, B219 a b = B219 b a
    decide +kernel
  rw [quadFast_eq49 B219 symm tags219_2 tagsOK219_2]
  change taggedBlock22 B219 tags219_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq22 B219 symm tags219_2 tagsOK219_2 labelsOK219_2,
    ← Erdos23Certificate89H8.coreBlock22 B219 symm]
  have same : B219 = Erdos23Enumeration.matrix 8 0x810473 := packedMatrix_eq 8 0x810473
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue49_219


theorem score219_23 : taggedBlock23 B219 tags219_6 = (-1822514203696032000000000000000) := by decide +kernel


theorem score219_24 : memoGram51 B219 tags219_2 + 0 = (2273488251059726252211853670400) := by
  have symm : Symmetric B219 := by
    change ∀ a b : Fin 8, B219 a b = B219 b a
    decide +kernel
  rw [memoGram_eq51, fastTagged_eq51]
  change taggedBlock24 B219 tags219_2 = _
  rw [Erdos23Certificate89H8.taggedBlock_eq24 B219 symm tags219_2 tagsOK219_2 labelsOK219_2,
    ← Erdos23Certificate89H8.coreBlock24 B219 symm]
  have same : B219 = Erdos23Enumeration.matrix 8 0x810473 := packedMatrix_eq 8 0x810473
  rw [same]
  exact Erdos23Certificate89H7Small.liftedValue51_219


theorem score219_25 : Erdos23Certificate89H8.block25 B219 = (8474732134463282688000000000000) := by decide +kernel


theorem score219_26 : taggedBlock26 B219 tags219_6 = (0) := by decide +kernel


theorem score219_27 : Erdos23Certificate89H8.compressedBlock27 B219 = (-9475733631383046720000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked219 : score (Erdos23Enumeration.matrix 8 0x810473) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B219 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B219 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B219 x y = Erdos23Certificate89H8Core.B219 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B219 symmetric Erdos23Certificate89H8Core.tags219_2  Erdos23Certificate89H8Core.tags219_3  Erdos23Certificate89H8Core.tags219_4  Erdos23Certificate89H8Core.tags219_6
    Erdos23Certificate89H8Core.tagsOK219_2 Erdos23Certificate89H8Core.labelsOK219_2 Erdos23Certificate89H8Core.tagsOK219_3 Erdos23Certificate89H8Core.labelsOK219_3 Erdos23Certificate89H8Core.tagsOK219_4 Erdos23Certificate89H8Core.labelsOK219_4 Erdos23Certificate89H8Core.tagsOK219_6 Erdos23Certificate89H8Core.labelsOK219_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score219_0, Erdos23Certificate89H8Core.score219_1, Erdos23Certificate89H8Core.score219_2, Erdos23Certificate89H8Core.score219_3, Erdos23Certificate89H8Core.score219_4, Erdos23Certificate89H8Core.score219_5, Erdos23Certificate89H8Core.score219_6, Erdos23Certificate89H8Core.score219_7, Erdos23Certificate89H8Core.score219_8, Erdos23Certificate89H8Core.score219_9, Erdos23Certificate89H8Core.score219_10, Erdos23Certificate89H8Core.score219_11, Erdos23Certificate89H8Core.score219_12, Erdos23Certificate89H8Core.score219_13, Erdos23Certificate89H8Core.score219_14, Erdos23Certificate89H8Core.score219_15, Erdos23Certificate89H8Core.score219_16, Erdos23Certificate89H8Core.score219_17, Erdos23Certificate89H8Core.score219_18, Erdos23Certificate89H8Core.score219_19, Erdos23Certificate89H8Core.score219_20, Erdos23Certificate89H8Core.score219_21, Erdos23Certificate89H8Core.score219_22, Erdos23Certificate89H8Core.score219_23, Erdos23Certificate89H8Core.score219_24, Erdos23Certificate89H8Core.score219_25, Erdos23Certificate89H8Core.score219_26, Erdos23Certificate89H8Core.score219_27]
  decide +kernel

end Erdos23Certificate89H8
