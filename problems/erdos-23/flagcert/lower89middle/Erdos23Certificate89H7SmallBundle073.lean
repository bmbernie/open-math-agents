import Erdos23Certificate89H7SmallNumeric073
import Erdos23Certificate89H7SmallNumeric074
import Erdos23Certificate89H7SmallNumeric008
import Erdos23Certificate89H7SmallNumeric034
import Erdos23Certificate89H7SmallProof29
import Erdos23Certificate89H7SmallProof37
import Erdos23Certificate89H7SmallProof48
import Erdos23Certificate89H7SmallProof49
import Erdos23Certificate89H7SmallProof51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration
open Erdos23Certificate89H8Core

private theorem matrix73 : B73 = Erdos23Enumeration.matrix 7 0x82073 := core_matrix 7 0x82073
private theorem symmetric73 : Symmetric B73 := by
  change ∀ a b : Fin 7, B73 a b = B73 b a
  decide +kernel

private theorem footprints73_2 : checkFootprintTags B73 2 tags73_2 = true := by decide +kernel
private theorem labels73_2 : checkTagLabels models2 tags73_2 = true := by decide +kernel

private theorem footprints73_3 : checkFootprintTags B73 3 tags73_3 = true := by decide +kernel
private theorem labels73_3 : checkTagLabels models3 tags73_3 = true := by decide +kernel

theorem checked29_73 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x82073) = (-2274610773260036066109011049600) := by
  rw [← matrix73, ← score_eq29 B73 symmetric73 tags73_3 footprints73_3 labels73_3]
  exact value29_73

theorem checked37_73 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x82073) = (490032198314168576463301766400) := by
  rw [← matrix73, ← score_eq37 B73 symmetric73 tags73_3 footprints73_3 labels73_3]
  exact value37_73

theorem checked48_73 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x82073) = (761998575256432488408503731200) := by
  rw [← matrix73, ← score_eq48 B73 symmetric73 tags73_3 footprints73_3 labels73_3]
  exact value48_73

theorem checked49_73 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x82073) = (-997423992502159615780353120000) := by
  rw [← matrix73, ← score_eq49 B73 symmetric73 tags73_2 footprints73_2 labels73_2]
  exact value49_73

theorem checked51_73 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x82073) = (409239919838390372322691161600) := by
  rw [← matrix73, ← score_eq51 B73 symmetric73 tags73_2 footprints73_2 labels73_2]
  exact value51_73

private theorem matrix74 : B74 = Erdos23Enumeration.matrix 7 0x4073 := core_matrix 7 0x4073
private theorem symmetric74 : Symmetric B74 := by
  change ∀ a b : Fin 7, B74 a b = B74 b a
  decide +kernel

private theorem footprints74_2 : checkFootprintTags B74 2 tags74_2 = true := by decide +kernel
private theorem labels74_2 : checkTagLabels models2 tags74_2 = true := by decide +kernel

private theorem footprints74_3 : checkFootprintTags B74 3 tags74_3 = true := by decide +kernel
private theorem labels74_3 : checkTagLabels models3 tags74_3 = true := by decide +kernel

theorem checked29_74 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x4073) = (81469256508927805599428054400) := by
  rw [← matrix74, ← score_eq29 B74 symmetric74 tags74_3 footprints74_3 labels74_3]
  exact value29_74

theorem checked37_74 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x4073) = (-2069152568151576973437461443200) := by
  rw [← matrix74, ← score_eq37 B74 symmetric74 tags74_3 footprints74_3 labels74_3]
  exact value37_74

theorem checked48_74 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x4073) = (-341529167579325975724980489600) := by
  rw [← matrix74, ← score_eq48 B74 symmetric74 tags74_3 footprints74_3 labels74_3]
  exact value48_74

theorem checked49_74 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x4073) = (469970777908572297703814160000) := by
  rw [← matrix74, ← score_eq49 B74 symmetric74 tags74_2 footprints74_2 labels74_2]
  exact value49_74

theorem checked51_74 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x4073) = (-276385858291072412224441545600) := by
  rw [← matrix74, ← score_eq51 B74 symmetric74 tags74_2 footprints74_2 labels74_2]
  exact value51_74

private theorem matrix8 : B8 = Erdos23Enumeration.matrix 7 0x10461 := core_matrix 7 0x10461
private theorem symmetric8 : Symmetric B8 := by
  change ∀ a b : Fin 7, B8 a b = B8 b a
  decide +kernel

private theorem footprints8_2 : checkFootprintTags B8 2 tags8_2 = true := by decide +kernel
private theorem labels8_2 : checkTagLabels models2 tags8_2 = true := by decide +kernel

private theorem footprints8_3 : checkFootprintTags B8 3 tags8_3 = true := by decide +kernel
private theorem labels8_3 : checkTagLabels models3 tags8_3 = true := by decide +kernel

theorem checked29_8 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x10461) = (582299853992409043255784342400) := by
  rw [← matrix8, ← score_eq29 B8 symmetric8 tags8_3 footprints8_3 labels8_3]
  exact value29_8

theorem checked37_8 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x10461) = (-316473811093875333032785728000) := by
  rw [← matrix8, ← score_eq37 B8 symmetric8 tags8_3 footprints8_3 labels8_3]
  exact value37_8

theorem checked48_8 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x10461) = (-1786849162559231282324639164800) := by
  rw [← matrix8, ← score_eq48 B8 symmetric8 tags8_3 footprints8_3 labels8_3]
  exact value48_8

theorem checked49_8 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x10461) = (-1160407429430324955094519920000) := by
  rw [← matrix8, ← score_eq49 B8 symmetric8 tags8_2 footprints8_2 labels8_2]
  exact value49_8

theorem checked51_8 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x10461) = (481017585317646282192459849600) := by
  rw [← matrix8, ← score_eq51 B8 symmetric8 tags8_2 footprints8_2 labels8_2]
  exact value51_8

private theorem matrix34 : B34 = Erdos23Enumeration.matrix 7 0x113 := core_matrix 7 0x113
private theorem symmetric34 : Symmetric B34 := by
  change ∀ a b : Fin 7, B34 a b = B34 b a
  decide +kernel

private theorem footprints34_2 : checkFootprintTags B34 2 tags34_2 = true := by decide +kernel
private theorem labels34_2 : checkTagLabels models2 tags34_2 = true := by decide +kernel

private theorem footprints34_3 : checkFootprintTags B34 3 tags34_3 = true := by decide +kernel
private theorem labels34_3 : checkTagLabels models3 tags34_3 = true := by decide +kernel

theorem checked29_34 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x113) = (-549377871611792701209301785600) := by
  rw [← matrix34, ← score_eq29 B34 symmetric34 tags34_3 footprints34_3 labels34_3]
  exact value29_34

theorem checked37_34 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x113) = (-1113783469065278413234571692800) := by
  rw [← matrix34, ← score_eq37 B34 symmetric34 tags34_3 footprints34_3 labels34_3]
  exact value37_34

theorem checked48_34 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x113) = (1843202616262612537009889011200) := by
  rw [← matrix34, ← score_eq48 B34 symmetric34 tags34_3 footprints34_3 labels34_3]
  exact value48_34

theorem checked49_34 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x113) = (938450847811345864665959520000) := by
  rw [← matrix34, ← score_eq49 B34 symmetric34 tags34_2 footprints34_2 labels34_2]
  exact value49_34

theorem checked51_34 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x113) = (-356677631403199516815149606400) := by
  rw [← matrix34, ← score_eq51 B34 symmetric34 tags34_2 footprints34_2 labels34_2]
  exact value51_34

end Erdos23Certificate89H7Small
