import Erdos23Certificate89H7SmallNumeric086
import Erdos23Certificate89H7SmallNumeric087
import Erdos23Certificate89H7SmallNumeric091
import Erdos23Certificate89H7SmallNumeric000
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

private theorem matrix86 : B86 = Erdos23Enumeration.matrix 7 0x105b3 := core_matrix 7 0x105b3
private theorem symmetric86 : Symmetric B86 := by
  change ∀ a b : Fin 7, B86 a b = B86 b a
  decide +kernel

private theorem footprints86_2 : checkFootprintTags B86 2 tags86_2 = true := by decide +kernel
private theorem labels86_2 : checkTagLabels models2 tags86_2 = true := by decide +kernel

private theorem footprints86_3 : checkFootprintTags B86 3 tags86_3 = true := by decide +kernel
private theorem labels86_3 : checkTagLabels models3 tags86_3 = true := by decide +kernel

theorem checked29_86 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x105b3) = (-651921960820186200393346204800) := by
  rw [← matrix86, ← score_eq29 B86 symmetric86 tags86_3 footprints86_3 labels86_3]
  exact value29_86

theorem checked37_86 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x105b3) = (1695320945780467181287047552000) := by
  rw [← matrix86, ← score_eq37 B86 symmetric86 tags86_3 footprints86_3 labels86_3]
  exact value37_86

theorem checked48_86 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x105b3) = (-585356277557445131501876851200) := by
  rw [← matrix86, ← score_eq48 B86 symmetric86 tags86_3 footprints86_3 labels86_3]
  exact value48_86

theorem checked49_86 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x105b3) = (-257065872686820662942141280000) := by
  rw [← matrix86, ← score_eq49 B86 symmetric86 tags86_2 footprints86_2 labels86_2]
  exact value49_86

theorem checked51_86 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x105b3) = (-24944303646753456864689683200) := by
  rw [← matrix86, ← score_eq51 B86 symmetric86 tags86_2 footprints86_2 labels86_2]
  exact value51_86

private theorem matrix87 : B87 = Erdos23Enumeration.matrix 7 0x405b3 := core_matrix 7 0x405b3
private theorem symmetric87 : Symmetric B87 := by
  change ∀ a b : Fin 7, B87 a b = B87 b a
  decide +kernel

private theorem footprints87_2 : checkFootprintTags B87 2 tags87_2 = true := by decide +kernel
private theorem labels87_2 : checkTagLabels models2 tags87_2 = true := by decide +kernel

private theorem footprints87_3 : checkFootprintTags B87 3 tags87_3 = true := by decide +kernel
private theorem labels87_3 : checkTagLabels models3 tags87_3 = true := by decide +kernel

theorem checked29_87 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x405b3) = (662748323418193439233140364800) := by
  rw [← matrix87, ← score_eq29 B87 symmetric87 tags87_3 footprints87_3 labels87_3]
  exact value29_87

theorem checked37_87 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x405b3) = (-300306239161885263736687104000) := by
  rw [← matrix87, ← score_eq37 B87 symmetric87 tags87_3 footprints87_3 labels87_3]
  exact value37_87

theorem checked48_87 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x405b3) = (-924363832831663068770961974400) := by
  rw [← matrix87, ← score_eq48 B87 symmetric87 tags87_3 footprints87_3 labels87_3]
  exact value48_87

theorem checked49_87 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x405b3) = (154714515873643130307952896000) := by
  rw [← matrix87, ← score_eq49 B87 symmetric87 tags87_2 footprints87_2 labels87_2]
  exact value49_87

theorem checked51_87 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x405b3) = (1028455461234256925831166374400) := by
  rw [← matrix87, ← score_eq51 B87 symmetric87 tags87_2 footprints87_2 labels87_2]
  exact value51_87

private theorem matrix91 : B91 = Erdos23Enumeration.matrix 7 0x209b3 := core_matrix 7 0x209b3
private theorem symmetric91 : Symmetric B91 := by
  change ∀ a b : Fin 7, B91 a b = B91 b a
  decide +kernel

private theorem footprints91_2 : checkFootprintTags B91 2 tags91_2 = true := by decide +kernel
private theorem labels91_2 : checkTagLabels models2 tags91_2 = true := by decide +kernel

private theorem footprints91_3 : checkFootprintTags B91 3 tags91_3 = true := by decide +kernel
private theorem labels91_3 : checkTagLabels models3 tags91_3 = true := by decide +kernel

theorem checked29_91 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x209b3) = (-3133485887338355422746500812800) := by
  rw [← matrix91, ← score_eq29 B91 symmetric91 tags91_3 footprints91_3 labels91_3]
  exact value29_91

theorem checked37_91 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x209b3) = (-7374740502620412880757501472000) := by
  rw [← matrix91, ← score_eq37 B91 symmetric91 tags91_3 footprints91_3 labels91_3]
  exact value37_91

theorem checked48_91 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x209b3) = (22637280140479531558366473600) := by
  rw [← matrix91, ← score_eq48 B91 symmetric91 tags91_3 footprints91_3 labels91_3]
  exact value48_91

theorem checked49_91 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x209b3) = (3057111944849027852019614304000) := by
  rw [← matrix91, ← score_eq49 B91 symmetric91 tags91_2 footprints91_2 labels91_2]
  exact value49_91

theorem checked51_91 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x209b3) = (-140917035180568031122226227200) := by
  rw [← matrix91, ← score_eq51 B91 symmetric91 tags91_2 footprints91_2 labels91_2]
  exact value51_91

private theorem matrix0 : B0 = Erdos23Enumeration.matrix 7 0x0 := core_matrix 7 0x0
private theorem symmetric0 : Symmetric B0 := by
  change ∀ a b : Fin 7, B0 a b = B0 b a
  decide +kernel

private theorem footprints0_2 : checkFootprintTags B0 2 tags0_2 = true := by decide +kernel
private theorem labels0_2 : checkTagLabels models2 tags0_2 = true := by decide +kernel

private theorem footprints0_3 : checkFootprintTags B0 3 tags0_3 = true := by decide +kernel
private theorem labels0_3 : checkTagLabels models3 tags0_3 = true := by decide +kernel

theorem checked29_0 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x0) = (0) := by
  rw [← matrix0, ← score_eq29 B0 symmetric0 tags0_3 footprints0_3 labels0_3]
  exact value29_0

theorem checked37_0 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x0) = (0) := by
  rw [← matrix0, ← score_eq37 B0 symmetric0 tags0_3 footprints0_3 labels0_3]
  exact value37_0

theorem checked48_0 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x0) = (5907689694480640010293929888000) := by
  rw [← matrix0, ← score_eq48 B0 symmetric0 tags0_3 footprints0_3 labels0_3]
  exact value48_0

theorem checked49_0 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x0) = (0) := by
  rw [← matrix0, ← score_eq49 B0 symmetric0 tags0_2 footprints0_2 labels0_2]
  exact value49_0

theorem checked51_0 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x0) = (0) := by
  rw [← matrix0, ← score_eq51 B0 symmetric0 tags0_2 footprints0_2 labels0_2]
  exact value51_0

end Erdos23Certificate89H7Small
