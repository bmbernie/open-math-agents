import Erdos23Certificate89H7SmallNumeric001
import Erdos23Certificate89H7SmallNumeric002
import Erdos23Certificate89H7SmallNumeric003
import Erdos23Certificate89H7SmallNumeric004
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

private theorem matrix1 : B1 = Erdos23Enumeration.matrix 7 0x1 := core_matrix 7 0x1
private theorem symmetric1 : Symmetric B1 := by
  change ∀ a b : Fin 7, B1 a b = B1 b a
  decide +kernel

private theorem footprints1_2 : checkFootprintTags B1 2 tags1_2 = true := by decide +kernel
private theorem labels1_2 : checkTagLabels models2 tags1_2 = true := by decide +kernel

private theorem footprints1_3 : checkFootprintTags B1 3 tags1_3 = true := by decide +kernel
private theorem labels1_3 : checkTagLabels models3 tags1_3 = true := by decide +kernel

theorem checked29_1 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x1) = (0) := by
  rw [← matrix1, ← score_eq29 B1 symmetric1 tags1_3 footprints1_3 labels1_3]
  exact value29_1

theorem checked37_1 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x1) = (6330123542866148009021822400000) := by
  rw [← matrix1, ← score_eq37 B1 symmetric1 tags1_3 footprints1_3 labels1_3]
  exact value37_1

theorem checked48_1 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x1) = (-2618986340506007065035191904000) := by
  rw [← matrix1, ← score_eq48 B1 symmetric1 tags1_3 footprints1_3 labels1_3]
  exact value48_1

theorem checked49_1 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x1) = (126842989684624732449342720000) := by
  rw [← matrix1, ← score_eq49 B1 symmetric1 tags1_2 footprints1_2 labels1_2]
  exact value49_1

theorem checked51_1 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x1) = (0) := by
  rw [← matrix1, ← score_eq51 B1 symmetric1 tags1_2 footprints1_2 labels1_2]
  exact value51_1

private theorem matrix2 : B2 = Erdos23Enumeration.matrix 7 0x21 := core_matrix 7 0x21
private theorem symmetric2 : Symmetric B2 := by
  change ∀ a b : Fin 7, B2 a b = B2 b a
  decide +kernel

private theorem footprints2_2 : checkFootprintTags B2 2 tags2_2 = true := by decide +kernel
private theorem labels2_2 : checkTagLabels models2 tags2_2 = true := by decide +kernel

private theorem footprints2_3 : checkFootprintTags B2 3 tags2_3 = true := by decide +kernel
private theorem labels2_3 : checkTagLabels models3 tags2_3 = true := by decide +kernel

theorem checked29_2 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x21) = (0) := by
  rw [← matrix2, ← score_eq29 B2 symmetric2 tags2_3 footprints2_3 labels2_3]
  exact value29_2

theorem checked37_2 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x21) = (4268584491777948913582538419200) := by
  rw [← matrix2, ← score_eq37 B2 symmetric2 tags2_3 footprints2_3 labels2_3]
  exact value37_2

theorem checked48_2 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x21) = (1699247744316828919163762380800) := by
  rw [← matrix2, ← score_eq48 B2 symmetric2 tags2_3 footprints2_3 labels2_3]
  exact value48_2

theorem checked49_2 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x21) = (-304423175243099357878422528000) := by
  rw [← matrix2, ← score_eq49 B2 symmetric2 tags2_2 footprints2_2 labels2_2]
  exact value49_2

theorem checked51_2 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x21) = (0) := by
  rw [← matrix2, ← score_eq51 B2 symmetric2 tags2_2 footprints2_2 labels2_2]
  exact value51_2

private theorem matrix3 : B3 = Erdos23Enumeration.matrix 7 0x4021 := core_matrix 7 0x4021
private theorem symmetric3 : Symmetric B3 := by
  change ∀ a b : Fin 7, B3 a b = B3 b a
  decide +kernel

private theorem footprints3_2 : checkFootprintTags B3 2 tags3_2 = true := by decide +kernel
private theorem labels3_2 : checkTagLabels models2 tags3_2 = true := by decide +kernel

private theorem footprints3_3 : checkFootprintTags B3 3 tags3_3 = true := by decide +kernel
private theorem labels3_3 : checkTagLabels models3 tags3_3 = true := by decide +kernel

theorem checked29_3 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x4021) = (0) := by
  rw [← matrix3, ← score_eq29 B3 symmetric3 tags3_3 footprints3_3 labels3_3]
  exact value29_3

theorem checked37_3 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x4021) = (6749834519605961861321020761600) := by
  rw [← matrix3, ← score_eq37 B3 symmetric3 tags3_3 footprints3_3 labels3_3]
  exact value37_3

theorem checked48_3 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x4021) = (-1766846204979917341709047449600) := by
  rw [← matrix3, ← score_eq48 B3 symmetric3 tags3_3 footprints3_3 labels3_3]
  exact value48_3

theorem checked49_3 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x4021) = (-1293798494783172270983295744000) := by
  rw [← matrix3, ← score_eq49 B3 symmetric3 tags3_2 footprints3_2 labels3_2]
  exact value49_3

theorem checked51_3 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x4021) = (0) := by
  rw [← matrix3, ← score_eq51 B3 symmetric3 tags3_2 footprints3_2 labels3_2]
  exact value51_3

private theorem matrix4 : B4 = Erdos23Enumeration.matrix 7 0xc021 := core_matrix 7 0xc021
private theorem symmetric4 : Symmetric B4 := by
  change ∀ a b : Fin 7, B4 a b = B4 b a
  decide +kernel

private theorem footprints4_2 : checkFootprintTags B4 2 tags4_2 = true := by decide +kernel
private theorem labels4_2 : checkTagLabels models2 tags4_2 = true := by decide +kernel

private theorem footprints4_3 : checkFootprintTags B4 3 tags4_3 = true := by decide +kernel
private theorem labels4_3 : checkTagLabels models3 tags4_3 = true := by decide +kernel

theorem checked29_4 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0xc021) = (0) := by
  rw [← matrix4, ← score_eq29 B4 symmetric4 tags4_3 footprints4_3 labels4_3]
  exact value29_4

theorem checked37_4 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0xc021) = (-1569704734393080714423161798400) := by
  rw [← matrix4, ← score_eq37 B4 symmetric4 tags4_3 footprints4_3 labels4_3]
  exact value37_4

theorem checked48_4 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0xc021) = (-741595459010136116751900057600) := by
  rw [← matrix4, ← score_eq48 B4 symmetric4 tags4_3 footprints4_3 labels4_3]
  exact value48_4

theorem checked49_4 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0xc021) = (-1237908422512540719703224000000) := by
  rw [← matrix4, ← score_eq49 B4 symmetric4 tags4_2 footprints4_2 labels4_2]
  exact value49_4

theorem checked51_4 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0xc021) = (42217599113047761019129497600) := by
  rw [← matrix4, ← score_eq51 B4 symmetric4 tags4_2 footprints4_2 labels4_2]
  exact value51_4

end Erdos23Certificate89H7Small
