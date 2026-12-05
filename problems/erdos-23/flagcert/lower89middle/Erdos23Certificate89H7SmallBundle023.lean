import Erdos23Certificate89H7SmallNumeric023
import Erdos23Certificate89H7SmallNumeric050
import Erdos23Certificate89H7SmallNumeric067
import Erdos23Certificate89H7SmallNumeric070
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

private theorem matrix23 : B23 = Erdos23Enumeration.matrix 7 0x10084b := core_matrix 7 0x10084b
private theorem symmetric23 : Symmetric B23 := by
  change ∀ a b : Fin 7, B23 a b = B23 b a
  decide +kernel

private theorem footprints23_2 : checkFootprintTags B23 2 tags23_2 = true := by decide +kernel
private theorem labels23_2 : checkTagLabels models2 tags23_2 = true := by decide +kernel

private theorem footprints23_3 : checkFootprintTags B23 3 tags23_3 = true := by decide +kernel
private theorem labels23_3 : checkTagLabels models3 tags23_3 = true := by decide +kernel

theorem checked29_23 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x10084b) = (614424346780339930730923843200) := by
  rw [← matrix23, ← score_eq29 B23 symmetric23 tags23_3 footprints23_3 labels23_3]
  exact value29_23

theorem checked37_23 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x10084b) = (4298072538106325925331469884800) := by
  rw [← matrix23, ← score_eq37 B23 symmetric23 tags23_3 footprints23_3 labels23_3]
  exact value37_23

theorem checked48_23 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x10084b) = (-612882173850858915884289763200) := by
  rw [← matrix23, ← score_eq48 B23 symmetric23 tags23_3 footprints23_3 labels23_3]
  exact value48_23

theorem checked49_23 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x10084b) = (1561708943983772788603180320000) := by
  rw [← matrix23, ← score_eq49 B23 symmetric23 tags23_2 footprints23_2 labels23_2]
  exact value49_23

theorem checked51_23 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x10084b) = (-658958954559633121302681696000) := by
  rw [← matrix23, ← score_eq51 B23 symmetric23 tags23_2 footprints23_2 labels23_2]
  exact value51_23

private theorem matrix50 : B50 = Erdos23Enumeration.matrix 7 0x1b13 := core_matrix 7 0x1b13
private theorem symmetric50 : Symmetric B50 := by
  change ∀ a b : Fin 7, B50 a b = B50 b a
  decide +kernel

private theorem footprints50_2 : checkFootprintTags B50 2 tags50_2 = true := by decide +kernel
private theorem labels50_2 : checkTagLabels models2 tags50_2 = true := by decide +kernel

private theorem footprints50_3 : checkFootprintTags B50 3 tags50_3 = true := by decide +kernel
private theorem labels50_3 : checkTagLabels models3 tags50_3 = true := by decide +kernel

theorem checked29_50 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x1b13) = (500676877157019962562043372800) := by
  rw [← matrix50, ← score_eq29 B50 symmetric50 tags50_3 footprints50_3 labels50_3]
  exact value29_50

theorem checked37_50 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x1b13) = (7295488224418930948961973177600) := by
  rw [← matrix50, ← score_eq37 B50 symmetric50 tags50_3 footprints50_3 labels50_3]
  exact value37_50

theorem checked48_50 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x1b13) = (994841975989667199424832524800) := by
  rw [← matrix50, ← score_eq48 B50 symmetric50 tags50_3 footprints50_3 labels50_3]
  exact value48_50

theorem checked49_50 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x1b13) = (-162091121590358179904716416000) := by
  rw [← matrix50, ← score_eq49 B50 symmetric50 tags50_2 footprints50_2 labels50_2]
  exact value49_50

theorem checked51_50 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x1b13) = (-46816170414889254888464524800) := by
  rw [← matrix50, ← score_eq51 B50 symmetric50 tags50_2 footprints50_2 labels50_2]
  exact value51_50

private theorem matrix67 : B67 = Erdos23Enumeration.matrix 7 0x80473 := core_matrix 7 0x80473
private theorem symmetric67 : Symmetric B67 := by
  change ∀ a b : Fin 7, B67 a b = B67 b a
  decide +kernel

private theorem footprints67_2 : checkFootprintTags B67 2 tags67_2 = true := by decide +kernel
private theorem labels67_2 : checkTagLabels models2 tags67_2 = true := by decide +kernel

private theorem footprints67_3 : checkFootprintTags B67 3 tags67_3 = true := by decide +kernel
private theorem labels67_3 : checkTagLabels models3 tags67_3 = true := by decide +kernel

theorem checked29_67 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x80473) = (-2713029819108330554182150416000) := by
  rw [← matrix67, ← score_eq29 B67 symmetric67 tags67_3 footprints67_3 labels67_3]
  exact value29_67

theorem checked37_67 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x80473) = (-1851786567192021352597125590400) := by
  rw [← matrix67, ← score_eq37 B67 symmetric67 tags67_3 footprints67_3 labels67_3]
  exact value37_67

theorem checked48_67 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x80473) = (-135263918076422351983604745600) := by
  rw [← matrix67, ← score_eq48 B67 symmetric67 tags67_3 footprints67_3 labels67_3]
  exact value48_67

theorem checked49_67 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x80473) = (-215016694147189821938036832000) := by
  rw [← matrix67, ← score_eq49 B67 symmetric67 tags67_2 footprints67_2 labels67_2]
  exact value49_67

theorem checked51_67 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x80473) = (-607094711863225889569686604800) := by
  rw [← matrix67, ← score_eq51 B67 symmetric67 tags67_2 footprints67_2 labels67_2]
  exact value51_67

private theorem matrix70 : B70 = Erdos23Enumeration.matrix 7 0x20873 := core_matrix 7 0x20873
private theorem symmetric70 : Symmetric B70 := by
  change ∀ a b : Fin 7, B70 a b = B70 b a
  decide +kernel

private theorem footprints70_2 : checkFootprintTags B70 2 tags70_2 = true := by decide +kernel
private theorem labels70_2 : checkTagLabels models2 tags70_2 = true := by decide +kernel

private theorem footprints70_3 : checkFootprintTags B70 3 tags70_3 = true := by decide +kernel
private theorem labels70_3 : checkTagLabels models3 tags70_3 = true := by decide +kernel

theorem checked29_70 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x20873) = (224739718834462331380567948800) := by
  rw [← matrix70, ← score_eq29 B70 symmetric70 tags70_3 footprints70_3 labels70_3]
  exact value29_70

theorem checked37_70 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x20873) = (2581839086601794969411045337600) := by
  rw [← matrix70, ← score_eq37 B70 symmetric70 tags70_3 footprints70_3 labels70_3]
  exact value37_70

theorem checked48_70 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x20873) = (1384438679948184314801033702400) := by
  rw [← matrix70, ← score_eq48 B70 symmetric70 tags70_3 footprints70_3 labels70_3]
  exact value48_70

theorem checked49_70 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x20873) = (-335937626577089987388179472000) := by
  rw [← matrix70, ← score_eq49 B70 symmetric70 tags70_2 footprints70_2 labels70_2]
  exact value49_70

theorem checked51_70 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x20873) = (1018507588083758596922774121600) := by
  rw [← matrix70, ← score_eq51 B70 symmetric70 tags70_2 footprints70_2 labels70_2]
  exact value51_70

end Erdos23Certificate89H7Small
