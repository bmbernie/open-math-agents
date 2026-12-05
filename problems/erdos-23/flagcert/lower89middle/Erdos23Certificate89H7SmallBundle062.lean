import Erdos23Certificate89H7SmallNumeric062
import Erdos23Certificate89H7SmallNumeric068
import Erdos23Certificate89H7SmallNumeric037
import Erdos23Certificate89H7SmallNumeric078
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

private theorem matrix62 : B62 = Erdos23Enumeration.matrix 7 0x73 := core_matrix 7 0x73
private theorem symmetric62 : Symmetric B62 := by
  change ∀ a b : Fin 7, B62 a b = B62 b a
  decide +kernel

private theorem footprints62_2 : checkFootprintTags B62 2 tags62_2 = true := by decide +kernel
private theorem labels62_2 : checkTagLabels models2 tags62_2 = true := by decide +kernel

private theorem footprints62_3 : checkFootprintTags B62 3 tags62_3 = true := by decide +kernel
private theorem labels62_3 : checkTagLabels models3 tags62_3 = true := by decide +kernel

theorem checked29_62 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x73) = (84192641439810050489632012800) := by
  rw [← matrix62, ← score_eq29 B62 symmetric62 tags62_3 footprints62_3 labels62_3]
  exact value29_62

theorem checked37_62 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x73) = (1277062702534850554695964838400) := by
  rw [← matrix62, ← score_eq37 B62 symmetric62 tags62_3 footprints62_3 labels62_3]
  exact value37_62

theorem checked48_62 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x73) = (3480161703042433980688335187200) := by
  rw [← matrix62, ← score_eq48 B62 symmetric62 tags62_3 footprints62_3 labels62_3]
  exact value48_62

theorem checked49_62 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x73) = (447311990834811615885272208000) := by
  rw [← matrix62, ← score_eq49 B62 symmetric62 tags62_2 footprints62_2 labels62_2]
  exact value49_62

theorem checked51_62 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x73) = (-110351921304740136546812918400) := by
  rw [← matrix62, ← score_eq51 B62 symmetric62 tags62_2 footprints62_2 labels62_2]
  exact value51_62

private theorem matrix68 : B68 = Erdos23Enumeration.matrix 7 0x180473 := core_matrix 7 0x180473
private theorem symmetric68 : Symmetric B68 := by
  change ∀ a b : Fin 7, B68 a b = B68 b a
  decide +kernel

private theorem footprints68_2 : checkFootprintTags B68 2 tags68_2 = true := by decide +kernel
private theorem labels68_2 : checkTagLabels models2 tags68_2 = true := by decide +kernel

private theorem footprints68_3 : checkFootprintTags B68 3 tags68_3 = true := by decide +kernel
private theorem labels68_3 : checkTagLabels models3 tags68_3 = true := by decide +kernel

theorem checked29_68 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x180473) = (-3783323091440452218301355328000) := by
  rw [← matrix68, ← score_eq29 B68 symmetric68 tags68_3 footprints68_3 labels68_3]
  exact value29_68

theorem checked37_68 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x180473) = (-2265929026986596306837279500800) := by
  rw [← matrix68, ← score_eq37 B68 symmetric68 tags68_3 footprints68_3 labels68_3]
  exact value37_68

theorem checked48_68 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x180473) = (8938592852385434435896984454400) := by
  rw [← matrix68, ← score_eq48 B68 symmetric68 tags68_3 footprints68_3 labels68_3]
  exact value48_68

theorem checked49_68 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x180473) = (98341258819632629893602048000) := by
  rw [← matrix68, ← score_eq49 B68 symmetric68 tags68_2 footprints68_2 labels68_2]
  exact value49_68

theorem checked51_68 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x180473) = (-950349798302931040669052428800) := by
  rw [← matrix68, ← score_eq51 B68 symmetric68 tags68_2 footprints68_2 labels68_2]
  exact value51_68

private theorem matrix37 : B37 = Erdos23Enumeration.matrix 7 0x182113 := core_matrix 7 0x182113
private theorem symmetric37 : Symmetric B37 := by
  change ∀ a b : Fin 7, B37 a b = B37 b a
  decide +kernel

private theorem footprints37_2 : checkFootprintTags B37 2 tags37_2 = true := by decide +kernel
private theorem labels37_2 : checkTagLabels models2 tags37_2 = true := by decide +kernel

private theorem footprints37_3 : checkFootprintTags B37 3 tags37_3 = true := by decide +kernel
private theorem labels37_3 : checkTagLabels models3 tags37_3 = true := by decide +kernel

theorem checked29_37 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x182113) = (-6153612362326451644813832256000) := by
  rw [← matrix37, ← score_eq29 B37 symmetric37 tags37_3 footprints37_3 labels37_3]
  exact value29_37

theorem checked37_37 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x182113) = (9371472889693341570346595145600) := by
  rw [← matrix37, ← score_eq37 B37 symmetric37 tags37_3 footprints37_3 labels37_3]
  exact value37_37

theorem checked48_37 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x182113) = (3544208754030225469266843811200) := by
  rw [← matrix37, ← score_eq48 B37 symmetric37 tags37_3 footprints37_3 labels37_3]
  exact value48_37

theorem checked49_37 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x182113) = (-392151588145384342460391360000) := by
  rw [← matrix37, ← score_eq49 B37 symmetric37 tags37_2 footprints37_2 labels37_2]
  exact value49_37

theorem checked51_37 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x182113) = (-1496667991511551446407604153600) := by
  rw [← matrix37, ← score_eq51 B37 symmetric37 tags37_2 footprints37_2 labels37_2]
  exact value51_37

private theorem matrix78 : B78 = Erdos23Enumeration.matrix 7 0xc873 := core_matrix 7 0xc873
private theorem symmetric78 : Symmetric B78 := by
  change ∀ a b : Fin 7, B78 a b = B78 b a
  decide +kernel

private theorem footprints78_2 : checkFootprintTags B78 2 tags78_2 = true := by decide +kernel
private theorem labels78_2 : checkTagLabels models2 tags78_2 = true := by decide +kernel

private theorem footprints78_3 : checkFootprintTags B78 3 tags78_3 = true := by decide +kernel
private theorem labels78_3 : checkTagLabels models3 tags78_3 = true := by decide +kernel

theorem checked29_78 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0xc873) = (5849462935616162095509091200) := by
  rw [← matrix78, ← score_eq29 B78 symmetric78 tags78_3 footprints78_3 labels78_3]
  exact value29_78

theorem checked37_78 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0xc873) = (-3411738987331562997729326784000) := by
  rw [← matrix78, ← score_eq37 B78 symmetric78 tags78_3 footprints78_3 labels78_3]
  exact value37_78

theorem checked48_78 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0xc873) = (-997845989171419185919476432000) := by
  rw [← matrix78, ← score_eq48 B78 symmetric78 tags78_3 footprints78_3 labels78_3]
  exact value48_78

theorem checked49_78 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0xc873) = (231990240163667285084011920000) := by
  rw [← matrix78, ← score_eq49 B78 symmetric78 tags78_2 footprints78_2 labels78_2]
  exact value49_78

theorem checked51_78 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0xc873) = (-874829059169005871168544028800) := by
  rw [← matrix78, ← score_eq51 B78 symmetric78 tags78_2 footprints78_2 labels78_2]
  exact value51_78

end Erdos23Certificate89H7Small
