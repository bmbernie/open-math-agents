import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallChecked054
import Erdos23Certificate89H7SmallBundle056
import Erdos23Certificate89H7SmallBundle062
import Erdos23Certificate89H7SmallBundle042
import Erdos23Certificate89H7SmallBundle085

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models189 : Array Nat := #[269075, 400147, 1088275, 1574003, 540787, 34227]
private def witnesses189 : Array (Nat × Nat) := #[(0, 791409), (3, 328791), (4, 645723), (5, 653613), (2, 786261), (0, 792495), (2, 800667), (1, 800667)]
private theorem deletionOK189 : checkDeletionWords (h := 7) 0x4261b13 models189 witnesses189 = true := by decide +kernel

private def lowerValues29_189 : Array Int := #[1896003151224906060954646444800, -3097934317877912358790075084800, 3153308805417567592954602259200, -3783323091440452218301355328000, 2977691983540088624723505715200, -884657665771498108819840896000]

private theorem valuesOK29_189 (b : Fin models189.size) : lowerValues29_189[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models189[b.val]) := by
  fin_cases b
  · exact checked29_54.symm
  · exact checked29_56.symm
  · exact checked29_57.symm
  · exact checked29_68.symm
  · exact checked29_75.symm
  · exact checked29_85.symm

theorem liftedValue29_189 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x4261b13) = (5310400821735173246630731814400) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x4261b13 models189 witnesses189 lowerValues29_189 deletionOK189 valuesOK29_189]
  decide +kernel

private def lowerValues37_189 : Array Int := #[2280431749169613002449632854400, -119243680173731466272969280000, 7944594998958788329095532041600, -2265929026986596306837279500800, -950803440726761641975746067200, -2071924162632388478108785305600]

private theorem valuesOK37_189 (b : Fin models189.size) : lowerValues37_189[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models189[b.val]) := by
  fin_cases b
  · exact checked37_54.symm
  · exact checked37_56.symm
  · exact checked37_57.symm
  · exact checked37_68.symm
  · exact checked37_75.symm
  · exact checked37_85.symm

theorem liftedValue37_189 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x4261b13) = (15042153185737324769895549638400) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x4261b13 models189 witnesses189 lowerValues37_189 deletionOK189 valuesOK37_189]
  decide +kernel

private def lowerValues48_189 : Array Int := #[2228611807838111134411785120000, 3577811529709473056335634745600, -3985935695516903264661500236800, 8938592852385434435896984454400, -3850831514688191013265549756800, -1682682179900800688691785827200]

private theorem valuesOK48_189 (b : Fin models189.size) : lowerValues48_189[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models189[b.val]) := by
  fin_cases b
  · exact checked48_54.symm
  · exact checked48_56.symm
  · exact checked48_57.symm
  · exact checked48_68.symm
  · exact checked48_75.symm
  · exact checked48_85.symm

theorem liftedValue48_189 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x4261b13) = (3468242912148331529775853382400) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x4261b13 models189 witnesses189 lowerValues48_189 deletionOK189 valuesOK48_189]
  decide +kernel

private def lowerValues49_189 : Array Int := #[274725913642359331376823984000, 171861165905397682379228640000, 742293835671138457671717984000, 98341258819632629893602048000, 175783467529277861940862560000, 812223301269081857431842720000]

private theorem valuesOK49_189 (b : Fin models189.size) : lowerValues49_189[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models189[b.val]) := by
  fin_cases b
  · exact checked49_54.symm
  · exact checked49_56.symm
  · exact checked49_57.symm
  · exact checked49_68.symm
  · exact checked49_75.symm
  · exact checked49_85.symm

theorem liftedValue49_189 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x4261b13) = (3292248692150385609742619904000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x4261b13 models189 witnesses189 lowerValues49_189 deletionOK189 valuesOK49_189]
  decide +kernel

private def lowerValues51_189 : Array Int := #[551308971522440724753236630400, 273322207423214613661141267200, 384977958134167689127638278400, -950349798302931040669052428800, 235267269434712575200049817600, -750348322778144463937728595200]

private theorem valuesOK51_189 (b : Fin models189.size) : lowerValues51_189[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models189[b.val]) := by
  fin_cases b
  · exact checked51_54.symm
  · exact checked51_56.symm
  · exact checked51_57.symm
  · exact checked51_68.symm
  · exact checked51_75.symm
  · exact checked51_85.symm

theorem liftedValue51_189 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x4261b13) = (680465215090068512016159878400) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x4261b13 models189 witnesses189 lowerValues51_189 deletionOK189 valuesOK51_189]
  decide +kernel

end Erdos23Certificate89H7Small
