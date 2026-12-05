import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallChecked047
import Erdos23Certificate89H7SmallChecked054
import Erdos23Certificate89H7SmallBundle056
import Erdos23Certificate89H7SmallBundle042
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallBundle081
import Erdos23Certificate89H7SmallBundle088

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models193 : Array Nat := #[263955, 269075, 1088275, 540787, 1065075, 1459, 1050035]
private def witnesses193 : Array (Nat × Nat) := #[(0, 693009), (4, 748623), (3, 763029), (5, 768861), (6, 769203), (0, 800667), (1, 800667), (2, 800667)]
private theorem deletionOK193 : checkDeletionWords (h := 7) 0x1109b13 models193 witnesses193 = true := by decide +kernel

private def lowerValues29_193 : Array Int := #[325178718279523299371892096000, 1896003151224906060954646444800, 3153308805417567592954602259200, 2977691983540088624723505715200, 530868683900033734155571440000, -118342753093386193776425683200, 2752550364671477986672073001600]

private theorem valuesOK29_193 (b : Fin models193.size) : lowerValues29_193[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models193[b.val]) := by
  fin_cases b
  · exact checked29_47.symm
  · exact checked29_54.symm
  · exact checked29_57.symm
  · exact checked29_75.symm
  · exact checked29_76.symm
  · exact checked29_84.symm
  · exact checked29_88.symm

theorem liftedValue29_193 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x1109b13) = (11842437672219734404427757369600) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x1109b13 models193 witnesses193 lowerValues29_193 deletionOK193 valuesOK29_193]
  decide +kernel

private def lowerValues37_193 : Array Int := #[-4220897224597142739457158489600, 2280431749169613002449632854400, 7944594998958788329095532041600, -950803440726761641975746067200, 4038824825622597323779935638400, -4290111811119011337301835347200, 5048605079520700636377668275200]

private theorem valuesOK37_193 (b : Fin models193.size) : lowerValues37_193[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models193[b.val]) := by
  fin_cases b
  · exact checked37_47.symm
  · exact checked37_54.symm
  · exact checked37_57.symm
  · exact checked37_75.symm
  · exact checked37_76.symm
  · exact checked37_84.symm
  · exact checked37_88.symm

theorem liftedValue37_193 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x1109b13) = (5629746952231640833510870416000) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x1109b13 models193 witnesses193 lowerValues37_193 deletionOK193 valuesOK37_193]
  decide +kernel

private def lowerValues48_193 : Array Int := #[2011281538740326196841109289600, 2228611807838111134411785120000, -3985935695516903264661500236800, -3850831514688191013265549756800, 2601126433509461384090614512000, -98316111050967740498205792000, -3296047469591656659992888160000]

private theorem valuesOK48_193 (b : Fin models193.size) : lowerValues48_193[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models193[b.val]) := by
  fin_cases b
  · exact checked48_47.symm
  · exact checked48_54.symm
  · exact checked48_57.symm
  · exact checked48_75.symm
  · exact checked48_76.symm
  · exact checked48_84.symm
  · exact checked48_88.symm

theorem liftedValue48_193 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x1109b13) = (-2378829472019493766233525734400) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x1109b13 models193 witnesses193 lowerValues48_193 deletionOK193 valuesOK48_193]
  decide +kernel

private def lowerValues49_193 : Array Int := #[304404569030087604391176864000, 274725913642359331376823984000, 742293835671138457671717984000, 175783467529277861940862560000, 375396343520873036489476272000, -707171892656719801968751248000, 327299100086031205648635504000]

private theorem valuesOK49_193 (b : Fin models193.size) : lowerValues49_193[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models193[b.val]) := by
  fin_cases b
  · exact checked49_47.symm
  · exact checked49_54.symm
  · exact checked49_57.symm
  · exact checked49_75.symm
  · exact checked49_76.symm
  · exact checked49_84.symm
  · exact checked49_88.symm

theorem liftedValue49_193 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x1109b13) = (1797135905853135299941118784000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x1109b13 models193 witnesses193 lowerValues49_193 deletionOK193 valuesOK49_193]
  decide +kernel

private def lowerValues51_193 : Array Int := #[333246150434043309953282284800, 551308971522440724753236630400, 384977958134167689127638278400, 235267269434712575200049817600, -495000131081337710463018384000, 596727571722585114333709756800, 423253752293611051388738870400]

private theorem valuesOK51_193 (b : Fin models193.size) : lowerValues51_193[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models193[b.val]) := by
  fin_cases b
  · exact checked51_47.symm
  · exact checked51_54.symm
  · exact checked51_57.symm
  · exact checked51_75.symm
  · exact checked51_76.symm
  · exact checked51_84.symm
  · exact checked51_88.symm

theorem liftedValue51_193 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x1109b13) = (2363027692894266064246919539200) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x1109b13 models193 witnesses193 lowerValues51_193 deletionOK193 valuesOK51_193]
  decide +kernel

end Erdos23Certificate89H7Small
