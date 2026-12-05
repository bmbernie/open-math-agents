import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle042
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallChecked039
import Erdos23Certificate89H7SmallChecked041
import Erdos23Certificate89H7SmallChecked044
import Erdos23Certificate89H7SmallChecked046
import Erdos23Certificate89H7SmallChecked047
import Erdos23Certificate89H7SmallChecked048

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models106 : Array Nat := #[133259, 528523, 57619, 418067, 1811, 67347, 263955, 1050387]
private def witnesses106 : Array (Nat × Nat) := #[(4, 709599), (7, 712335), (1, 758235), (0, 575703), (6, 584577), (5, 580419), (2, 800667), (3, 800667)]
private theorem deletionOK106 : checkDeletionWords (h := 7) 0x266113 models106 witnesses106 = true := by decide +kernel

private def lowerValues29_106 : Array Int := #[-633518642184641007832408694400, -654141045511679354704528992000, 32822017233349535996382547200, -1874310018779445781728658464000, 354234988131729372353972563200, 25712583628479413679588960000, 325178718279523299371892096000, 582294787049009174106134044800]

private theorem valuesOK29_106 (b : Fin models106.size) : lowerValues29_106[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models106[b.val]) := by
  fin_cases b
  · exact checked29_26.symm
  · exact checked29_29.symm
  · exact checked29_39.symm
  · exact checked29_41.symm
  · exact checked29_44.symm
  · exact checked29_46.symm
  · exact checked29_47.symm
  · exact checked29_48.symm

theorem liftedValue29_106 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x266113) = (-1841726612153675348757625939200) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x266113 models106 witnesses106 lowerValues29_106 deletionOK106 valuesOK29_106]
  decide +kernel

private def lowerValues37_106 : Array Int := #[1922743349755618590486394416000, 1580449274097620061166790774400, -3505036158126151133362786339200, -1836535505746707289983439411200, 4900955635690986876448720953600, 3561814673124411597657324422400, -4220897224597142739457158489600, -669285467868656232585539856000]

private theorem valuesOK37_106 (b : Fin models106.size) : lowerValues37_106[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models106[b.val]) := by
  fin_cases b
  · exact checked37_26.symm
  · exact checked37_29.symm
  · exact checked37_39.symm
  · exact checked37_41.symm
  · exact checked37_44.symm
  · exact checked37_46.symm
  · exact checked37_47.symm
  · exact checked37_48.symm

theorem liftedValue37_106 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x266113) = (1734208576329979730370306470400) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x266113 models106 witnesses106 lowerValues37_106 deletionOK106 valuesOK37_106]
  decide +kernel

private def lowerValues48_106 : Array Int := #[-619262838271701873187143004800, 1392456492246659127518473689600, -1976797969004402916669677318400, -3150697587703165960655077344000, -787188880721609326021022438400, 1396860221739739043392680220800, 2011281538740326196841109289600, 365251955056177348555166601600]

private theorem valuesOK48_106 (b : Fin models106.size) : lowerValues48_106[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models106[b.val]) := by
  fin_cases b
  · exact checked48_26.symm
  · exact checked48_29.symm
  · exact checked48_39.symm
  · exact checked48_41.symm
  · exact checked48_44.symm
  · exact checked48_46.symm
  · exact checked48_47.symm
  · exact checked48_48.symm

theorem liftedValue48_106 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x266113) = (-1368097067917978360225490304000) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x266113 models106 witnesses106 lowerValues48_106 deletionOK106 valuesOK48_106]
  decide +kernel

private def lowerValues49_106 : Array Int := #[-473149535352928492954962528000, 3790740125291144107742352000, -864901873441944886572885168000, -130712029925753343192779808000, 648093231678346454432401200000, 713825670052156370924099808000, 304404569030087604391176864000, 503286694411793857594389360000]

private theorem valuesOK49_106 (b : Fin models106.size) : lowerValues49_106[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models106[b.val]) := by
  fin_cases b
  · exact checked49_26.symm
  · exact checked49_29.symm
  · exact checked49_39.symm
  · exact checked49_41.symm
  · exact checked49_44.symm
  · exact checked49_46.symm
  · exact checked49_47.symm
  · exact checked49_48.symm

theorem liftedValue49_106 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x266113) = (704637466577048708729182080000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x266113 models106 witnesses106 lowerValues49_106 deletionOK106 valuesOK49_106]
  decide +kernel

private def lowerValues51_106 : Array Int := #[859080912908330165855172940800, 125093571170958986558433609600, -593166541004287533644586825600, -293724660036963912395546476800, -374476044699813436126313212800, 211507817750897078867604825600, 333246150434043309953282284800, -540509981686145711803941840000]

private theorem valuesOK51_106 (b : Fin models106.size) : lowerValues51_106[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models106[b.val]) := by
  fin_cases b
  · exact checked51_26.symm
  · exact checked51_29.symm
  · exact checked51_39.symm
  · exact checked51_41.symm
  · exact checked51_44.symm
  · exact checked51_46.symm
  · exact checked51_47.symm
  · exact checked51_48.symm

theorem liftedValue51_106 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x266113) = (-272948775162981052735894694400) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x266113 models106 witnesses106 lowerValues51_106 deletionOK106 valuesOK51_106]
  decide +kernel

end Erdos23Certificate89H7Small
