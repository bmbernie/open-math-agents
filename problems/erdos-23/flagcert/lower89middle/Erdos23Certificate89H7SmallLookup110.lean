import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallChecked039
import Erdos23Certificate89H7SmallChecked041
import Erdos23Certificate89H7SmallChecked046
import Erdos23Certificate89H7SmallChecked048
import Erdos23Certificate89H7SmallChecked049
import Erdos23Certificate89H7SmallChecked051
import Erdos23Certificate89H7SmallChecked054
import Erdos23Certificate89H7SmallChecked071

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models110 : Array Nat := #[57619, 418067, 67347, 1050387, 1115923, 39699, 269075, 526451]
private def witnesses110 : Array (Nat × Nat) := #[(2, 713673), (4, 716367), (3, 434835), (7, 496911), (6, 574905), (5, 579231), (0, 800667), (1, 800667)]
private theorem deletionOK110 : checkDeletionWords (h := 7) 0x8266113 models110 witnesses110 = true := by decide +kernel

private def lowerValues29_110 : Array Int := #[32822017233349535996382547200, -1874310018779445781728658464000, 25712583628479413679588960000, 582294787049009174106134044800, 682506673156217943157978022400, 699491875204907883050974560000, 1896003151224906060954646444800, 895355648268914974026892406400]

private theorem valuesOK29_110 (b : Fin models110.size) : lowerValues29_110[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models110[b.val]) := by
  fin_cases b
  · exact checked29_39.symm
  · exact checked29_41.symm
  · exact checked29_46.symm
  · exact checked29_48.symm
  · exact checked29_49.symm
  · exact checked29_51.symm
  · exact checked29_54.symm
  · exact checked29_71.symm

theorem liftedValue29_110 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x8266113) = (2939876716986339203243938521600) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x8266113 models110 witnesses110 lowerValues29_110 deletionOK110 valuesOK29_110]
  decide +kernel

private def lowerValues37_110 : Array Int := #[-3505036158126151133362786339200, -1836535505746707289983439411200, 3561814673124411597657324422400, -669285467868656232585539856000, 7543656989636623095524107824000, -1111083929317249292894754988800, 2280431749169613002449632854400, -1312475001981582142722678105600]

private theorem valuesOK37_110 (b : Fin models110.size) : lowerValues37_110[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models110[b.val]) := by
  fin_cases b
  · exact checked37_39.symm
  · exact checked37_41.symm
  · exact checked37_46.symm
  · exact checked37_48.symm
  · exact checked37_49.symm
  · exact checked37_51.symm
  · exact checked37_54.symm
  · exact checked37_71.symm

theorem liftedValue37_110 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x8266113) = (4951487348890301604081866400000) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x8266113 models110 witnesses110 lowerValues37_110 deletionOK110 valuesOK37_110]
  decide +kernel

private def lowerValues48_110 : Array Int := #[-1976797969004402916669677318400, -3150697587703165960655077344000, 1396860221739739043392680220800, 365251955056177348555166601600, 246772469647638797528259686400, 1137207957409222351258488960000, 2228611807838111134411785120000, -553719748353381615767264025600]

private theorem valuesOK48_110 (b : Fin models110.size) : lowerValues48_110[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models110[b.val]) := by
  fin_cases b
  · exact checked48_39.symm
  · exact checked48_41.symm
  · exact checked48_46.symm
  · exact checked48_48.symm
  · exact checked48_49.symm
  · exact checked48_51.symm
  · exact checked48_54.symm
  · exact checked48_71.symm

theorem liftedValue48_110 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x8266113) = (-306510893370061817945638099200) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x8266113 models110 witnesses110 lowerValues48_110 deletionOK110 valuesOK48_110]
  decide +kernel

private def lowerValues49_110 : Array Int := #[-864901873441944886572885168000, -130712029925753343192779808000, 713825670052156370924099808000, 503286694411793857594389360000, 391365550227252111658386624000, 713365545788675549243291664000, 274725913642359331376823984000, 353593448509019607439445664000]

private theorem valuesOK49_110 (b : Fin models110.size) : lowerValues49_110[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models110[b.val]) := by
  fin_cases b
  · exact checked49_39.symm
  · exact checked49_41.symm
  · exact checked49_46.symm
  · exact checked49_48.symm
  · exact checked49_49.symm
  · exact checked49_51.symm
  · exact checked49_54.symm
  · exact checked49_71.symm

theorem liftedValue49_110 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x8266113) = (1954548919263558598470772128000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x8266113 models110 witnesses110 lowerValues49_110 deletionOK110 valuesOK49_110]
  decide +kernel

private def lowerValues51_110 : Array Int := #[-593166541004287533644586825600, -293724660036963912395546476800, 211507817750897078867604825600, -540509981686145711803941840000, -411630721048957355587888646400, 386808441409773653673294460800, 551308971522440724753236630400, 265751188234251636228535238400]

private theorem valuesOK51_110 (b : Fin models110.size) : lowerValues51_110[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models110[b.val]) := by
  fin_cases b
  · exact checked51_39.symm
  · exact checked51_41.symm
  · exact checked51_46.symm
  · exact checked51_48.symm
  · exact checked51_49.symm
  · exact checked51_51.symm
  · exact checked51_54.symm
  · exact checked51_71.symm

theorem liftedValue51_110 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x8266113) = (-423655484858991419909292633600) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x8266113 models110 witnesses110 lowerValues51_110 deletionOK110 valuesOK51_110]
  decide +kernel

end Erdos23Certificate89H7Small
