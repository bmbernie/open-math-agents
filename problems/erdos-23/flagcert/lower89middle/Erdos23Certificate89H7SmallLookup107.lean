import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle043
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallChecked039
import Erdos23Certificate89H7SmallChecked041
import Erdos23Certificate89H7SmallChecked047

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models107 : Array Nat := #[133195, 4235, 57619, 418067, 34579, 263955]
private def witnesses107 : Array (Nat × Nat) := #[(5, 111315), (4, 712335), (1, 758235), (0, 503673), (5, 574905), (4, 780915), (2, 768861), (3, 800667)]
private theorem deletionOK107 : checkDeletionWords (h := 7) 0x866113 models107 witnesses107 = true := by decide +kernel

private def lowerValues29_107 : Array Int := #[-1532056977741388617404410694400, 537155568700823823529704710400, 32822017233349535996382547200, -1874310018779445781728658464000, 674621929831370734835557689600, 325178718279523299371892096000]

private theorem valuesOK29_107 (b : Fin models107.size) : lowerValues29_107[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models107[b.val]) := by
  fin_cases b
  · exact checked29_22.symm
  · exact checked29_27.symm
  · exact checked29_39.symm
  · exact checked29_41.symm
  · exact checked29_45.symm
  · exact checked29_47.symm

theorem liftedValue29_107 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x866113) = (-836788114364872971192082329600) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x866113 models107 witnesses107 lowerValues29_107 deletionOK107 valuesOK29_107]
  decide +kernel

private def lowerValues37_107 : Array Int := #[-1531655957242976959384647148800, 351755114303051438603926579200, -3505036158126151133362786339200, -1836535505746707289983439411200, 6537982615882448370861870633600, -4220897224597142739457158489600]

private theorem valuesOK37_107 (b : Fin models107.size) : lowerValues37_107[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models107[b.val]) := by
  fin_cases b
  · exact checked37_22.symm
  · exact checked37_27.symm
  · exact checked37_39.symm
  · exact checked37_41.symm
  · exact checked37_45.symm
  · exact checked37_47.symm

theorem liftedValue37_107 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x866113) = (-1887301724242172681317522032000) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x866113 models107 witnesses107 lowerValues37_107 deletionOK107 valuesOK37_107]
  decide +kernel

private def lowerValues48_107 : Array Int := #[-794477010369854439938828179200, -349477996729480462804448611200, -1976797969004402916669677318400, -3150697587703165960655077344000, 267243250658997863016899193600, 2011281538740326196841109289600]

private theorem valuesOK48_107 (b : Fin models107.size) : lowerValues48_107[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models107[b.val]) := by
  fin_cases b
  · exact checked48_22.symm
  · exact checked48_27.symm
  · exact checked48_39.symm
  · exact checked48_41.symm
  · exact checked48_45.symm
  · exact checked48_47.symm

theorem liftedValue48_107 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x866113) = (-1714400985008255660352014486400) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x866113 models107 witnesses107 lowerValues48_107 deletionOK107 valuesOK48_107]
  decide +kernel

private def lowerValues49_107 : Array Int := #[-1466249451903254575340185248000, -284028580335698554704972624000, -864901873441944886572885168000, -130712029925753343192779808000, 669765406396875832644578208000, 304404569030087604391176864000]

private theorem valuesOK49_107 (b : Fin models107.size) : lowerValues49_107[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models107[b.val]) := by
  fin_cases b
  · exact checked49_22.symm
  · exact checked49_27.symm
  · exact checked49_39.symm
  · exact checked49_41.symm
  · exact checked49_45.symm
  · exact checked49_47.symm

theorem liftedValue49_107 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x866113) = (-797551984752724485739312704000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x866113 models107 witnesses107 lowerValues49_107 deletionOK107 valuesOK49_107]
  decide +kernel

private def lowerValues51_107 : Array Int := #[-292563821053431016752500006400, 342623225465358658250333904000, -593166541004287533644586825600, -293724660036963912395546476800, -973602175819259888379532454400, 333246150434043309953282284800]

private theorem valuesOK51_107 (b : Fin models107.size) : lowerValues51_107[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models107[b.val]) := by
  fin_cases b
  · exact checked51_22.symm
  · exact checked51_27.symm
  · exact checked51_39.symm
  · exact checked51_41.symm
  · exact checked51_45.symm
  · exact checked51_47.symm

theorem liftedValue51_107 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x866113) = (-2117543847399756961394799744000) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x866113 models107 witnesses107 lowerValues51_107 deletionOK107 valuesOK51_107]
  decide +kernel

end Erdos23Certificate89H7Small
