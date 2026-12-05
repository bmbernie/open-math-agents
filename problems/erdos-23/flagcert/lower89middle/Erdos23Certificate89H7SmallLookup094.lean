import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle023
import Erdos23Certificate89H7SmallChecked030
import Erdos23Certificate89H7SmallChecked039
import Erdos23Certificate89H7SmallChecked040
import Erdos23Certificate89H7SmallBundle031
import Erdos23Certificate89H7SmallBundle073

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models94 : Array Nat := #[1050699, 16523, 57619, 221459, 263283, 525427, 532595]
private def witnesses94 : Array (Nat × Nat) := #[(2, 760347), (1, 750849), (0, 436311), (6, 579231), (5, 579573), (4, 579573), (2, 785961), (3, 800667)]
private theorem deletionOK94 : checkDeletionWords (h := 7) 0x436113 models94 witnesses94 = true := by decide +kernel

private def lowerValues29_94 : Array Int := #[614424346780339930730923843200, -278307989616621319567925328000, 32822017233349535996382547200, -3040474650690317340936970195200, 406156564918313044072132896000, -2713029819108330554182150416000, -2274610773260036066109011049600]

private theorem valuesOK29_94 (b : Fin models94.size) : lowerValues29_94[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models94[b.val]) := by
  fin_cases b
  · exact checked29_23.symm
  · exact checked29_30.symm
  · exact checked29_39.symm
  · exact checked29_40.symm
  · exact checked29_66.symm
  · exact checked29_67.symm
  · exact checked29_73.symm

theorem liftedValue29_94 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x436113) = (-7220198286509953234000235155200) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x436113 models94 witnesses94 lowerValues29_94 deletionOK94 valuesOK29_94]
  decide +kernel

private def lowerValues37_94 : Array Int := #[4298072538106325925331469884800, 2345716412576554737306084220800, -3505036158126151133362786339200, -2309008498728996769375685414400, -3595711437885415116479067964800, -1851786567192021352597125590400, 490032198314168576463301766400]

private theorem valuesOK37_94 (b : Fin models94.size) : lowerValues37_94[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models94[b.val]) := by
  fin_cases b
  · exact checked37_23.symm
  · exact checked37_30.symm
  · exact checked37_39.symm
  · exact checked37_40.symm
  · exact checked37_66.symm
  · exact checked37_67.symm
  · exact checked37_73.symm

theorem liftedValue37_94 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x436113) = (-7632757671061686266076595776000) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x436113 models94 witnesses94 lowerValues37_94 deletionOK94 valuesOK37_94]
  decide +kernel

private def lowerValues48_94 : Array Int := #[-612882173850858915884289763200, -1043315004664060203969594624000, -1976797969004402916669677318400, 4347805592026724346021110361600, -314302408559858035209015446400, -135263918076422351983604745600, 761998575256432488408503731200]

private theorem valuesOK48_94 (b : Fin models94.size) : lowerValues48_94[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models94[b.val]) := by
  fin_cases b
  · exact checked48_23.symm
  · exact checked48_30.symm
  · exact checked48_39.symm
  · exact checked48_40.symm
  · exact checked48_66.symm
  · exact checked48_67.symm
  · exact checked48_73.symm

theorem liftedValue48_94 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x436113) = (-949555275876848505956245123200) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x436113 models94 witnesses94 lowerValues48_94 deletionOK94 valuesOK48_94]
  decide +kernel

private def lowerValues49_94 : Array Int := #[1561708943983772788603180320000, 34823295502153969517684208000, -864901873441944886572885168000, -2589400860414129249441972480000, 1778605589226874147677386064000, -215016694147189821938036832000, -997423992502159615780353120000]

private theorem valuesOK49_94 (b : Fin models94.size) : lowerValues49_94[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models94[b.val]) := by
  fin_cases b
  · exact checked49_23.symm
  · exact checked49_30.symm
  · exact checked49_39.symm
  · exact checked49_40.symm
  · exact checked49_66.symm
  · exact checked49_67.symm
  · exact checked49_73.symm

theorem liftedValue49_94 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x436113) = (-2156507465234567554507882176000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x436113 models94 witnesses94 lowerValues49_94 deletionOK94 valuesOK49_94]
  decide +kernel

private def lowerValues51_94 : Array Int := #[-658958954559633121302681696000, 264572549519112237047236099200, -593166541004287533644586825600, -269302831454893045320106041600, 22090275217732614886461283200, -607094711863225889569686604800, 409239919838390372322691161600]

private theorem valuesOK51_94 (b : Fin models94.size) : lowerValues51_94[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models94[b.val]) := by
  fin_cases b
  · exact checked51_23.symm
  · exact checked51_30.symm
  · exact checked51_39.symm
  · exact checked51_40.symm
  · exact checked51_66.symm
  · exact checked51_67.symm
  · exact checked51_73.symm

theorem liftedValue51_94 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x436113) = (-2025786835311091899225259449600) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x436113 models94 witnesses94 lowerValues51_94 deletionOK94 valuesOK51_94]
  decide +kernel

end Erdos23Certificate89H7Small
