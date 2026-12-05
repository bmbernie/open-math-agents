import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallChecked041
import Erdos23Certificate89H7SmallChecked051
import Erdos23Certificate89H7SmallBundle017

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models181 : Array Nat := #[418067, 39699, 301843]
private def witnesses181 : Array (Nat × Nat) := #[(0, 99345), (0, 82245), (1, 368979), (1, 386073), (2, 301749), (1, 733143), (1, 716637), (2, 800667)]
private theorem deletionOK181 : checkDeletionWords (h := 7) 0xc049b13 models181 witnesses181 = true := by decide +kernel

private def lowerValues29_181 : Array Int := #[-1874310018779445781728658464000, 699491875204907883050974560000, 1892720181681372019546603756800]

private theorem valuesOK29_181 (b : Fin models181.size) : lowerValues29_181[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models181[b.val]) := by
  fin_cases b
  · exact checked29_41.symm
  · exact checked29_51.symm
  · exact checked29_55.symm

theorem liftedValue29_181 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0xc049b13) = (2834787826623484007839788825600) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0xc049b13 models181 witnesses181 lowerValues29_181 deletionOK181 valuesOK29_181]
  decide +kernel

private def lowerValues37_181 : Array Int := #[-1836535505746707289983439411200, -1111083929317249292894754988800, 2412037028671119280051675084800]

private theorem valuesOK37_181 (b : Fin models181.size) : lowerValues37_181[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models181[b.val]) := by
  fin_cases b
  · exact checked37_41.symm
  · exact checked37_51.symm
  · exact checked37_55.symm

theorem liftedValue37_181 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0xc049b13) = (-3293332671420173191442548608000) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0xc049b13 models181 witnesses181 lowerValues37_181 deletionOK181 valuesOK37_181]
  decide +kernel

private def lowerValues48_181 : Array Int := #[-3150697587703165960655077344000, 1137207957409222351258488960000, -685447948929108513493101187200]

private theorem valuesOK48_181 (b : Fin models181.size) : lowerValues48_181[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models181[b.val]) := by
  fin_cases b
  · exact checked48_41.symm
  · exact checked48_51.symm
  · exact checked48_55.symm

theorem liftedValue48_181 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0xc049b13) = (-3123459243627659543262401222400) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0xc049b13 models181 witnesses181 lowerValues48_181 deletionOK181 valuesOK48_181]
  decide +kernel

private def lowerValues49_181 : Array Int := #[-130712029925753343192779808000, 713365545788675549243291664000, -93168170110890296263971360000]

private theorem valuesOK49_181 (b : Fin models181.size) : lowerValues49_181[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models181[b.val]) := by
  fin_cases b
  · exact checked49_41.symm
  · exact checked49_51.symm
  · exact checked49_55.symm

theorem liftedValue49_181 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0xc049b13) = (2405701783081414918059664320000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0xc049b13 models181 witnesses181 lowerValues49_181 deletionOK181 valuesOK49_181]
  decide +kernel

private def lowerValues51_181 : Array Int := #[-293724660036963912395546476800, 386808441409773653673294460800, 565107310854620666759713363200]

private theorem valuesOK51_181 (b : Fin models181.size) : lowerValues51_181[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models181[b.val]) := by
  fin_cases b
  · exact checked51_41.symm
  · exact checked51_51.symm
  · exact checked51_55.symm

theorem liftedValue51_181 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0xc049b13) = (2089999067274408123421511616000) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0xc049b13 models181 witnesses181 lowerValues51_181 deletionOK181 valuesOK51_181]
  decide +kernel

end Erdos23Certificate89H7Small
