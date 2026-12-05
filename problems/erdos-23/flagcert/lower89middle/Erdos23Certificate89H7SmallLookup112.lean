import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle036
import Erdos23Certificate89H7SmallBundle042
import Erdos23Certificate89H7SmallBundle043

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models112 : Array Nat := #[2145, 787, 1049363]
private def witnesses112 : Array (Nat × Nat) := #[(0, 724635), (0, 741441), (0, 758241), (0, 760641), (0, 763035), (1, 800667), (1, 800667), (2, 800667)]
private theorem deletionOK112 : checkDeletionWords (h := 7) 0x100313 models112 witnesses112 = true := by decide +kernel

private def lowerValues29_112 : Array Int := #[85170087107672567488363814400, -2555102613230177024650914432000, -2555102613230177024650914432000]

private theorem valuesOK29_112 (b : Fin models112.size) : lowerValues29_112[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models112[b.val]) := by
  fin_cases b
  · exact checked29_10.symm
  · exact checked29_42.symm
  · exact checked29_43.symm

theorem liftedValue29_112 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x100313) = (-7239457404152168236510924224000) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x100313 models112 witnesses112 lowerValues29_112 deletionOK112 valuesOK29_112]
  decide +kernel

private def lowerValues37_112 : Array Int := #[-2606307482873319156802992844800, 1587288663038814500299594752000, -5996671359567949331270944560000]

private theorem valuesOK37_112 (b : Fin models112.size) : lowerValues37_112[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models112[b.val]) := by
  fin_cases b
  · exact checked37_10.symm
  · exact checked37_42.symm
  · exact checked37_43.symm

theorem liftedValue37_112 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x100313) = (-15853631447856916114686719280000) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x100313 models112 witnesses112 lowerValues37_112 deletionOK112 valuesOK37_112]
  decide +kernel

private def lowerValues48_112 : Array Int := #[-1314656483899980299548200192000, 239265112443595010756960592000, -304107701451196761439179936000]

private theorem valuesOK48_112 (b : Fin models112.size) : lowerValues48_112[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models112[b.val]) := by
  fin_cases b
  · exact checked48_10.symm
  · exact checked48_42.symm
  · exact checked48_43.symm

theorem liftedValue48_112 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x100313) = (-6398859896063908237666259712000) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x100313 models112 witnesses112 lowerValues48_112 deletionOK112 valuesOK48_112]
  decide +kernel

private def lowerValues49_112 : Array Int := #[20547522365491402567846560000, 1508195689494108552928599840000, 815712715530995008499609760000]

private theorem valuesOK49_112 (b : Fin models112.size) : lowerValues49_112[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models112[b.val]) := by
  fin_cases b
  · exact checked49_10.symm
  · exact checked49_42.symm
  · exact checked49_43.symm

theorem liftedValue49_112 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x100313) = (3934841706346669127196042240000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x100313 models112 witnesses112 lowerValues49_112 deletionOK112 valuesOK49_112]
  decide +kernel

private def lowerValues51_112 : Array Int := #[-143952536825986365303596985600, -1064167782133998570831101376000, -1064167782133998570831101376000]

private theorem valuesOK51_112 (b : Fin models112.size) : lowerValues51_112[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models112[b.val]) := by
  fin_cases b
  · exact checked51_10.symm
  · exact checked51_42.symm
  · exact checked51_43.symm

theorem liftedValue51_112 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x100313) = (-3912266030531927539011289056000) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x100313 models112 witnesses112 lowerValues51_112 deletionOK112 valuesOK51_112]
  decide +kernel

end Erdos23Certificate89H7Small
