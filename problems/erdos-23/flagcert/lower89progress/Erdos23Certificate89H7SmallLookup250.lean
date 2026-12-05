import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle073
import Erdos23Certificate89H7SmallBundle036

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models250 : Array Nat := #[66657, 532755, 532595, 16499]
private def witnesses250 : Array (Nat × Nat) := #[(0, 724593), (1, 800661), (1, 800661), (0, 626535), (3, 698799), (3, 800667), (2, 785235), (2, 800667)]
private theorem deletionOK250 : checkDeletionWords (h := 7) 0x4082073 models250 witnesses250 = true := by decide +kernel

private def lowerValues29_250 : Array Int := #[582299853992409043255784342400, -745527067576688255874957849600, -2274610773260036066109011049600, 81469256508927805599428054400]

private theorem valuesOK29_250 (b : Fin models250.size) : lowerValues29_250[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models250[b.val]) := by
  fin_cases b
  · exact checked29_8.symm
  · exact checked29_36.symm
  · exact checked29_73.symm
  · exact checked29_74.symm

theorem liftedValue29_250 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x4082073) = (-4712737460670774946257513004800) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x4082073 models250 witnesses250 lowerValues29_250 deletionOK250 valuesOK29_250]
  decide +kernel

private def lowerValues37_250 : Array Int := #[-316473811093875333032785728000, -219077445174408362500358400000, 490032198314168576463301766400, -2069152568151576973437461443200]

private theorem valuesOK37_250 (b : Fin models250.size) : lowerValues37_250[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models250[b.val]) := by
  fin_cases b
  · exact checked37_8.symm
  · exact checked37_36.symm
  · exact checked37_73.symm
  · exact checked37_74.symm

theorem liftedValue37_250 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x4082073) = (-4229343252211384185014607609600) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x4082073 models250 witnesses250 lowerValues37_250 deletionOK250 valuesOK37_250]
  decide +kernel

private def lowerValues48_250 : Array Int := #[-1786849162559231282324639164800, 1477595734894150442332670092800, 761998575256432488408503731200, -341529167579325975724980489600]

private theorem valuesOK48_250 (b : Fin models250.size) : lowerValues48_250[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models250[b.val]) := by
  fin_cases b
  · exact checked48_8.symm
  · exact checked48_36.symm
  · exact checked48_73.symm
  · exact checked48_74.symm

theorem liftedValue48_250 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x4082073) = (222431960024051345383108339200) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x4082073 models250 witnesses250 lowerValues48_250 deletionOK250 valuesOK48_250]
  decide +kernel

private def lowerValues49_250 : Array Int := #[-1160407429430324955094519920000, 331211827113256034555103648000, -997423992502159615780353120000, 469970777908572297703814160000]

private theorem valuesOK49_250 (b : Fin models250.size) : lowerValues49_250[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models250[b.val]) := by
  fin_cases b
  · exact checked49_8.symm
  · exact checked49_36.symm
  · exact checked49_73.symm
  · exact checked49_74.symm

theorem liftedValue49_250 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x4082073) = (-2713297633821312477231910464000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x4082073 models250 witnesses250 lowerValues49_250 deletionOK250 valuesOK49_250]
  decide +kernel

private def lowerValues51_250 : Array Int := #[481017585317646282192459849600, -784297057549357072931607936000, 409239919838390372322691161600, -276385858291072412224441545600]

private theorem valuesOK51_250 (b : Fin models250.size) : lowerValues51_250[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models250[b.val]) := by
  fin_cases b
  · exact checked51_8.symm
  · exact checked51_36.symm
  · exact checked51_73.symm
  · exact checked51_74.symm

theorem liftedValue51_250 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x4082073) = (-340850821368785661281796940800) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x4082073 models250 witnesses250 lowerValues51_250 deletionOK250 valuesOK51_250]
  decide +kernel

end Erdos23Certificate89H7Small
