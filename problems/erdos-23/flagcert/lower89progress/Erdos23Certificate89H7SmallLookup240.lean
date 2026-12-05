import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallBundle023

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models240 : Array Nat := #[4235, 133235]
private def witnesses240 : Array (Nat × Nat) := #[(0, 448695), (0, 580455), (0, 697761), (0, 800667), (1, 669987), (1, 785619), (1, 785961), (1, 800667)]
private theorem deletionOK240 : checkDeletionWords (h := 7) 0x1020873 models240 witnesses240 = true := by decide +kernel

private def lowerValues29_240 : Array Int := #[537155568700823823529704710400, 224739718834462331380567948800]

private theorem valuesOK29_240 (b : Fin models240.size) : lowerValues29_240[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models240[b.val]) := by
  fin_cases b
  · exact checked29_27.symm
  · exact checked29_70.symm

theorem liftedValue29_240 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x1020873) = (3047581150141144619641090636800) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x1020873 models240 witnesses240 lowerValues29_240 deletionOK240 valuesOK29_240]
  decide +kernel

private def lowerValues37_240 : Array Int := #[351755114303051438603926579200, 2581839086601794969411045337600]

private theorem valuesOK37_240 (b : Fin models240.size) : lowerValues37_240[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models240[b.val]) := by
  fin_cases b
  · exact checked37_27.symm
  · exact checked37_70.symm

theorem liftedValue37_240 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x1020873) = (11734376803619385632059887667200) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x1020873 models240 witnesses240 lowerValues37_240 deletionOK240 valuesOK37_240]
  decide +kernel

private def lowerValues48_240 : Array Int := #[-349477996729480462804448611200, 1384438679948184314801033702400]

private theorem valuesOK48_240 (b : Fin models240.size) : lowerValues48_240[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models240[b.val]) := by
  fin_cases b
  · exact checked48_27.symm
  · exact checked48_70.symm

theorem liftedValue48_240 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x1020873) = (4139842732874815407986340364800) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x1020873 models240 witnesses240 lowerValues48_240 deletionOK240 valuesOK48_240]
  decide +kernel

private def lowerValues49_240 : Array Int := #[-284028580335698554704972624000, -335937626577089987388179472000]

private theorem valuesOK49_240 (b : Fin models240.size) : lowerValues49_240[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models240[b.val]) := by
  fin_cases b
  · exact checked49_27.symm
  · exact checked49_70.symm

theorem liftedValue49_240 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x1020873) = (-2479864827651154168372608384000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x1020873 models240 witnesses240 lowerValues49_240 deletionOK240 valuesOK49_240]
  decide +kernel

private def lowerValues51_240 : Array Int := #[342623225465358658250333904000, 1018507588083758596922774121600]

private theorem valuesOK51_240 (b : Fin models240.size) : lowerValues51_240[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models240[b.val]) := by
  fin_cases b
  · exact checked51_27.symm
  · exact checked51_70.symm

theorem liftedValue51_240 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x1020873) = (5444523254196469020692432102400) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x1020873 models240 witnesses240 lowerValues51_240 deletionOK240 valuesOK51_240]
  decide +kernel

end Erdos23Certificate89H7Small
