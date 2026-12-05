import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle043
import Erdos23Certificate89H7SmallBundle038
import Erdos23Certificate89H7SmallChecked041
import Erdos23Certificate89H7SmallChecked046

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models109 : Array Nat := #[266379, 24851, 418067, 67347]
private def witnesses109 : Array (Nat × Nat) := #[(3, 713673), (3, 716367), (0, 758235), (0, 777387), (3, 773895), (3, 776589), (1, 800667), (2, 800667)]
private theorem deletionOK109 : checkDeletionWords (h := 7) 0x8066113 models109 witnesses109 = true := by decide +kernel

private def lowerValues29_109 : Array Int := #[4550644438224659086665220560000, 3604358412089000213862969216000, -1874310018779445781728658464000, 25712583628479413679588960000]

private theorem valuesOK29_109 (b : Fin models109.size) : lowerValues29_109[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models109[b.val]) := by
  fin_cases b
  · exact checked29_28.symm
  · exact checked29_38.symm
  · exact checked29_41.symm
  · exact checked29_46.symm

theorem liftedValue29_109 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x8066113) = (10934187604272790260183107712000) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x8066113 models109 witnesses109 lowerValues29_109 deletionOK109 valuesOK29_109]
  decide +kernel

private def lowerValues37_109 : Array Int := #[-6332774548271618845878652972800, -2636220231730860935589989683200, -1836535505746707289983439411200, 3561814673124411597657324422400]

private theorem valuesOK37_109 (b : Fin models109.size) : lowerValues37_109[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models109[b.val]) := by
  fin_cases b
  · exact checked37_28.symm
  · exact checked37_38.symm
  · exact checked37_41.symm
  · exact checked37_46.symm

theorem liftedValue37_109 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x8066113) = (-2891046141523159526701437350400) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x8066113 models109 witnesses109 lowerValues37_109 deletionOK109 valuesOK37_109]
  decide +kernel

private def lowerValues48_109 : Array Int := #[1600459465711090902560740944000, -3062533930435964873374711948800, -3150697587703165960655077344000, 1396860221739739043392680220800]

private theorem valuesOK48_109 (b : Fin models109.size) : lowerValues48_109[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models109[b.val]) := by
  fin_cases b
  · exact checked48_28.symm
  · exact checked48_38.symm
  · exact checked48_41.symm
  · exact checked48_46.symm

theorem liftedValue48_109 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x8066113) = (2575128300242007144662413478400) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x8066113 models109 witnesses109 lowerValues48_109 deletionOK109 valuesOK48_109]
  decide +kernel

private def lowerValues49_109 : Array Int := #[164886936144047866573680240000, 166266040324896113860754496000, -130712029925753343192779808000, 713825670052156370924099808000]

private theorem valuesOK49_109 (b : Fin models109.size) : lowerValues49_109[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models109[b.val]) := by
  fin_cases b
  · exact checked49_28.symm
  · exact checked49_38.symm
  · exact checked49_41.symm
  · exact checked49_46.symm

theorem liftedValue49_109 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x8066113) = (3220630562895863987511734400000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x8066113 models109 witnesses109 lowerValues49_109 deletionOK109 valuesOK49_109]
  decide +kernel

private def lowerValues51_109 : Array Int := #[178758525470757635666058364800, -1282858278438472668349374988800, -293724660036963912395546476800, 211507817750897078867604825600]

private theorem valuesOK51_109 (b : Fin models109.size) : lowerValues51_109[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models109[b.val]) := by
  fin_cases b
  · exact checked51_28.symm
  · exact checked51_38.symm
  · exact checked51_41.symm
  · exact checked51_46.symm

theorem liftedValue51_109 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x8066113) = (-373034616530332993942385433600) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x8066113 models109 witnesses109 lowerValues51_109 deletionOK109 valuesOK51_109]
  decide +kernel

end Erdos23Certificate89H7Small
