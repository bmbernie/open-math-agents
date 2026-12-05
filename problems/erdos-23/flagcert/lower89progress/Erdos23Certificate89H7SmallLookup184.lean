import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle081

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models184 : Array Nat := #[673907]
private def witnesses184 : Array (Nat × Nat) := #[(0, 381975), (0, 518775), (0, 636423), (0, 752055), (0, 669987), (0, 785619), (0, 785961), (0, 800667)]
private theorem deletionOK184 : checkDeletionWords (h := 7) 0xd0a4873 models184 witnesses184 = true := by decide +kernel

private def lowerValues29_184 : Array Int := #[-60740399795202806975998732800]

private theorem valuesOK29_184 (b : Fin models184.size) : lowerValues29_184[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models184[b.val]) := by
  fin_cases b
  · exact checked29_81.symm

theorem liftedValue29_184 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0xd0a4873) = (-485923198361622455807989862400) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0xd0a4873 models184 witnesses184 lowerValues29_184 deletionOK184 valuesOK29_184]
  decide +kernel

private def lowerValues37_184 : Array Int := #[-1020210272003388714250197888000]

private theorem valuesOK37_184 (b : Fin models184.size) : lowerValues37_184[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models184[b.val]) := by
  fin_cases b
  · exact checked37_81.symm

theorem liftedValue37_184 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0xd0a4873) = (-8161682176027109714001583104000) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0xd0a4873 models184 witnesses184 lowerValues37_184 deletionOK184 valuesOK37_184]
  decide +kernel

private def lowerValues48_184 : Array Int := #[-962971665010041111345772790400]

private theorem valuesOK48_184 (b : Fin models184.size) : lowerValues48_184[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models184[b.val]) := by
  fin_cases b
  · exact checked48_81.symm

theorem liftedValue48_184 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0xd0a4873) = (-7703773320080328890766182323200) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0xd0a4873 models184 witnesses184 lowerValues48_184 deletionOK184 valuesOK48_184]
  decide +kernel

private def lowerValues49_184 : Array Int := #[-3941059140207610830970567776000]

private theorem valuesOK49_184 (b : Fin models184.size) : lowerValues49_184[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models184[b.val]) := by
  fin_cases b
  · exact checked49_81.symm

theorem liftedValue49_184 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0xd0a4873) = (-31528473121660886647764542208000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0xd0a4873 models184 witnesses184 lowerValues49_184 deletionOK184 valuesOK49_184]
  decide +kernel

private def lowerValues51_184 : Array Int := #[546690718492961894561192313600]

private theorem valuesOK51_184 (b : Fin models184.size) : lowerValues51_184[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models184[b.val]) := by
  fin_cases b
  · exact checked51_81.symm

theorem liftedValue51_184 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0xd0a4873) = (4373525747943695156489538508800) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0xd0a4873 models184 witnesses184 lowerValues51_184 deletionOK184 valuesOK51_184]
  decide +kernel

end Erdos23Certificate89H7Small
