import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallChecked040
import Erdos23Certificate89H7SmallBundle038
import Erdos23Certificate89H7SmallBundle081

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models182 : Array Nat := #[221459, 149619, 673907]
private def witnesses182 : Array (Nat × Nat) := #[(0, 797685), (0, 699531), (1, 636423), (1, 752055), (1, 669987), (1, 785619), (2, 785961), (2, 800667)]
private theorem deletionOK182 : checkDeletionWords (h := 7) 0x50a4873 models182 witnesses182 = true := by decide +kernel

private def lowerValues29_182 : Array Int := #[-3040474650690317340936970195200, 1033910895007696203898375852800, -60740399795202806975998732800]

private theorem valuesOK29_182 (b : Fin models182.size) : lowerValues29_182[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models182[b.val]) := by
  fin_cases b
  · exact checked29_40.symm
  · exact checked29_79.symm
  · exact checked29_81.symm

theorem liftedValue29_182 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x50a4873) = (-2066786520940255480232434444800) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x50a4873 models182 witnesses182 lowerValues29_182 deletionOK182 valuesOK29_182]
  decide +kernel

private def lowerValues37_182 : Array Int := #[-2309008498728996769375685414400, -625702665993684145547766624000, -1020210272003388714250197888000]

private theorem valuesOK37_182 (b : Fin models182.size) : lowerValues37_182[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models182[b.val]) := by
  fin_cases b
  · exact checked37_40.symm
  · exact checked37_79.symm
  · exact checked37_81.symm

theorem liftedValue37_182 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x50a4873) = (-9161248205439507549442833100800) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x50a4873 models182 witnesses182 lowerValues37_182 deletionOK182 valuesOK37_182]
  decide +kernel

private def lowerValues48_182 : Array Int := #[4347805592026724346021110361600, -2749652604329978664685901702400, -962971665010041111345772790400]

private theorem valuesOK48_182 (b : Fin models182.size) : lowerValues48_182[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models182[b.val]) := by
  fin_cases b
  · exact checked48_40.symm
  · exact checked48_79.symm
  · exact checked48_81.symm

theorem liftedValue48_182 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x50a4873) = (-4228942563286548189392931667200) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x50a4873 models182 witnesses182 lowerValues48_182 deletionOK182 valuesOK48_182]
  decide +kernel

private def lowerValues49_182 : Array Int := #[-2589400860414129249441972480000, -803726944710589900319025168000, -3941059140207610830970567776000]

private theorem valuesOK49_182 (b : Fin models182.size) : lowerValues49_182[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models182[b.val]) := by
  fin_cases b
  · exact checked49_40.symm
  · exact checked49_79.symm
  · exact checked49_81.symm

theorem liftedValue49_182 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x50a4873) = (-16275827780085839762101181184000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x50a4873 models182 witnesses182 lowerValues49_182 deletionOK182 valuesOK49_182]
  decide +kernel

private def lowerValues51_182 : Array Int := #[-269302831454893045320106041600, 389479871070852015740256432000, 546690718492961894561192313600]

private theorem valuesOK51_182 (b : Fin models182.size) : lowerValues51_182[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models182[b.val]) := by
  fin_cases b
  · exact checked51_40.symm
  · exact checked51_79.symm
  · exact checked51_81.symm

theorem liftedValue51_182 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x50a4873) = (2112695258359545761443198272000) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x50a4873 models182 witnesses182 lowerValues51_182 deletionOK182 valuesOK51_182]
  decide +kernel

end Erdos23Certificate89H7Small
