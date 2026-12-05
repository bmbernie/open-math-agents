import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallBundle038
import Erdos23Certificate89H7SmallChecked041
import Erdos23Certificate89H7SmallChecked044

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models105 : Array Nat := #[4235, 24851, 418067, 1811]
private def witnesses105 : Array (Nat × Nat) := #[(3, 709599), (3, 712335), (0, 758235), (0, 777387), (3, 778179), (3, 780915), (1, 800667), (2, 800667)]
private theorem deletionOK105 : checkDeletionWords (h := 7) 0x66113 models105 witnesses105 = true := by decide +kernel

private def lowerValues29_105 : Array Int := #[537155568700823823529704710400, 3604358412089000213862969216000, -1874310018779445781728658464000, 354234988131729372353972563200]

private theorem valuesOK29_105 (b : Fin models105.size) : lowerValues29_105[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models105[b.val]) := by
  fin_cases b
  · exact checked29_27.symm
  · exact checked29_38.symm
  · exact checked29_41.symm
  · exact checked29_44.symm

theorem liftedValue29_105 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x66113) = (4221299483238119568609610425600) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x66113 models105 witnesses105 lowerValues29_105 deletionOK105 valuesOK29_105]
  decide +kernel

private def lowerValues37_105 : Array Int := #[351755114303051438603926579200, -2636220231730860935589989683200, -1836535505746707289983439411200, 4900955635690986876448720953600]

private theorem valuesOK37_105 (b : Fin models105.size) : lowerValues37_105[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models105[b.val]) := by
  fin_cases b
  · exact checked37_27.symm
  · exact checked37_38.symm
  · exact checked37_41.symm
  · exact checked37_44.symm

theorem liftedValue37_105 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x66113) = (15834577033892482157429307878400) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x66113 models105 witnesses105 lowerValues37_105 deletionOK105 valuesOK37_105]
  decide +kernel

private def lowerValues48_105 : Array Int := #[-349477996729480462804448611200, -3062533930435964873374711948800, -3150697587703165960655077344000, -787188880721609326021022438400]

private theorem valuesOK48_105 (b : Fin models105.size) : lowerValues48_105[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models105[b.val]) := by
  fin_cases b
  · exact checked48_27.symm
  · exact checked48_38.symm
  · exact checked48_41.symm
  · exact checked48_44.symm

theorem liftedValue48_105 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x66113) = (-10060943034484529063722776268800) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x66113 models105 witnesses105 lowerValues48_105 deletionOK105 valuesOK48_105]
  decide +kernel

private def lowerValues49_105 : Array Int := #[-284028580335698554704972624000, 166266040324896113860754496000, -130712029925753343192779808000, 648093231678346454432401200000]

private theorem valuesOK49_105 (b : Fin models105.size) : lowerValues49_105[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models105[b.val]) := by
  fin_cases b
  · exact checked49_27.symm
  · exact checked49_38.symm
  · exact checked49_41.symm
  · exact checked49_44.symm

theorem liftedValue49_105 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x66113) = (2059869776441131478987634240000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x66113 models105 witnesses105 lowerValues49_105 deletionOK105 valuesOK49_105]
  decide +kernel

private def lowerValues51_105 : Array Int := #[342623225465358658250333904000, -1282858278438472668349374988800, -293724660036963912395546476800, -374476044699813436126313212800]

private theorem valuesOK51_105 (b : Fin models105.size) : lowerValues51_105[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models105[b.val]) := by
  fin_cases b
  · exact checked51_27.symm
  · exact checked51_38.symm
  · exact checked51_41.symm
  · exact checked51_44.symm

theorem liftedValue51_105 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x66113) = (-2389240666343973008749506508800) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x66113 models105 witnesses105 lowerValues51_105 deletionOK105 valuesOK51_105]
  decide +kernel

end Erdos23Certificate89H7Small
