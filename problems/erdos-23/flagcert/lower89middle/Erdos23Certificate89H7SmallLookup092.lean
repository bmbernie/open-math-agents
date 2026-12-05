import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallChecked030
import Erdos23Certificate89H7SmallBundle038
import Erdos23Certificate89H7SmallChecked040
import Erdos23Certificate89H7SmallBundle072
import Erdos23Certificate89H7SmallBundle073

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models92 : Array Nat := #[16523, 24851, 221459, 8307, 16499]
private def witnesses92 : Array (Nat × Nat) := #[(1, 760347), (0, 750849), (0, 767649), (4, 780915), (4, 781257), (3, 781257), (1, 800667), (2, 800667)]
private theorem deletionOK92 : checkDeletionWords (h := 7) 0x36113 models92 witnesses92 = true := by decide +kernel

private def lowerValues29_92 : Array Int := #[-278307989616621319567925328000, 3604358412089000213862969216000, -3040474650690317340936970195200, -590836226940648093832639027200, 81469256508927805599428054400]

private theorem valuesOK29_92 (b : Fin models92.size) : lowerValues29_92[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models92[b.val]) := by
  fin_cases b
  · exact checked29_30.symm
  · exact checked29_38.symm
  · exact checked29_40.symm
  · exact checked29_72.symm
  · exact checked29_74.symm

theorem liftedValue29_92 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x36113) = (3183728480331647965019334662400) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x36113 models92 witnesses92 lowerValues29_92 deletionOK92 valuesOK29_92]
  decide +kernel

private def lowerValues37_92 : Array Int := #[2345716412576554737306084220800, -2636220231730860935589989683200, -2309008498728996769375685414400, 5132131995979475467207556313600, -2069152568151576973437461443200]

private theorem valuesOK37_92 (b : Fin models92.size) : lowerValues37_92[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models92[b.val]) := by
  fin_cases b
  · exact checked37_30.symm
  · exact checked37_38.symm
  · exact checked37_40.symm
  · exact checked37_72.symm
  · exact checked37_74.symm

theorem liftedValue37_92 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x36113) = (-1896189277361287645610862912000) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x36113 models92 witnesses92 lowerValues37_92 deletionOK92 valuesOK37_92]
  decide +kernel

private def lowerValues48_92 : Array Int := #[-1043315004664060203969594624000, -3062533930435964873374711948800, 4347805592026724346021110361600, 296423438486109761141608339200, -341529167579325975724980489600]

private theorem valuesOK48_92 (b : Fin models92.size) : lowerValues48_92[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models92[b.val]) := by
  fin_cases b
  · exact checked48_30.symm
  · exact checked48_38.symm
  · exact checked48_40.symm
  · exact checked48_72.symm
  · exact checked48_74.symm

theorem liftedValue48_92 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x36113) = (-4250527174845867998975855424000) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x36113 models92 witnesses92 lowerValues48_92 deletionOK92 valuesOK48_92]
  decide +kernel

private def lowerValues49_92 : Array Int := #[34823295502153969517684208000, 166266040324896113860754496000, -2589400860414129249441972480000, -426360725829621279482230368000, 469970777908572297703814160000]

private theorem valuesOK49_92 (b : Fin models92.size) : lowerValues49_92[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models92[b.val]) := by
  fin_cases b
  · exact checked49_30.symm
  · exact checked49_38.symm
  · exact checked49_40.symm
  · exact checked49_72.symm
  · exact checked49_74.symm

theorem liftedValue49_92 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x36113) = (-1673641358772505766759697120000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x36113 models92 witnesses92 lowerValues49_92 deletionOK92 valuesOK49_92]
  decide +kernel

private def lowerValues51_92 : Array Int := #[264572549519112237047236099200, -1282858278438472668349374988800, -269302831454893045320106041600, 577443093816453901093672876800, -276385858291072412224441545600]

private theorem valuesOK51_92 (b : Fin models92.size) : lowerValues51_92[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models92[b.val]) := by
  fin_cases b
  · exact checked51_30.symm
  · exact checked51_38.symm
  · exact checked51_40.symm
  · exact checked51_72.symm
  · exact checked51_74.symm

theorem liftedValue51_92 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x36113) = (-2281202912059304831279594035200) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x36113 models92 witnesses92 lowerValues51_92 deletionOK92 valuesOK51_92]
  decide +kernel

end Erdos23Certificate89H7Small
