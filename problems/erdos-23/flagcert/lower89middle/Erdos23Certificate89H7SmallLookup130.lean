import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle036
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallChecked035
import Erdos23Certificate89H7SmallBundle042
import Erdos23Certificate89H7SmallChecked044
import Erdos23Certificate89H7SmallChecked048

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models130 : Array Nat := #[2145, 4235, 8467, 787, 1811, 1050387]
private def witnesses130 : Array (Nat × Nat) := #[(0, 724635), (2, 752745), (2, 769209), (1, 797685), (1, 798021), (3, 800667), (4, 800667), (5, 800667)]
private theorem deletionOK130 : checkDeletionWords (h := 7) 0x100713 models130 witnesses130 = true := by decide +kernel

private def lowerValues29_130 : Array Int := #[85170087107672567488363814400, 537155568700823823529704710400, 133560412755661979098446758400, -2555102613230177024650914432000, 354234988131729372353972563200, 582294787049009174106134044800]

private theorem valuesOK29_130 (b : Fin models130.size) : lowerValues29_130[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models130[b.val]) := by
  fin_cases b
  · exact checked29_10.symm
  · exact checked29_27.symm
  · exact checked29_35.symm
  · exact checked29_42.symm
  · exact checked29_44.symm
  · exact checked29_48.symm

theorem liftedValue29_130 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x100713) = (-191970788028794305446141072000) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x100713 models130 witnesses130 lowerValues29_130 deletionOK130 valuesOK29_130]
  decide +kernel

private def lowerValues37_130 : Array Int := #[-2606307482873319156802992844800, 351755114303051438603926579200, 797613613920120477024525657600, 1587288663038814500299594752000, 4900955635690986876448720953600, -669285467868656232585539856000]

private theorem valuesOK37_130 (b : Fin models130.size) : lowerValues37_130[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models130[b.val]) := by
  fin_cases b
  · exact checked37_10.symm
  · exact checked37_27.symm
  · exact checked37_35.symm
  · exact checked37_42.symm
  · exact checked37_44.symm
  · exact checked37_48.symm

theorem liftedValue37_130 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x100713) = (5511388804434169818616687478400) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x100713 models130 witnesses130 lowerValues37_130 deletionOK130 valuesOK37_130]
  decide +kernel

private def lowerValues48_130 : Array Int := #[-1314656483899980299548200192000, -349477996729480462804448611200, -303947401700680831595448038400, 239265112443595010756960592000, -787188880721609326021022438400, 365251955056177348555166601600]

private theorem valuesOK48_130 (b : Fin models130.size) : lowerValues48_130[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models130[b.val]) := by
  fin_cases b
  · exact checked48_10.symm
  · exact checked48_27.symm
  · exact checked48_35.symm
  · exact checked48_42.symm
  · exact checked48_44.symm
  · exact checked48_48.symm

theorem liftedValue48_130 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x100713) = (-2804179093982139855056888736000) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x100713 models130 witnesses130 lowerValues48_130 deletionOK130 valuesOK48_130]
  decide +kernel

private def lowerValues49_130 : Array Int := #[20547522365491402567846560000, -284028580335698554704972624000, 718563999632457588938808480000, 1508195689494108552928599840000, 648093231678346454432401200000, 503286694411793857594389360000]

private theorem valuesOK49_130 (b : Fin models130.size) : lowerValues49_130[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models130[b.val]) := by
  fin_cases b
  · exact checked49_10.symm
  · exact checked49_27.symm
  · exact checked49_35.symm
  · exact checked49_42.symm
  · exact checked49_44.symm
  · exact checked49_48.symm

theorem liftedValue49_130 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x100713) = (3549193976543258335990908672000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x100713 models130 witnesses130 lowerValues49_130 deletionOK130 valuesOK49_130]
  decide +kernel

private def lowerValues51_130 : Array Int := #[-143952536825986365303596985600, 342623225465358658250333904000, -570487344476278294873378771200, -1064167782133998570831101376000, -374476044699813436126313212800, -540509981686145711803941840000]

private theorem valuesOK51_130 (b : Fin models130.size) : lowerValues51_130[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models130[b.val]) := by
  fin_cases b
  · exact checked51_10.symm
  · exact checked51_27.symm
  · exact checked51_35.symm
  · exact checked51_42.symm
  · exact checked51_44.symm
  · exact checked51_48.symm

theorem liftedValue51_130 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x100713) = (-2578834583367783357311043148800) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x100713 models130 witnesses130 lowerValues51_130 deletionOK130 valuesOK51_130]
  decide +kernel

end Erdos23Certificate89H7Small
