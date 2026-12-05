import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallBundle042
import Erdos23Certificate89H7SmallChecked044
import Erdos23Certificate89H7SmallBundle023
import Erdos23Certificate89H7SmallChecked051
import Erdos23Certificate89H7SmallBundle038

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models145 : Array Nat := #[4235, 787, 1811, 6931, 39699, 2163]
private def witnesses145 : Array (Nat × Nat) := #[(1, 793569), (0, 753033), (0, 769791), (5, 769755), (5, 769797), (2, 800667), (3, 800667), (4, 800667)]
private theorem deletionOK145 : checkDeletionWords (h := 7) 0x9b13 models145 witnesses145 = true := by decide +kernel

private def lowerValues29_145 : Array Int := #[537155568700823823529704710400, -2555102613230177024650914432000, 354234988131729372353972563200, 500676877157019962562043372800, 699491875204907883050974560000, -866279305912579178158872748800]

private theorem valuesOK29_145 (b : Fin models145.size) : lowerValues29_145[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models145[b.val]) := by
  fin_cases b
  · exact checked29_27.symm
  · exact checked29_42.symm
  · exact checked29_44.symm
  · exact checked29_50.symm
  · exact checked29_51.symm
  · exact checked29_69.symm

theorem liftedValue29_145 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x9b13) = (-1658946347160030515942260012800) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x9b13 models145 witnesses145 lowerValues29_145 deletionOK145 valuesOK29_145]
  decide +kernel

private def lowerValues37_145 : Array Int := #[351755114303051438603926579200, 1587288663038814500299594752000, 4900955635690986876448720953600, 7295488224418930948961973177600, -1111083929317249292894754988800, -3368934975157217783710787116800]

private theorem valuesOK37_145 (b : Fin models145.size) : lowerValues37_145[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models145[b.val]) := by
  fin_cases b
  · exact checked37_27.symm
  · exact checked37_42.symm
  · exact checked37_44.symm
  · exact checked37_50.symm
  · exact checked37_51.symm
  · exact checked37_69.symm

theorem liftedValue37_145 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x9b13) = (6638288872123150342601812819200) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x9b13 models145 witnesses145 lowerValues37_145 deletionOK145 valuesOK37_145]
  decide +kernel

private def lowerValues48_145 : Array Int := #[-349477996729480462804448611200, 239265112443595010756960592000, -787188880721609326021022438400, 994841975989667199424832524800, 1137207957409222351258488960000, 306878893393678357781504428800]

private theorem valuesOK48_145 (b : Fin models145.size) : lowerValues48_145[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models145[b.val]) := by
  fin_cases b
  · exact checked48_27.symm
  · exact checked48_42.symm
  · exact checked48_44.symm
  · exact checked48_50.symm
  · exact checked48_51.symm
  · exact checked48_69.symm

theorem liftedValue48_145 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x9b13) = (1498927958449271025373371273600) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x9b13 models145 witnesses145 lowerValues48_145 deletionOK145 valuesOK48_145]
  decide +kernel

private def lowerValues49_145 : Array Int := #[-284028580335698554704972624000, 1508195689494108552928599840000, 648093231678346454432401200000, -162091121590358179904716416000, 713365545788675549243291664000, -388099806102229107008574144000]

private theorem valuesOK49_145 (b : Fin models145.size) : lowerValues49_145[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models145[b.val]) := by
  fin_cases b
  · exact checked49_27.symm
  · exact checked49_42.symm
  · exact checked49_44.symm
  · exact checked49_50.symm
  · exact checked49_51.symm
  · exact checked49_69.symm

theorem liftedValue49_145 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x9b13) = (1363306572494917053272482752000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x9b13 models145 witnesses145 lowerValues49_145 deletionOK145 valuesOK49_145]
  decide +kernel

private def lowerValues51_145 : Array Int := #[342623225465358658250333904000, -1064167782133998570831101376000, -374476044699813436126313212800, -46816170414889254888464524800, 386808441409773653673294460800, 434420447946039178993158451200]

private theorem valuesOK51_145 (b : Fin models145.size) : lowerValues51_145[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models145[b.val]) := by
  fin_cases b
  · exact checked51_27.symm
  · exact checked51_42.symm
  · exact checked51_44.symm
  · exact checked51_50.symm
  · exact checked51_51.symm
  · exact checked51_69.symm

theorem liftedValue51_145 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x9b13) = (455435790983868066314400057600) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x9b13 models145 witnesses145 lowerValues51_145 deletionOK145 valuesOK51_145]
  decide +kernel

end Erdos23Certificate89H7Small
