import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle043
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallChecked044
import Erdos23Certificate89H7SmallChecked046
import Erdos23Certificate89H7SmallChecked051
import Erdos23Certificate89H7SmallBundle038
import Erdos23Certificate89H7SmallBundle023

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models147 : Array Nat := #[133195, 4235, 1811, 67347, 39699, 72467, 66675, 133235]
private def witnesses147 : Array (Nat × Nat) := #[(2, 692727), (1, 753033), (0, 452859), (7, 467271), (6, 697173), (3, 800667), (5, 800667), (4, 800667)]
private theorem deletionOK147 : checkDeletionWords (h := 7) 0x409b13 models147 witnesses147 = true := by decide +kernel

private def lowerValues29_147 : Array Int := #[-1532056977741388617404410694400, 537155568700823823529704710400, 354234988131729372353972563200, 25712583628479413679588960000, 699491875204907883050974560000, -1950614103691281371119535404800, 193781598709935348902155766400, 224739718834462331380567948800]

private theorem valuesOK29_147 (b : Fin models147.size) : lowerValues29_147[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models147[b.val]) := by
  fin_cases b
  · exact checked29_22.symm
  · exact checked29_27.symm
  · exact checked29_44.symm
  · exact checked29_46.symm
  · exact checked29_51.symm
  · exact checked29_52.symm
  · exact checked29_65.symm
  · exact checked29_70.symm

theorem liftedValue29_147 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x409b13) = (-1447554748222331815626981590400) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x409b13 models147 witnesses147 lowerValues29_147 deletionOK147 valuesOK29_147]
  decide +kernel

private def lowerValues37_147 : Array Int := #[-1531655957242976959384647148800, 351755114303051438603926579200, 4900955635690986876448720953600, 3561814673124411597657324422400, -1111083929317249292894754988800, -712440556809551597355047596800, -3398540754362475539347082784000, 2581839086601794969411045337600]

private theorem valuesOK37_147 (b : Fin models147.size) : lowerValues37_147[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models147[b.val]) := by
  fin_cases b
  · exact checked37_22.symm
  · exact checked37_27.symm
  · exact checked37_44.symm
  · exact checked37_46.symm
  · exact checked37_51.symm
  · exact checked37_52.symm
  · exact checked37_65.symm
  · exact checked37_70.symm

theorem liftedValue37_147 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x409b13) = (4642643311987991493139484774400) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x409b13 models147 witnesses147 lowerValues37_147 deletionOK147 valuesOK37_147]
  decide +kernel

private def lowerValues48_147 : Array Int := #[-794477010369854439938828179200, -349477996729480462804448611200, -787188880721609326021022438400, 1396860221739739043392680220800, 1137207957409222351258488960000, 2431814978268489162424412198400, -1926333555432157387863550156800, 1384438679948184314801033702400]

private theorem valuesOK48_147 (b : Fin models147.size) : lowerValues48_147[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models147[b.val]) := by
  fin_cases b
  · exact checked48_22.symm
  · exact checked48_27.symm
  · exact checked48_44.symm
  · exact checked48_46.symm
  · exact checked48_51.symm
  · exact checked48_52.symm
  · exact checked48_65.symm
  · exact checked48_70.symm

theorem liftedValue48_147 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x409b13) = (2492844394112533255248765696000) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x409b13 models147 witnesses147 lowerValues48_147 deletionOK147 valuesOK48_147]
  decide +kernel

private def lowerValues49_147 : Array Int := #[-1466249451903254575340185248000, -284028580335698554704972624000, 648093231678346454432401200000, 713825670052156370924099808000, 713365545788675549243291664000, 326333420805437748291969072000, -325176794371911316670689392000, -335937626577089987388179472000]

private theorem valuesOK49_147 (b : Fin models147.size) : lowerValues49_147[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models147[b.val]) := by
  fin_cases b
  · exact checked49_22.symm
  · exact checked49_27.symm
  · exact checked49_44.symm
  · exact checked49_46.symm
  · exact checked49_51.symm
  · exact checked49_52.symm
  · exact checked49_65.symm
  · exact checked49_70.symm

theorem liftedValue49_147 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x409b13) = (-9774584863338311212264992000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x409b13 models147 witnesses147 lowerValues49_147 deletionOK147 valuesOK49_147]
  decide +kernel

private def lowerValues51_147 : Array Int := #[-292563821053431016752500006400, 342623225465358658250333904000, -374476044699813436126313212800, 211507817750897078867604825600, 386808441409773653673294460800, -278848234550177261545654108800, -557253331811653260917315952000, 1018507588083758596922774121600]

private theorem valuesOK51_147 (b : Fin models147.size) : lowerValues51_147[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models147[b.val]) := by
  fin_cases b
  · exact checked51_22.symm
  · exact checked51_27.symm
  · exact checked51_44.symm
  · exact checked51_46.symm
  · exact checked51_51.symm
  · exact checked51_52.symm
  · exact checked51_65.symm
  · exact checked51_70.symm

theorem liftedValue51_147 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x409b13) = (456305640594713012372224032000) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x409b13 models147 witnesses147 lowerValues51_147 deletionOK147 valuesOK51_147]
  decide +kernel

end Erdos23Certificate89H7Small
