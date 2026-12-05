import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle042
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallChecked051
import Erdos23Certificate89H7SmallBundle038

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models146 : Array Nat := #[133259, 787, 34579, 39699, 66675]
private def witnesses146 : Array (Nat × Nat) := #[(1, 793569), (0, 349665), (0, 467265), (4, 467229), (4, 467271), (2, 800667), (3, 800667), (3, 800667)]
private theorem deletionOK146 : checkDeletionWords (h := 7) 0x209b13 models146 witnesses146 = true := by decide +kernel

private def lowerValues29_146 : Array Int := #[-633518642184641007832408694400, -2555102613230177024650914432000, 674621929831370734835557689600, 699491875204907883050974560000, 193781598709935348902155766400]

private theorem valuesOK29_146 (b : Fin models146.size) : lowerValues29_146[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models146[b.val]) := by
  fin_cases b
  · exact checked29_26.symm
  · exact checked29_42.symm
  · exact checked29_45.symm
  · exact checked29_51.symm
  · exact checked29_65.symm

theorem liftedValue29_146 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x209b13) = (-1360971019938401841573913478400) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x209b13 models146 witnesses146 lowerValues29_146 deletionOK146 valuesOK29_146]
  decide +kernel

private def lowerValues37_146 : Array Int := #[1922743349755618590486394416000, 1587288663038814500299594752000, 6537982615882448370861870633600, -1111083929317249292894754988800, -3398540754362475539347082784000]

private theorem valuesOK37_146 (b : Fin models146.size) : lowerValues37_146[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models146[b.val]) := by
  fin_cases b
  · exact checked37_26.symm
  · exact checked37_42.symm
  · exact checked37_45.symm
  · exact checked37_51.symm
  · exact checked37_65.symm

theorem liftedValue37_146 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x209b13) = (2951508611073050387650578672000) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x209b13 models146 witnesses146 lowerValues37_146 deletionOK146 valuesOK37_146]
  decide +kernel

private def lowerValues48_146 : Array Int := #[-619262838271701873187143004800, 239265112443595010756960592000, 267243250658997863016899193600, 1137207957409222351258488960000, -1926333555432157387863550156800]

private theorem valuesOK48_146 (b : Fin models146.size) : lowerValues48_146[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models146[b.val]) := by
  fin_cases b
  · exact checked48_26.symm
  · exact checked48_42.symm
  · exact checked48_45.symm
  · exact checked48_51.symm
  · exact checked48_65.symm

theorem liftedValue48_146 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x209b13) = (-2310268509486680945810548617600) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x209b13 models146 witnesses146 lowerValues48_146 deletionOK146 valuesOK48_146]
  decide +kernel

private def lowerValues49_146 : Array Int := #[-473149535352928492954962528000, 1508195689494108552928599840000, 669765406396875832644578208000, 713365545788675549243291664000, -325176794371911316670689392000]

private theorem valuesOK49_146 (b : Fin models146.size) : lowerValues49_146[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models146[b.val]) := by
  fin_cases b
  · exact checked49_26.symm
  · exact checked49_42.symm
  · exact checked49_45.symm
  · exact checked49_51.symm
  · exact checked49_65.symm

theorem liftedValue49_146 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x209b13) = (2008039528018655864808457536000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x209b13 models146 witnesses146 lowerValues49_146 deletionOK146 valuesOK49_146]
  decide +kernel

private def lowerValues51_146 : Array Int := #[859080912908330165855172940800, -1064167782133998570831101376000, -973602175819259888379532454400, 386808441409773653673294460800, -557253331811653260917315952000]

private theorem valuesOK51_146 (b : Fin models146.size) : lowerValues51_146[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models146[b.val]) := by
  fin_cases b
  · exact checked51_26.symm
  · exact checked51_42.symm
  · exact checked51_45.symm
  · exact checked51_51.symm
  · exact checked51_65.symm

theorem liftedValue51_146 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x209b13) = (-660497912940357341988330931200) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x209b13 models146 witnesses146 lowerValues51_146 deletionOK146 valuesOK51_146]
  decide +kernel

end Erdos23Certificate89H7Small
