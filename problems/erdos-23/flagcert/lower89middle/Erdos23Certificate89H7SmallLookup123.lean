import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle042
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallChecked035
import Erdos23Certificate89H7SmallChecked046
import Erdos23Certificate89H7SmallChecked047

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models123 : Array Nat := #[133259, 4235, 8467, 67347, 263955]
private def witnesses123 : Array (Nat × Nat) := #[(2, 583809), (1, 633669), (1, 767733), (0, 697725), (0, 798609), (4, 800367), (3, 798567), (3, 800667)]
private theorem deletionOK123 : checkDeletionWords (h := 7) 0x810713 models123 witnesses123 = true := by decide +kernel

private def lowerValues29_123 : Array Int := #[-633518642184641007832408694400, 537155568700823823529704710400, 133560412755661979098446758400, 25712583628479413679588960000, 325178718279523299371892096000]

private theorem valuesOK29_123 (b : Fin models123.size) : lowerValues29_123[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models123[b.val]) := by
  fin_cases b
  · exact checked29_26.symm
  · exact checked29_27.symm
  · exact checked29_35.symm
  · exact checked29_46.symm
  · exact checked29_47.symm

theorem liftedValue29_123 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x810713) = (317438151324509737224108806400) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x810713 models123 witnesses123 lowerValues29_123 deletionOK123 valuesOK29_123]
  decide +kernel

private def lowerValues37_123 : Array Int := #[1922743349755618590486394416000, 351755114303051438603926579200, 797613613920120477024525657600, 3561814673124411597657324422400, -4220897224597142739457158489600]

private theorem valuesOK37_123 (b : Fin models123.size) : lowerValues37_123[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models123[b.val]) := by
  fin_cases b
  · exact checked37_26.symm
  · exact checked37_27.symm
  · exact checked37_35.symm
  · exact checked37_46.symm
  · exact checked37_47.symm

theorem liftedValue37_123 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x810713) = (8249342663689140991062658003200) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x810713 models123 witnesses123 lowerValues37_123 deletionOK123 valuesOK37_123]
  decide +kernel

private def lowerValues48_123 : Array Int := #[-619262838271701873187143004800, -349477996729480462804448611200, -303947401700680831595448038400, 1396860221739739043392680220800, 2011281538740326196841109289600]

private theorem valuesOK48_123 (b : Fin models123.size) : lowerValues48_123[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models123[b.val]) := by
  fin_cases b
  · exact checked48_26.symm
  · exact checked48_27.symm
  · exact checked48_35.symm
  · exact checked48_46.symm
  · exact checked48_47.symm

theorem liftedValue48_123 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x810713) = (2563572910516758780047838460800) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x810713 models123 witnesses123 lowerValues48_123 deletionOK123 valuesOK48_123]
  decide +kernel

private def lowerValues49_123 : Array Int := #[-473149535352928492954962528000, -284028580335698554704972624000, 718563999632457588938808480000, 713825670052156370924099808000, 304404569030087604391176864000]

private theorem valuesOK49_123 (b : Fin models123.size) : lowerValues49_123[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models123[b.val]) := by
  fin_cases b
  · exact checked49_26.symm
  · exact checked49_27.symm
  · exact checked49_35.symm
  · exact checked49_46.symm
  · exact checked49_47.symm

theorem liftedValue49_123 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x810713) = (936263677389603839858314656000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x810713 models123 witnesses123 lowerValues49_123 deletionOK123 valuesOK49_123]
  decide +kernel

private def lowerValues51_123 : Array Int := #[859080912908330165855172940800, 342623225465358658250333904000, -570487344476278294873378771200, 211507817750897078867604825600, 333246150434043309953282284800]

private theorem valuesOK51_123 (b : Fin models123.size) : lowerValues51_123[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models123[b.val]) := by
  fin_cases b
  · exact checked51_26.symm
  · exact checked51_27.symm
  · exact checked51_35.symm
  · exact checked51_46.symm
  · exact checked51_47.symm

theorem liftedValue51_123 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x810713) = (2589182718206936821026126854400) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x810713 models123 witnesses123 lowerValues51_123 deletionOK123 valuesOK51_123]
  decide +kernel

end Erdos23Certificate89H7Small
