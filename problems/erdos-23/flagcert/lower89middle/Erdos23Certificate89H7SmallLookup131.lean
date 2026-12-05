import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle036
import Erdos23Certificate89H7SmallBundle042
import Erdos23Certificate89H7SmallChecked048

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models131 : Array Nat := #[133217, 133259, 1065099, 787, 1050387]
private def witnesses131 : Array (Nat × Nat) := #[(0, 724635), (2, 290427), (2, 391269), (1, 466263), (1, 466557), (3, 800667), (4, 800667), (4, 800667)]
private theorem deletionOK131 : checkDeletionWords (h := 7) 0x4100713 models131 witnesses131 = true := by decide +kernel

private def lowerValues29_131 : Array Int := #[85170087107672567488363814400, -633518642184641007832408694400, 1511856040446462533260162032000, -2555102613230177024650914432000, 582294787049009174106134044800]

private theorem valuesOK29_131 (b : Fin models131.size) : lowerValues29_131[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models131[b.val]) := by
  fin_cases b
  · exact checked29_11.symm
  · exact checked29_26.symm
  · exact checked29_32.symm
  · exact checked29_42.symm
  · exact checked29_48.symm

theorem liftedValue29_131 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x4100713) = (451331844499156941905224147200) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x4100713 models131 witnesses131 lowerValues29_131 deletionOK131 valuesOK29_131]
  decide +kernel

private def lowerValues37_131 : Array Int := #[2796734026247208897002277801600, 1922743349755618590486394416000, -2042638031803489341105141734400, 1587288663038814500299594752000, -669285467868656232585539856000]

private theorem valuesOK37_131 (b : Fin models131.size) : lowerValues37_131[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models131[b.val]) := by
  fin_cases b
  · exact checked37_11.symm
  · exact checked37_26.symm
  · exact checked37_32.symm
  · exact checked37_42.symm
  · exact checked37_48.symm

theorem liftedValue37_131 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x4100713) = (2805662389452969430893298204800) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x4100713 models131 witnesses131 lowerValues37_131 deletionOK131 valuesOK37_131]
  decide +kernel

private def lowerValues48_131 : Array Int := #[60636268888534370129660284800, -619262838271701873187143004800, -1661306652117309767655460636800, 239265112443595010756960592000, 365251955056177348555166601600]

private theorem valuesOK48_131 (b : Fin models131.size) : lowerValues48_131[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models131[b.val]) := by
  fin_cases b
  · exact checked48_11.symm
  · exact checked48_26.symm
  · exact checked48_32.symm
  · exact checked48_42.symm
  · exact checked48_48.symm

theorem liftedValue48_131 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x4100713) = (-3530733689333539203688253203200) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x4100713 models131 witnesses131 lowerValues48_131 deletionOK131 valuesOK48_131]
  decide +kernel

private def lowerValues49_131 : Array Int := #[-94627861314955948089522720000, -473149535352928492954962528000, -567457307525423266236519696000, 1508195689494108552928599840000, 503286694411793857594389360000]

private theorem valuesOK49_131 (b : Fin models131.size) : lowerValues49_131[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models131[b.val]) := by
  fin_cases b
  · exact checked49_11.symm
  · exact checked49_26.symm
  · exact checked49_32.symm
  · exact checked49_42.symm
  · exact checked49_48.symm

theorem liftedValue49_131 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x4100713) = (338927531246036801644891392000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x4100713 models131 witnesses131 lowerValues49_131 deletionOK131 valuesOK49_131]
  decide +kernel

private def lowerValues51_131 : Array Int := #[-101734937712938604284467488000, 859080912908330165855172940800, 49678217950167832442330390400, -1064167782133998570831101376000, -540509981686145711803941840000]

private theorem valuesOK51_131 (b : Fin models131.size) : lowerValues51_131[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models131[b.val]) := by
  fin_cases b
  · exact checked51_11.symm
  · exact checked51_26.symm
  · exact checked51_32.symm
  · exact checked51_42.symm
  · exact checked51_48.symm

theorem liftedValue51_131 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x4100713) = (-429404421502232602128445881600) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x4100713 models131 witnesses131 lowerValues51_131 deletionOK131 valuesOK51_131]
  decide +kernel

end Erdos23Certificate89H7Small
