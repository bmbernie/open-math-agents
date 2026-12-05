import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle036
import Erdos23Certificate89H7SmallBundle042

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models111 : Array Nat := #[19, 787]
private def witnesses111 : Array (Nat × Nat) := #[(0, 799899), (0, 800241), (0, 800577), (0, 800625), (0, 800667), (1, 800667), (1, 800667), (1, 800667)]
private theorem deletionOK111 : checkDeletionWords (h := 7) 0x313 models111 witnesses111 = true := by decide +kernel

private def lowerValues29_111 : Array Int := #[85170087107672567488363814400, -2555102613230177024650914432000]

private theorem valuesOK29_111 (b : Fin models111.size) : lowerValues29_111[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models111[b.val]) := by
  fin_cases b
  · exact checked29_33.symm
  · exact checked29_42.symm

theorem liftedValue29_111 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x313) = (-7239457404152168236510924224000) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x313 models111 witnesses111 lowerValues29_111 deletionOK111 valuesOK29_111]
  decide +kernel

private def lowerValues37_111 : Array Int := #[-2287191339816260421765118867200, 1587288663038814500299594752000]

private theorem valuesOK37_111 (b : Fin models111.size) : lowerValues37_111[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models111[b.val]) := by
  fin_cases b
  · exact checked37_33.symm
  · exact checked37_42.symm

theorem liftedValue37_111 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x313) = (-6674090709964858607926810080000) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x313 models111 witnesses111 lowerValues37_111 deletionOK111 valuesOK37_111]
  decide +kernel

private def lowerValues48_111 : Array Int := #[610090317556186784777428953600, 239265112443595010756960592000]

private theorem valuesOK48_111 (b : Fin models111.size) : lowerValues48_111[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models111[b.val]) := by
  fin_cases b
  · exact checked48_33.symm
  · exact checked48_42.symm

theorem liftedValue48_111 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x313) = (3768246925111718956158026544000) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x313 models111 witnesses111 lowerValues48_111 deletionOK111 valuesOK48_111]
  decide +kernel

private def lowerValues49_111 : Array Int := #[779544072752310803646944928000, 1508195689494108552928599840000]

private theorem valuesOK49_111 (b : Fin models111.size) : lowerValues49_111[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models111[b.val]) := by
  fin_cases b
  · exact checked49_33.symm
  · exact checked49_42.symm

theorem liftedValue49_111 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x313) = (8422307432243879677020524160000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x313 models111 witnesses111 lowerValues49_111 deletionOK111 valuesOK49_111]
  decide +kernel

private def lowerValues51_111 : Array Int := #[-143952536825986365303596985600, -1064167782133998570831101376000]

private theorem valuesOK51_111 (b : Fin models111.size) : lowerValues51_111[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models111[b.val]) := by
  fin_cases b
  · exact checked51_33.symm
  · exact checked51_42.symm

theorem liftedValue51_111 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x313) = (-3912266030531927539011289056000) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x313 models111 witnesses111 lowerValues51_111 deletionOK111 valuesOK51_111]
  decide +kernel

end Erdos23Certificate89H7Small
