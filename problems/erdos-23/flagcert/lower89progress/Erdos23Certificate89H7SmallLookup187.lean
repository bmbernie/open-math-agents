import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle072
import Erdos23Certificate89H7SmallBundle043
import Erdos23Certificate89H7SmallChecked054
import Erdos23Certificate89H7SmallBundle056
import Erdos23Certificate89H7SmallBundle063
import Erdos23Certificate89H7SmallBundle031

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models187 : Array Nat := #[67659, 72467, 269075, 400147, 1139, 263283]
private def witnesses187 : Array (Nat × Nat) := #[(2, 799599), (4, 774075), (0, 654459), (5, 797673), (1, 786261), (2, 790395), (1, 800667), (3, 800667)]
private theorem deletionOK187 : checkDeletionWords (h := 7) 0x461b13 models187 witnesses187 = true := by decide +kernel

private def lowerValues29_187 : Array Int := #[866477646463083439724407036800, -1950614103691281371119535404800, 1896003151224906060954646444800, -3097934317877912358790075084800, 608618336498443976412060460800, 406156564918313044072132896000]

private theorem valuesOK29_187 (b : Fin models187.size) : lowerValues29_187[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models187[b.val]) := by
  fin_cases b
  · exact checked29_21.symm
  · exact checked29_52.symm
  · exact checked29_54.symm
  · exact checked29_56.symm
  · exact checked29_63.symm
  · exact checked29_66.symm

theorem liftedValue29_187 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x461b13) = (-1325903674930822518911252611200) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x461b13 models187 witnesses187 lowerValues29_187 deletionOK187 valuesOK29_187]
  decide +kernel

private def lowerValues37_187 : Array Int := #[-14877684142488239379122125094400, -712440556809551597355047596800, 2280431749169613002449632854400, -119243680173731466272969280000, -2330219429696442726992309760000, -3595711437885415116479067964800]

private theorem valuesOK37_187 (b : Fin models187.size) : lowerValues37_187[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models187[b.val]) := by
  fin_cases b
  · exact checked37_21.symm
  · exact checked37_52.symm
  · exact checked37_54.symm
  · exact checked37_56.symm
  · exact checked37_63.symm
  · exact checked37_66.symm

theorem liftedValue37_187 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x461b13) = (-17786876305523705878677301584000) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x461b13 models187 witnesses187 lowerValues37_187 deletionOK187 valuesOK37_187]
  decide +kernel

private def lowerValues48_187 : Array Int := #[-4171730716950205635537077289600, 2431814978268489162424412198400, 2228611807838111134411785120000, 3577811529709473056335634745600, -540669995872733346242287526400, -314302408559858035209015446400]

private theorem valuesOK48_187 (b : Fin models187.size) : lowerValues48_187[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models187[b.val]) := by
  fin_cases b
  · exact checked48_21.symm
  · exact checked48_52.symm
  · exact checked48_54.symm
  · exact checked48_56.symm
  · exact checked48_63.symm
  · exact checked48_66.symm

theorem liftedValue48_187 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x461b13) = (7871961980539876633019649120000) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x461b13 models187 witnesses187 lowerValues48_187 deletionOK187 valuesOK48_187]
  decide +kernel

private def lowerValues49_187 : Array Int := #[-1974255458532953147576141040000, 326333420805437748291969072000, 274725913642359331376823984000, 171861165905397682379228640000, 1134516552371934180647603328000, 1778605589226874147677386064000]

private theorem valuesOK49_187 (b : Fin models187.size) : lowerValues49_187[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models187[b.val]) := by
  fin_cases b
  · exact checked49_21.symm
  · exact checked49_52.symm
  · exact checked49_54.symm
  · exact checked49_56.symm
  · exact checked49_63.symm
  · exact checked49_66.symm

theorem liftedValue49_187 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x461b13) = (2312846517866847022465663104000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x461b13 models187 witnesses187 lowerValues49_187 deletionOK187 valuesOK49_187]
  decide +kernel

private def lowerValues51_187 : Array Int := #[-296041377218255580683769782400, -278848234550177261545654108800, 551308971522440724753236630400, 273322207423214613661141267200, -749604927128252161707302284800, 22090275217732614886461283200]

private theorem valuesOK51_187 (b : Fin models187.size) : lowerValues51_187[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models187[b.val]) := by
  fin_cases b
  · exact checked51_21.symm
  · exact checked51_52.symm
  · exact checked51_54.symm
  · exact checked51_56.symm
  · exact checked51_63.symm
  · exact checked51_66.symm

theorem liftedValue51_187 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x461b13) = (-205312347761033587428304473600) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x461b13 models187 witnesses187 lowerValues51_187 deletionOK187 valuesOK51_187]
  decide +kernel

end Erdos23Certificate89H7Small
