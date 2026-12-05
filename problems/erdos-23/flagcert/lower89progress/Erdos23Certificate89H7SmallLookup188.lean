import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle088
import Erdos23Certificate89H7SmallBundle043
import Erdos23Certificate89H7SmallBundle056
import Erdos23Certificate89H7SmallBundle063

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models188 : Array Nat := #[2187, 72467, 400147, 33907]
private def witnesses188 : Array (Nat × Nat) := #[(1, 791409), (3, 774075), (0, 798519), (3, 797673), (1, 782103), (1, 792495), (1, 798567), (2, 800667)]
private theorem deletionOK188 : checkDeletionWords (h := 7) 0x861b13 models188 witnesses188 = true := by decide +kernel

private def lowerValues29_188 : Array Int := #[-3424574351099560995417533760000, -1950614103691281371119535404800, -3097934317877912358790075084800, 271949458313858446381319136000]

private theorem valuesOK29_188 (b : Fin models188.size) : lowerValues29_188[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models188[b.val]) := by
  fin_cases b
  · exact checked29_25.symm
  · exact checked29_52.symm
  · exact checked29_56.symm
  · exact checked29_64.symm

theorem liftedValue29_188 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x861b13) = (-13781066167114881945923112192000) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x861b13 models188 witnesses188 lowerValues29_188 deletionOK188 valuesOK29_188]
  decide +kernel

private def lowerValues37_188 : Array Int := #[-5770875889663880311558727654400, -712440556809551597355047596800, -119243680173731466272969280000, 8140917469133135313637430112000]

private theorem valuesOK37_188 (b : Fin models188.size) : lowerValues37_188[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models188[b.val]) := by
  fin_cases b
  · exact checked37_25.symm
  · exact checked37_52.symm
  · exact checked37_56.symm
  · exact checked37_64.symm

theorem liftedValue37_188 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x861b13) = (7541953141190452460022972902400) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x861b13 models188 witnesses188 lowerValues37_188 deletionOK188 valuesOK37_188]
  decide +kernel

private def lowerValues48_188 : Array Int := #[-3374448683975942402063498880000, 2431814978268489162424412198400, 3577811529709473056335634745600, -361540902846692433882455222400]

private theorem valuesOK48_188 (b : Fin models188.size) : lowerValues48_188[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models188[b.val]) := by
  fin_cases b
  · exact checked48_25.symm
  · exact checked48_52.symm
  · exact checked48_56.symm
  · exact checked48_64.symm

theorem liftedValue48_188 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x861b13) = (9207540953114102436204874214400) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x861b13 models188 witnesses188 lowerValues48_188 deletionOK188 valuesOK48_188]
  decide +kernel

private def lowerValues49_188 : Array Int := #[-1539945070751477036920664160000, 326333420805437748291969072000, 171861165905397682379228640000, 602738191311767801736725664000]

private theorem valuesOK49_188 (b : Fin models188.size) : lowerValues49_188[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models188[b.val]) := by
  fin_cases b
  · exact checked49_25.symm
  · exact checked49_52.symm
  · exact checked49_56.symm
  · exact checked49_64.symm

theorem liftedValue49_188 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x861b13) = (1142726160999207242099892096000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x861b13 models188 witnesses188 lowerValues49_188 deletionOK188 valuesOK49_188]
  decide +kernel

private def lowerValues51_188 : Array Int := #[1000110595486073056884293472000, -278848234550177261545654108800, 273322207423214613661141267200, -691122337913923600559638579200]

private theorem valuesOK51_188 (b : Fin models188.size) : lowerValues51_188[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models188[b.val]) := by
  fin_cases b
  · exact checked51_25.symm
  · exact checked51_52.symm
  · exact checked51_56.symm
  · exact checked51_64.symm

theorem liftedValue51_188 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x861b13) = (-1224204811119268576756458854400) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x861b13 models188 witnesses188 lowerValues51_188 deletionOK188 valuesOK51_188]
  decide +kernel

end Erdos23Certificate89H7Small
