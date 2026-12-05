import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle088
import Erdos23Certificate89H7SmallBundle023
import Erdos23Certificate89H7SmallBundle056
import Erdos23Certificate89H7SmallBundle063

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models185 : Array Nat := #[2187, 6931, 400147, 1139]
private def witnesses185 : Array (Nat × Nat) := #[(1, 791409), (3, 774075), (0, 798519), (3, 797673), (1, 786261), (1, 792495), (1, 800667), (2, 800667)]
private theorem deletionOK185 : checkDeletionWords (h := 7) 0x61b13 models185 witnesses185 = true := by decide +kernel

private def lowerValues29_185 : Array Int := #[-3424574351099560995417533760000, 500676877157019962562043372800, -3097934317877912358790075084800, 608618336498443976412060460800]

private theorem valuesOK29_185 (b : Fin models185.size) : lowerValues29_185[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models185[b.val]) := by
  fin_cases b
  · exact checked29_25.symm
  · exact checked29_50.symm
  · exact checked29_56.symm
  · exact checked29_63.symm

theorem liftedValue29_185 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x61b13) = (-3302564487352505551135314432000) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x61b13 models185 witnesses185 lowerValues29_185 deletionOK185 valuesOK29_185]
  decide +kernel

private def lowerValues37_185 : Array Int := #[-5770875889663880311558727654400, 7295488224418930948961973177600, -119243680173731466272969280000, -2330219429696442726992309760000]

private theorem valuesOK37_185 (b : Fin models185.size) : lowerValues37_185[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models185[b.val]) := by
  fin_cases b
  · exact checked37_25.symm
  · exact checked37_50.symm
  · exact checked37_56.symm
  · exact checked37_63.symm

theorem liftedValue37_185 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x61b13) = (18631394468445226564031576256000) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x61b13 models185 witnesses185 lowerValues37_185 deletionOK185 valuesOK37_185]
  decide +kernel

private def lowerValues48_185 : Array Int := #[-3374448683975942402063498880000, 994841975989667199424832524800, 3577811529709473056335634745600, -540669995872733346242287526400]

private theorem valuesOK48_185 (b : Fin models185.size) : lowerValues48_185[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models185[b.val]) := by
  fin_cases b
  · exact checked48_25.symm
  · exact checked48_50.symm
  · exact checked48_56.symm
  · exact checked48_63.symm

theorem liftedValue48_185 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x61b13) = (3101390757946732759486890912000) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x61b13 models185 witnesses185 lowerValues48_185 deletionOK185 valuesOK48_185]
  decide +kernel

private def lowerValues49_185 : Array Int := #[-1539945070751477036920664160000, -162091121590358179904716416000, 171861165905397682379228640000, 1134516552371934180647603328000]

private theorem valuesOK49_185 (b : Fin models185.size) : lowerValues49_185[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models185[b.val]) := by
  fin_cases b
  · exact checked49_25.symm
  · exact checked49_50.symm
  · exact checked49_56.symm
  · exact checked49_63.symm

theorem liftedValue49_185 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x61b13) = (252584713536356287134905472000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x61b13 models185 witnesses185 lowerValues49_185 deletionOK185 valuesOK49_185]
  decide +kernel

private def lowerValues51_185 : Array Int := #[1000110595486073056884293472000, -46816170414889254888464524800, 273322207423214613661141267200, -749604927128252161707302284800]

private theorem valuesOK51_185 (b : Fin models185.size) : lowerValues51_185[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models185[b.val]) := by
  fin_cases b
  · exact checked51_25.symm
  · exact checked51_50.symm
  · exact checked51_56.symm
  · exact checked51_63.symm

theorem liftedValue51_185 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x61b13) = (-413041733006773672423027929600) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x61b13 models185 witnesses185 lowerValues51_185 deletionOK185 valuesOK51_185]
  decide +kernel

end Erdos23Certificate89H7Small
