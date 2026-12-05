import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle042
import Erdos23Certificate89H7SmallBundle023
import Erdos23Certificate89H7SmallChecked051
import Erdos23Certificate89H7SmallChecked054
import Erdos23Certificate89H7SmallBundle056
import Erdos23Certificate89H7SmallBundle038

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models186 : Array Nat := #[133259, 6931, 39699, 269075, 400147, 66675, 525427]
private def witnesses186 : Array (Nat × Nat) := #[(1, 791409), (6, 774075), (0, 798519), (5, 797673), (2, 786261), (3, 792495), (2, 800667), (4, 800667)]
private theorem deletionOK186 : checkDeletionWords (h := 7) 0x261b13 models186 witnesses186 = true := by decide +kernel

private def lowerValues29_186 : Array Int := #[-633518642184641007832408694400, 500676877157019962562043372800, 699491875204907883050974560000, 1896003151224906060954646444800, -3097934317877912358790075084800, 193781598709935348902155766400, -2713029819108330554182150416000]

private theorem valuesOK29_186 (b : Fin models186.size) : lowerValues29_186[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models186[b.val]) := by
  fin_cases b
  · exact checked29_26.symm
  · exact checked29_50.symm
  · exact checked29_51.symm
  · exact checked29_54.symm
  · exact checked29_56.symm
  · exact checked29_65.symm
  · exact checked29_67.symm

theorem liftedValue29_186 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x261b13) = (-2455037401669206782283839491200) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x261b13 models186 witnesses186 lowerValues29_186 deletionOK186 valuesOK29_186]
  decide +kernel

private def lowerValues37_186 : Array Int := #[1922743349755618590486394416000, 7295488224418930948961973177600, -1111083929317249292894754988800, 2280431749169613002449632854400, -119243680173731466272969280000, -3398540754362475539347082784000, -1851786567192021352597125590400]

private theorem valuesOK37_186 (b : Fin models186.size) : lowerValues37_186[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models186[b.val]) := by
  fin_cases b
  · exact checked37_26.symm
  · exact checked37_50.symm
  · exact checked37_51.symm
  · exact checked37_54.symm
  · exact checked37_56.symm
  · exact checked37_65.symm
  · exact checked37_67.symm

theorem liftedValue37_186 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x261b13) = (3906924462981435597891312816000) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x261b13 models186 witnesses186 lowerValues37_186 deletionOK186 valuesOK37_186]
  decide +kernel

private def lowerValues48_186 : Array Int := #[-619262838271701873187143004800, 994841975989667199424832524800, 1137207957409222351258488960000, 2228611807838111134411785120000, 3577811529709473056335634745600, -1926333555432157387863550156800, -135263918076422351983604745600]

private theorem valuesOK48_186 (b : Fin models186.size) : lowerValues48_186[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models186[b.val]) := by
  fin_cases b
  · exact checked48_26.symm
  · exact checked48_50.symm
  · exact checked48_51.symm
  · exact checked48_54.symm
  · exact checked48_56.symm
  · exact checked48_65.symm
  · exact checked48_67.symm

theorem liftedValue48_186 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x261b13) = (6394820916575414479654932403200) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x261b13 models186 witnesses186 lowerValues48_186 deletionOK186 valuesOK48_186]
  decide +kernel

private def lowerValues49_186 : Array Int := #[-473149535352928492954962528000, -162091121590358179904716416000, 713365545788675549243291664000, 274725913642359331376823984000, 171861165905397682379228640000, -325176794371911316670689392000, -215016694147189821938036832000]

private theorem valuesOK49_186 (b : Fin models186.size) : lowerValues49_186[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models186[b.val]) := by
  fin_cases b
  · exact checked49_26.symm
  · exact checked49_50.symm
  · exact checked49_51.symm
  · exact checked49_54.symm
  · exact checked49_56.symm
  · exact checked49_65.symm
  · exact checked49_67.symm

theorem liftedValue49_186 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x261b13) = (697884025662720300774230784000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x261b13 models186 witnesses186 lowerValues49_186 deletionOK186 valuesOK49_186]
  decide +kernel

private def lowerValues51_186 : Array Int := #[859080912908330165855172940800, -46816170414889254888464524800, 386808441409773653673294460800, 551308971522440724753236630400, 273322207423214613661141267200, -557253331811653260917315952000, -607094711863225889569686604800]

private theorem valuesOK51_186 (b : Fin models186.size) : lowerValues51_186[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models186[b.val]) := by
  fin_cases b
  · exact checked51_26.symm
  · exact checked51_50.symm
  · exact checked51_51.symm
  · exact checked51_54.symm
  · exact checked51_56.symm
  · exact checked51_65.symm
  · exact checked51_67.symm

theorem liftedValue51_186 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x261b13) = (1246164760583764406240672678400) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x261b13 models186 witnesses186 lowerValues51_186 deletionOK186 valuesOK51_186]
  decide +kernel

end Erdos23Certificate89H7Small
