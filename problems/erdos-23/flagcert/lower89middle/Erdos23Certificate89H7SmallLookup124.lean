import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle088
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallChecked030
import Erdos23Certificate89H7SmallChecked046
import Erdos23Certificate89H7SmallChecked047

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models124 : Array Nat := #[2187, 528523, 16523, 67347, 263955]
private def witnesses124 : Array (Nat × Nat) := #[(2, 556755), (2, 657639), (1, 782055), (1, 798567), (0, 798609), (4, 796125), (4, 798567), (3, 800667)]
private theorem deletionOK124 : checkDeletionWords (h := 7) 0x2010713 models124 witnesses124 = true := by decide +kernel

private def lowerValues29_124 : Array Int := #[-3424574351099560995417533760000, -654141045511679354704528992000, -278307989616621319567925328000, 25712583628479413679588960000, 325178718279523299371892096000]

private theorem valuesOK29_124 (b : Fin models124.size) : lowerValues29_124[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models124[b.val]) := by
  fin_cases b
  · exact checked29_25.symm
  · exact checked29_29.symm
  · exact checked29_30.symm
  · exact checked29_46.symm
  · exact checked29_47.symm

theorem liftedValue29_124 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x2010713) = (-4613402401168636331539069248000) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x2010713 models124 witnesses124 lowerValues29_124 deletionOK124 valuesOK29_124]
  decide +kernel

private def lowerValues37_124 : Array Int := #[-5770875889663880311558727654400, 1580449274097620061166790774400, 2345716412576554737306084220800, 3561814673124411597657324422400, -4220897224597142739457158489600]

private theorem valuesOK37_124 (b : Fin models124.size) : lowerValues37_124[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models124[b.val]) := by
  fin_cases b
  · exact checked37_25.symm
  · exact checked37_29.symm
  · exact checked37_30.symm
  · exact checked37_46.symm
  · exact checked37_47.symm

theorem liftedValue37_124 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x2010713) = (-2798524292385404595869970220800) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x2010713 models124 witnesses124 lowerValues37_124 deletionOK124 valuesOK37_124]
  decide +kernel

private def lowerValues48_124 : Array Int := #[-3374448683975942402063498880000, 1392456492246659127518473689600, -1043315004664060203969594624000, 1396860221739739043392680220800, 2011281538740326196841109289600]

private theorem valuesOK48_124 (b : Fin models124.size) : lowerValues48_124[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models124[b.val]) := by
  fin_cases b
  · exact checked48_25.symm
  · exact checked48_29.symm
  · exact checked48_30.symm
  · exact checked48_46.symm
  · exact checked48_47.symm

theorem liftedValue48_124 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x2010713) = (2743257590409646882109158051200) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x2010713 models124 witnesses124 lowerValues48_124 deletionOK124 valuesOK48_124]
  decide +kernel

private def lowerValues49_124 : Array Int := #[-1539945070751477036920664160000, 3790740125291144107742352000, 34823295502153969517684208000, 713825670052156370924099808000, 304404569030087604391176864000]

private theorem valuesOK49_124 (b : Fin models124.size) : lowerValues49_124[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models124[b.val]) := by
  fin_cases b
  · exact checked49_25.symm
  · exact checked49_29.symm
  · exact checked49_30.symm
  · exact checked49_46.symm
  · exact checked49_47.symm

theorem liftedValue49_124 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x2010713) = (-140082191384255229963357504000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x2010713 models124 witnesses124 lowerValues49_124 deletionOK124 valuesOK49_124]
  decide +kernel

private def lowerValues51_124 : Array Int := #[1000110595486073056884293472000, 125093571170958986558433609600, 264572549519112237047236099200, 211507817750897078867604825600, 333246150434043309953282284800]

private theorem valuesOK51_124 (b : Fin models124.size) : lowerValues51_124[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models124[b.val]) := by
  fin_cases b
  · exact checked51_25.symm
  · exact checked51_29.symm
  · exact checked51_30.symm
  · exact checked51_46.symm
  · exact checked51_47.symm

theorem liftedValue51_124 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x2010713) = (2657442955485199202869802284800) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x2010713 models124 witnesses124 lowerValues51_124 deletionOK124 valuesOK51_124]
  decide +kernel

end Erdos23Certificate89H7Small
