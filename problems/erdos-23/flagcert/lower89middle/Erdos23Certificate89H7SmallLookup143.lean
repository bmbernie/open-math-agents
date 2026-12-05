import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallChecked024
import Erdos23Certificate89H7SmallBundle042
import Erdos23Certificate89H7SmallBundle023
import Erdos23Certificate89H7SmallBundle062

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models143 : Array Nat := #[139, 787, 6931, 115]
private def witnesses143 : Array (Nat × Nat) := #[(1, 793569), (0, 796125), (0, 798519), (3, 797673), (3, 798015), (1, 800667), (2, 800667), (2, 800667)]
private theorem deletionOK143 : checkDeletionWords (h := 7) 0x1b13 models143 witnesses143 = true := by decide +kernel

private def lowerValues29_143 : Array Int := #[582299853992409043255784342400, -2555102613230177024650914432000, 500676877157019962562043372800, 84192641439810050489632012800]

private theorem valuesOK29_143 (b : Fin models143.size) : lowerValues29_143[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models143[b.val]) := by
  fin_cases b
  · exact checked29_24.symm
  · exact checked29_42.symm
  · exact checked29_50.symm
  · exact checked29_62.symm

theorem liftedValue29_143 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x1b13) = (-2775866481281875936686909408000) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x1b13 models143 witnesses143 lowerValues29_143 deletionOK143 valuesOK29_143]
  decide +kernel

private def lowerValues37_143 : Array Int := #[3802089674281500853555408473600, 1587288663038814500299594752000, 7295488224418930948961973177600, 1277062702534850554695964838400]

private theorem valuesOK37_143 (b : Fin models143.size) : lowerValues37_143[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models143[b.val]) := by
  fin_cases b
  · exact checked37_24.symm
  · exact checked37_42.symm
  · exact checked37_50.symm
  · exact checked37_62.symm

theorem liftedValue37_143 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x1b13) = (27923858528548193715025882483200) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x1b13 models143 witnesses143 lowerValues37_143 deletionOK143 valuesOK37_143]
  decide +kernel

private def lowerValues48_143 : Array Int := #[66837154013066557162593936000, 239265112443595010756960592000, 994841975989667199424832524800, 3480161703042433980688335187200]

private theorem valuesOK48_143 (b : Fin models143.size) : lowerValues48_143[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models143[b.val]) := by
  fin_cases b
  · exact checked48_24.symm
  · exact checked48_42.symm
  · exact checked48_50.symm
  · exact checked48_62.symm

theorem liftedValue48_143 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x1b13) = (9562211890977525496065444480000) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x1b13 models143 witnesses143 lowerValues48_143 deletionOK143 valuesOK48_143]
  decide +kernel

private def lowerValues49_143 : Array Int := #[-631789648196759066041196400000, 1508195689494108552928599840000, -162091121590358179904716416000, 447311990834811615885272208000]

private theorem valuesOK49_143 (b : Fin models143.size) : lowerValues49_143[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models143[b.val]) := by
  fin_cases b
  · exact checked49_24.symm
  · exact checked49_42.symm
  · exact checked49_50.symm
  · exact checked49_62.symm

theorem liftedValue49_143 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x1b13) = (2323253821083605845735918464000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x1b13 models143 witnesses143 lowerValues49_143 deletionOK143 valuesOK49_143]
  decide +kernel

private def lowerValues51_143 : Array Int := #[481017585317646282192459849600, -1064167782133998570831101376000, -46816170414889254888464524800, -110351921304740136546812918400]

private theorem valuesOK51_143 (b : Fin models143.size) : lowerValues51_143[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models143[b.val]) := by
  fin_cases b
  · exact checked51_24.symm
  · exact checked51_42.symm
  · exact checked51_50.symm
  · exact checked51_62.symm

theorem liftedValue51_143 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x1b13) = (-1480636577071963360147837939200) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x1b13 models143 witnesses143 lowerValues51_143 deletionOK143 valuesOK51_143]
  decide +kernel

end Erdos23Certificate89H7Small
