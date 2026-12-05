import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle017

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models183 : Array Nat := #[301843]
private def witnesses183 : Array (Nat × Nat) := #[(0, 203199), (0, 304335), (0, 364695), (0, 383847), (0, 301749), (0, 223527), (0, 108621), (0, 800667)]
private theorem deletionOK183 : checkDeletionWords (h := 7) 0xe049b13 models183 witnesses183 = true := by decide +kernel

private def lowerValues29_183 : Array Int := #[1892720181681372019546603756800]

private theorem valuesOK29_183 (b : Fin models183.size) : lowerValues29_183[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models183[b.val]) := by
  fin_cases b
  · exact checked29_55.symm

theorem liftedValue29_183 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0xe049b13) = (15141761453450976156372830054400) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0xe049b13 models183 witnesses183 lowerValues29_183 deletionOK183 valuesOK29_183]
  decide +kernel

private def lowerValues37_183 : Array Int := #[2412037028671119280051675084800]

private theorem valuesOK37_183 (b : Fin models183.size) : lowerValues37_183[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models183[b.val]) := by
  fin_cases b
  · exact checked37_55.symm

theorem liftedValue37_183 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0xe049b13) = (19296296229368954240413400678400) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0xe049b13 models183 witnesses183 lowerValues37_183 deletionOK183 valuesOK37_183]
  decide +kernel

private def lowerValues48_183 : Array Int := #[-685447948929108513493101187200]

private theorem valuesOK48_183 (b : Fin models183.size) : lowerValues48_183[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models183[b.val]) := by
  fin_cases b
  · exact checked48_55.symm

theorem liftedValue48_183 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0xe049b13) = (-5483583591432868107944809497600) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0xe049b13 models183 witnesses183 lowerValues48_183 deletionOK183 valuesOK48_183]
  decide +kernel

private def lowerValues49_183 : Array Int := #[-93168170110890296263971360000]

private theorem valuesOK49_183 (b : Fin models183.size) : lowerValues49_183[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models183[b.val]) := by
  fin_cases b
  · exact checked49_55.symm

theorem liftedValue49_183 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0xe049b13) = (-745345360887122370111770880000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0xe049b13 models183 witnesses183 lowerValues49_183 deletionOK183 valuesOK49_183]
  decide +kernel

private def lowerValues51_183 : Array Int := #[565107310854620666759713363200]

private theorem valuesOK51_183 (b : Fin models183.size) : lowerValues51_183[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models183[b.val]) := by
  fin_cases b
  · exact checked51_55.symm

theorem liftedValue51_183 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0xe049b13) = (4520858486836965334077706905600) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0xe049b13 models183 witnesses183 lowerValues51_183 deletionOK183 valuesOK51_183]
  decide +kernel

end Erdos23Certificate89H7Small
