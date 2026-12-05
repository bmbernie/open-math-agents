import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallChecked035
import Erdos23Certificate89H7SmallChecked044
import Erdos23Certificate89H7SmallChecked049
import Erdos23Certificate89H7SmallBundle038
import Erdos23Certificate89H7SmallBundle073

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models133 : Array Nat := #[8467, 1811, 1115923, 2163, 16499]
private def witnesses133 : Array (Nat × Nat) := #[(0, 733593), (0, 752745), (4, 762735), (4, 763035), (3, 763035), (1, 800367), (1, 800667), (2, 800667)]
private theorem deletionOK133 : checkDeletionWords (h := 7) 0x110713 models133 witnesses133 = true := by decide +kernel

private def lowerValues29_133 : Array Int := #[133560412755661979098446758400, 354234988131729372353972563200, 682506673156217943157978022400, -866279305912579178158872748800, 81469256508927805599428054400]

private theorem valuesOK29_133 (b : Fin models133.size) : lowerValues29_133[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models133[b.val]) := by
  fin_cases b
  · exact checked29_35.symm
  · exact checked29_44.symm
  · exact checked29_49.symm
  · exact checked29_69.symm
  · exact checked29_74.symm

theorem liftedValue29_133 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x110713) = (954756682036277079102800025600) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x110713 models133 witnesses133 lowerValues29_133 deletionOK133 valuesOK29_133]
  decide +kernel

private def lowerValues37_133 : Array Int := #[797613613920120477024525657600, 4900955635690986876448720953600, 7543656989636623095524107824000, -3368934975157217783710787116800, -2069152568151576973437461443200]

private theorem valuesOK37_133 (b : Fin models133.size) : lowerValues37_133[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models133[b.val]) := by
  fin_cases b
  · exact checked37_35.symm
  · exact checked37_44.symm
  · exact checked37_49.symm
  · exact checked37_69.symm
  · exact checked37_74.symm

theorem liftedValue37_133 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x110713) = (11433555377398466071884891043200) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x110713 models133 witnesses133 lowerValues37_133 deletionOK133 valuesOK37_133]
  decide +kernel

private def lowerValues48_133 : Array Int := #[-303947401700680831595448038400, -787188880721609326021022438400, 246772469647638797528259686400, 306878893393678357781504428800, -341529167579325975724980489600]

private theorem valuesOK48_133 (b : Fin models133.size) : lowerValues48_133[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models133[b.val]) := by
  fin_cases b
  · exact checked48_35.symm
  · exact checked48_44.symm
  · exact checked48_49.symm
  · exact checked48_69.symm
  · exact checked48_74.symm

theorem liftedValue48_133 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x110713) = (-2311679536961915111373137817600) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x110713 models133 witnesses133 lowerValues48_133 deletionOK133 valuesOK48_133]
  decide +kernel

private def lowerValues49_133 : Array Int := #[718563999632457588938808480000, 648093231678346454432401200000, 391365550227252111658386624000, -388099806102229107008574144000, 469970777908572297703814160000]

private theorem valuesOK49_133 (b : Fin models133.size) : lowerValues49_133[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models133[b.val]) := by
  fin_cases b
  · exact checked49_35.symm
  · exact checked49_44.symm
  · exact checked49_49.symm
  · exact checked49_69.symm
  · exact checked49_74.symm

theorem liftedValue49_133 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x110713) = (3676521762563775686799860160000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x110713 models133 witnesses133 lowerValues49_133 deletionOK133 valuesOK49_133]
  decide +kernel

private def lowerValues51_133 : Array Int := #[-570487344476278294873378771200, -374476044699813436126313212800, -411630721048957355587888646400, 434420447946039178993158451200, -276385858291072412224441545600]

private theorem valuesOK51_133 (b : Fin models133.size) : lowerValues51_133[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models133[b.val]) := by
  fin_cases b
  · exact checked51_35.symm
  · exact checked51_44.symm
  · exact checked51_49.symm
  · exact checked51_69.symm
  · exact checked51_74.symm

theorem liftedValue51_133 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x110713) = (-2419908768037246463042997254400) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x110713 models133 witnesses133 lowerValues51_133 deletionOK133 valuesOK51_133]
  decide +kernel

end Erdos23Certificate89H7Small
