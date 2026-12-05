import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle031
import Erdos23Certificate89H7SmallChecked024
import Erdos23Certificate89H7SmallBundle042
import Erdos23Certificate89H7SmallChecked030
import Erdos23Certificate89H7SmallBundle038
import Erdos23Certificate89H7SmallBundle023

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models220 : Array Nat := #[2123, 139, 133259, 16523, 66675, 263283, 133235]
private def witnesses220 : Array (Nat × Nat) := #[(1, 535131), (3, 695415), (2, 782139), (0, 800667), (6, 785961), (6, 785961), (5, 800667), (4, 800667)]
private theorem deletionOK220 : checkDeletionWords (h := 7) 0x1010473 models220 witnesses220 = true := by decide +kernel

private def lowerValues29_220 : Array Int := #[1207433914341362645620692240000, 582299853992409043255784342400, -633518642184641007832408694400, -278307989616621319567925328000, 193781598709935348902155766400, 406156564918313044072132896000, 224739718834462331380567948800]

private theorem valuesOK29_220 (b : Fin models220.size) : lowerValues29_220[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models220[b.val]) := by
  fin_cases b
  · exact checked29_20.symm
  · exact checked29_24.symm
  · exact checked29_26.symm
  · exact checked29_30.symm
  · exact checked29_65.symm
  · exact checked29_66.symm
  · exact checked29_70.symm

theorem liftedValue29_220 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x1010473) = (1927324737829682417211567120000) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x1010473 models220 witnesses220 lowerValues29_220 deletionOK220 valuesOK29_220]
  decide +kernel

private def lowerValues37_220 : Array Int := #[-3479593897784324736403508505600, 3802089674281500853555408473600, 1922743349755618590486394416000, 2345716412576554737306084220800, -3398540754362475539347082784000, -3595711437885415116479067964800, 2581839086601794969411045337600]

private theorem valuesOK37_220 (b : Fin models220.size) : lowerValues37_220[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models220[b.val]) := by
  fin_cases b
  · exact checked37_20.symm
  · exact checked37_24.symm
  · exact checked37_26.symm
  · exact checked37_30.symm
  · exact checked37_65.symm
  · exact checked37_66.symm
  · exact checked37_70.symm

theorem liftedValue37_220 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x1010473) = (2760381519785048727940318531200) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x1010473 models220 witnesses220 lowerValues37_220 deletionOK220 valuesOK37_220]
  decide +kernel

private def lowerValues48_220 : Array Int := #[-351967291824817980059998233600, 66837154013066557162593936000, -619262838271701873187143004800, -1043315004664060203969594624000, -1926333555432157387863550156800, -314302408559858035209015446400, 1384438679948184314801033702400]

private theorem valuesOK48_220 (b : Fin models220.size) : lowerValues48_220[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models220[b.val]) := by
  fin_cases b
  · exact checked48_20.symm
  · exact checked48_24.symm
  · exact checked48_26.symm
  · exact checked48_30.symm
  · exact checked48_65.symm
  · exact checked48_66.symm
  · exact checked48_70.symm

theorem liftedValue48_220 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x1010473) = (-1419466584843160293524640124800) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x1010473 models220 witnesses220 lowerValues48_220 deletionOK220 valuesOK48_220]
  decide +kernel

private def lowerValues49_220 : Array Int := #[-230490187273820344182615072000, -631789648196759066041196400000, -473149535352928492954962528000, 34823295502153969517684208000, -325176794371911316670689392000, 1778605589226874147677386064000, -335937626577089987388179472000]

private theorem valuesOK49_220 (b : Fin models220.size) : lowerValues49_220[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models220[b.val]) := by
  fin_cases b
  · exact checked49_20.symm
  · exact checked49_24.symm
  · exact checked49_26.symm
  · exact checked49_30.symm
  · exact checked49_65.symm
  · exact checked49_66.symm
  · exact checked49_70.symm

theorem liftedValue49_220 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x1010473) = (-519052533620571077430752064000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x1010473 models220 witnesses220 lowerValues49_220 deletionOK220 valuesOK49_220]
  decide +kernel

private def lowerValues51_220 : Array Int := #[-461628994956636314078941824000, 481017585317646282192459849600, 859080912908330165855172940800, 264572549519112237047236099200, -557253331811653260917315952000, 22090275217732614886461283200, 1018507588083758596922774121600]

private theorem valuesOK51_220 (b : Fin models220.size) : lowerValues51_220[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models220[b.val]) := by
  fin_cases b
  · exact checked51_20.symm
  · exact checked51_24.symm
  · exact checked51_26.symm
  · exact checked51_30.symm
  · exact checked51_65.symm
  · exact checked51_66.symm
  · exact checked51_70.symm

theorem liftedValue51_220 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x1010473) = (2644894172362048918830620640000) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x1010473 models220 witnesses220 lowerValues51_220 deletionOK220 valuesOK51_220]
  decide +kernel

end Erdos23Certificate89H7Small
