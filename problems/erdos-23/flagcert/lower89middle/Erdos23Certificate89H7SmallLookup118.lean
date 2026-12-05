import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle072
import Erdos23Certificate89H7SmallBundle043
import Erdos23Certificate89H7SmallBundle042
import Erdos23Certificate89H7SmallChecked030
import Erdos23Certificate89H7SmallBundle073
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallChecked046

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models118 : Array Nat := #[67659, 133195, 133259, 16523, 275, 34579, 67347]
private def witnesses118 : Array (Nat × Nat) := #[(4, 660081), (3, 748629), (2, 448743), (1, 467271), (0, 769797), (6, 800667), (6, 800667), (5, 800667)]
private theorem deletionOK118 : checkDeletionWords (h := 7) 0x408713 models118 witnesses118 = true := by decide +kernel

private def lowerValues29_118 : Array Int := #[866477646463083439724407036800, -1532056977741388617404410694400, -633518642184641007832408694400, -278307989616621319567925328000, -549377871611792701209301785600, 674621929831370734835557689600, 25712583628479413679588960000]

private theorem valuesOK29_118 (b : Fin models118.size) : lowerValues29_118[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models118[b.val]) := by
  fin_cases b
  · exact checked29_21.symm
  · exact checked29_22.symm
  · exact checked29_26.symm
  · exact checked29_30.symm
  · exact checked29_34.symm
  · exact checked29_45.symm
  · exact checked29_46.symm

theorem liftedValue29_118 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x408713) = (-1400736737603030644094903856000) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x408713 models118 witnesses118 lowerValues29_118 deletionOK118 valuesOK29_118]
  decide +kernel

private def lowerValues37_118 : Array Int := #[-14877684142488239379122125094400, -1531655957242976959384647148800, 1922743349755618590486394416000, 2345716412576554737306084220800, -1113783469065278413234571692800, 6537982615882448370861870633600, 3561814673124411597657324422400]

private theorem valuesOK37_118 (b : Fin models118.size) : lowerValues37_118[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models118[b.val]) := by
  fin_cases b
  · exact checked37_21.symm
  · exact checked37_22.symm
  · exact checked37_26.symm
  · exact checked37_30.symm
  · exact checked37_34.symm
  · exact checked37_45.symm
  · exact checked37_46.symm

theorem liftedValue37_118 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x408713) = (406948155666950142227654179200) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x408713 models118 witnesses118 lowerValues37_118 deletionOK118 valuesOK37_118]
  decide +kernel

private def lowerValues48_118 : Array Int := #[-4171730716950205635537077289600, -794477010369854439938828179200, -619262838271701873187143004800, -1043315004664060203969594624000, 1843202616262612537009889011200, 267243250658997863016899193600, 1396860221739739043392680220800]

private theorem valuesOK48_118 (b : Fin models118.size) : lowerValues48_118[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models118[b.val]) := by
  fin_cases b
  · exact checked48_21.symm
  · exact checked48_22.symm
  · exact checked48_26.symm
  · exact checked48_30.symm
  · exact checked48_34.symm
  · exact checked48_45.symm
  · exact checked48_46.symm

theorem liftedValue48_118 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x408713) = (-1724619259854733665820494451200) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x408713 models118 witnesses118 lowerValues48_118 deletionOK118 valuesOK48_118]
  decide +kernel

private def lowerValues49_118 : Array Int := #[-1974255458532953147576141040000, -1466249451903254575340185248000, -473149535352928492954962528000, 34823295502153969517684208000, 938450847811345864665959520000, 669765406396875832644578208000, 713825670052156370924099808000]

private theorem valuesOK49_118 (b : Fin models118.size) : lowerValues49_118[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models118[b.val]) := by
  fin_cases b
  · exact checked49_21.symm
  · exact checked49_22.symm
  · exact checked49_26.symm
  · exact checked49_30.symm
  · exact checked49_34.symm
  · exact checked49_45.symm
  · exact checked49_46.symm

theorem liftedValue49_118 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x408713) = (-842963555974447807194867264000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x408713 models118 witnesses118 lowerValues49_118 deletionOK118 valuesOK49_118]
  decide +kernel

private def lowerValues51_118 : Array Int := #[-296041377218255580683769782400, -292563821053431016752500006400, 859080912908330165855172940800, 264572549519112237047236099200, -356677631403199516815149606400, -973602175819259888379532454400, 211507817750897078867604825600]

private theorem valuesOK51_118 (b : Fin models118.size) : lowerValues51_118[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models118[b.val]) := by
  fin_cases b
  · exact checked51_21.symm
  · exact checked51_22.symm
  · exact checked51_26.symm
  · exact checked51_30.symm
  · exact checked51_34.symm
  · exact checked51_45.symm
  · exact checked51_46.symm

theorem liftedValue51_118 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x408713) = (-372215907564909441993333158400) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x408713 models118 witnesses118 lowerValues51_118 deletionOK118 valuesOK51_118]
  decide +kernel

end Erdos23Certificate89H7Small
