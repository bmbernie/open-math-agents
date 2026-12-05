import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallChecked048
import Erdos23Certificate89H7SmallBundle023
import Erdos23Certificate89H7SmallBundle056
import Erdos23Certificate89H7SmallBundle073
import Erdos23Certificate89H7SmallBundle086

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models195 : Array Nat := #[1050387, 6931, 1088275, 532595, 263603]
private def witnesses195 : Array (Nat × Nat) := #[(0, 797871), (3, 345255), (3, 460503), (4, 760629), (4, 763029), (0, 800667), (1, 800667), (2, 800667)]
private theorem deletionOK195 : checkDeletionWords (h := 7) 0x8109b13 models195 witnesses195 = true := by decide +kernel

private def lowerValues29_195 : Array Int := #[582294787049009174106134044800, 500676877157019962562043372800, 3153308805417567592954602259200, -2274610773260036066109011049600, 662748323418193439233140364800]

private theorem valuesOK29_195 (b : Fin models195.size) : lowerValues29_195[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models195[b.val]) := by
  fin_cases b
  · exact checked29_48.symm
  · exact checked29_50.symm
  · exact checked29_57.symm
  · exact checked29_73.symm
  · exact checked29_87.symm

theorem liftedValue29_195 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x8109b13) = (1594850356988920649977172352000) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x8109b13 models195 witnesses195 lowerValues29_195 deletionOK195 valuesOK29_195]
  decide +kernel

private def lowerValues37_195 : Array Int := #[-669285467868656232585539856000, 7295488224418930948961973177600, 7944594998958788329095532041600, 490032198314168576463301766400, -300306239161885263736687104000]

private theorem valuesOK37_195 (b : Fin models195.size) : lowerValues37_195[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models195[b.val]) := by
  fin_cases b
  · exact checked37_48.symm
  · exact checked37_50.symm
  · exact checked37_57.symm
  · exact checked37_73.symm
  · exact checked37_87.symm

theorem liftedValue37_195 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x8109b13) = (14280964205944973438339654832000) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x8109b13 models195 witnesses195 lowerValues37_195 deletionOK195 valuesOK37_195]
  decide +kernel

private def lowerValues48_195 : Array Int := #[365251955056177348555166601600, 994841975989667199424832524800, -3985935695516903264661500236800, 761998575256432488408503731200, -924363832831663068770961974400]

private theorem valuesOK48_195 (b : Fin models195.size) : lowerValues48_195[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models195[b.val]) := by
  fin_cases b
  · exact checked48_48.symm
  · exact checked48_50.symm
  · exact checked48_57.symm
  · exact checked48_73.symm
  · exact checked48_87.symm

theorem liftedValue48_195 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x8109b13) = (-2585320324565342528851250995200) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x8109b13 models195 witnesses195 lowerValues48_195 deletionOK195 valuesOK48_195]
  decide +kernel

private def lowerValues49_195 : Array Int := #[503286694411793857594389360000, -162091121590358179904716416000, 742293835671138457671717984000, -997423992502159615780353120000, 154714515873643130307952896000]

private theorem valuesOK49_195 (b : Fin models195.size) : lowerValues49_195[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models195[b.val]) := by
  fin_cases b
  · exact checked49_48.symm
  · exact checked49_50.symm
  · exact checked49_57.symm
  · exact checked49_73.symm
  · exact checked49_87.symm

theorem liftedValue49_195 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x8109b13) = (-98642850352664977989020160000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x8109b13 models195 witnesses195 lowerValues49_195 deletionOK195 valuesOK49_195]
  decide +kernel

private def lowerValues51_195 : Array Int := #[-540509981686145711803941840000, -46816170414889254888464524800, 384977958134167689127638278400, 409239919838390372322691161600, 1028455461234256925831166374400]

private theorem valuesOK51_195 (b : Fin models195.size) : lowerValues51_195[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models195[b.val]) := by
  fin_cases b
  · exact checked51_48.symm
  · exact checked51_50.symm
  · exact checked51_57.symm
  · exact checked51_73.symm
  · exact checked51_87.symm

theorem liftedValue51_195 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x8109b13) = (2132532586492281606939005145600) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x8109b13 models195 witnesses195 lowerValues51_195 deletionOK195 valuesOK51_195]
  decide +kernel

end Erdos23Certificate89H7Small
