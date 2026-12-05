import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallChecked049
import Erdos23Certificate89H7SmallBundle043
import Erdos23Certificate89H7SmallBundle056
import Erdos23Certificate89H7SmallBundle073
import Erdos23Certificate89H7SmallBundle088
import Erdos23Certificate89H7SmallBundle098

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models196 : Array Nat := #[1115923, 72467, 1088275, 532595, 1051059, 42419, 533939]
private def witnesses196 : Array (Nat × Nat) := #[(0, 696759), (3, 345255), (4, 402591), (6, 460503), (5, 460503), (0, 800667), (1, 800667), (2, 800667)]
private theorem deletionOK196 : checkDeletionWords (h := 7) 0x8509b13 models196 witnesses196 = true := by decide +kernel

private def lowerValues29_196 : Array Int := #[682506673156217943157978022400, -1950614103691281371119535404800, 3153308805417567592954602259200, -2274610773260036066109011049600, -2805228072573916416831824112000, -137734713779324179448722176000, 1464247592174394871825318444800]

private theorem valuesOK29_196 (b : Fin models196.size) : lowerValues29_196[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models196[b.val]) := by
  fin_cases b
  · exact checked29_49.symm
  · exact checked29_52.symm
  · exact checked29_57.symm
  · exact checked29_73.symm
  · exact checked29_92.symm
  · exact checked29_99.symm
  · exact checked29_100.symm

theorem liftedValue29_196 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x8509b13) = (-1185617919400159682413215993600) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x8509b13 models196 witnesses196 lowerValues29_196 deletionOK196 valuesOK29_196]
  decide +kernel

private def lowerValues37_196 : Array Int := #[7543656989636623095524107824000, -712440556809551597355047596800, 7944594998958788329095532041600, 490032198314168576463301766400, -5270020537497303195666462096000, -724432900469507752357677427200, 3209543813310758417092282992000]

private theorem valuesOK37_196 (b : Fin models196.size) : lowerValues37_196[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models196[b.val]) := by
  fin_cases b
  · exact checked37_49.symm
  · exact checked37_52.symm
  · exact checked37_57.symm
  · exact checked37_73.symm
  · exact checked37_92.symm
  · exact checked37_99.symm
  · exact checked37_100.symm

theorem liftedValue37_196 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x8509b13) = (20024590995080598968320145328000) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x8509b13 models196 witnesses196 lowerValues37_196 deletionOK196 valuesOK37_196]
  decide +kernel

private def lowerValues48_196 : Array Int := #[246772469647638797528259686400, 2431814978268489162424412198400, -3985935695516903264661500236800, 761998575256432488408503731200, 5754820182510028022608865126400, -565426662380099880269596579200, -6755722766946630837179342476800]

private theorem valuesOK48_196 (b : Fin models196.size) : lowerValues48_196[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models196[b.val]) := by
  fin_cases b
  · exact checked48_49.symm
  · exact checked48_52.symm
  · exact checked48_57.symm
  · exact checked48_73.symm
  · exact checked48_92.symm
  · exact checked48_99.symm
  · exact checked48_100.symm

theorem liftedValue48_196 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x8509b13) = (-1864906449513406713612138864000) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x8509b13 models196 witnesses196 lowerValues48_196 deletionOK196 valuesOK48_196]
  decide +kernel

private def lowerValues49_196 : Array Int := #[391365550227252111658386624000, 326333420805437748291969072000, 742293835671138457671717984000, -997423992502159615780353120000, -1496660712762998491753979088000, 330790495691041098444336528000, -1073084742176571781175700720000]

private theorem valuesOK49_196 (b : Fin models196.size) : lowerValues49_196[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models196[b.val]) := by
  fin_cases b
  · exact checked49_49.symm
  · exact checked49_52.symm
  · exact checked49_57.symm
  · exact checked49_73.symm
  · exact checked49_92.symm
  · exact checked49_99.symm
  · exact checked49_100.symm

theorem liftedValue49_196 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x8509b13) = (-1385020594819608360985236096000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x8509b13 models196 witnesses196 lowerValues49_196 deletionOK196 valuesOK49_196]
  decide +kernel

private def lowerValues51_196 : Array Int := #[-411630721048957355587888646400, -278848234550177261545654108800, 384977958134167689127638278400, 409239919838390372322691161600, 48849371297811242632919491200, -423388394865327759225256483200, 1020389781662197358034501648000]

private theorem valuesOK51_196 (b : Fin models196.size) : lowerValues51_196[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models196[b.val]) := by
  fin_cases b
  · exact checked51_49.symm
  · exact checked51_52.symm
  · exact checked51_57.symm
  · exact checked51_73.symm
  · exact checked51_92.symm
  · exact checked51_99.symm
  · exact checked51_100.symm

theorem liftedValue51_196 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x8509b13) = (337958959419146930171062694400) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x8509b13 models196 witnesses196 lowerValues51_196 deletionOK196 valuesOK51_196]
  decide +kernel

end Erdos23Certificate89H7Small
