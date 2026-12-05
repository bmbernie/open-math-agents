import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallChecked046
import Erdos23Certificate89H7SmallBundle043
import Erdos23Certificate89H7SmallBundle056
import Erdos23Certificate89H7SmallBundle023
import Erdos23Certificate89H7SmallBundle073
import Erdos23Certificate89H7SmallBundle085
import Erdos23Certificate89H7SmallBundle086

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models192 : Array Nat := #[67347, 72467, 1088275, 525427, 16499, 34227, 263603]
private def witnesses192 : Array (Nat × Nat) := #[(0, 696759), (4, 748623), (3, 460503), (6, 466677), (5, 769203), (0, 800667), (1, 800667), (2, 800667)]
private theorem deletionOK192 : checkDeletionWords (h := 7) 0x509b13 models192 witnesses192 = true := by decide +kernel

private def lowerValues29_192 : Array Int := #[25712583628479413679588960000, -1950614103691281371119535404800, 3153308805417567592954602259200, -2713029819108330554182150416000, 81469256508927805599428054400, -884657665771498108819840896000, 662748323418193439233140364800]

private theorem valuesOK29_192 (b : Fin models192.size) : lowerValues29_192[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models192[b.val]) := by
  fin_cases b
  · exact checked29_46.symm
  · exact checked29_52.symm
  · exact checked29_57.symm
  · exact checked29_67.symm
  · exact checked29_74.symm
  · exact checked29_85.symm
  · exact checked29_87.symm

theorem liftedValue29_192 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x509b13) = (-1599350035969462368975178118400) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x509b13 models192 witnesses192 lowerValues29_192 deletionOK192 valuesOK29_192]
  decide +kernel

private def lowerValues37_192 : Array Int := #[3561814673124411597657324422400, -712440556809551597355047596800, 7944594998958788329095532041600, -1851786567192021352597125590400, -2069152568151576973437461443200, -2071924162632388478108785305600, -300306239161885263736687104000]

private theorem valuesOK37_192 (b : Fin models192.size) : lowerValues37_192[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models192[b.val]) := by
  fin_cases b
  · exact checked37_46.symm
  · exact checked37_52.symm
  · exact checked37_57.symm
  · exact checked37_67.symm
  · exact checked37_74.symm
  · exact checked37_85.symm
  · exact checked37_87.symm

theorem liftedValue37_192 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x509b13) = (8062614251260187859175073846400) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x509b13 models192 witnesses192 lowerValues37_192 deletionOK192 valuesOK37_192]
  decide +kernel

private def lowerValues48_192 : Array Int := #[1396860221739739043392680220800, 2431814978268489162424412198400, -3985935695516903264661500236800, -135263918076422351983604745600, -341529167579325975724980489600, -1682682179900800688691785827200, -924363832831663068770961974400]

private theorem valuesOK48_192 (b : Fin models192.size) : lowerValues48_192[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models192[b.val]) := by
  fin_cases b
  · exact checked48_46.symm
  · exact checked48_52.symm
  · exact checked48_57.symm
  · exact checked48_67.symm
  · exact checked48_74.symm
  · exact checked48_85.symm
  · exact checked48_87.symm

theorem liftedValue48_192 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x509b13) = (-1844239372157148100623060633600) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x509b13 models192 witnesses192 lowerValues48_192 deletionOK192 valuesOK48_192]
  decide +kernel

private def lowerValues49_192 : Array Int := #[713825670052156370924099808000, 326333420805437748291969072000, 742293835671138457671717984000, -215016694147189821938036832000, 469970777908572297703814160000, 812223301269081857431842720000, 154714515873643130307952896000]

private theorem valuesOK49_192 (b : Fin models192.size) : lowerValues49_192[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models192[b.val]) := by
  fin_cases b
  · exact checked49_46.symm
  · exact checked49_52.symm
  · exact checked49_57.symm
  · exact checked49_67.symm
  · exact checked49_74.symm
  · exact checked49_85.symm
  · exact checked49_87.symm

theorem liftedValue49_192 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x509b13) = (3718170497484996411317459616000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x509b13 models192 witnesses192 lowerValues49_192 deletionOK192 valuesOK49_192]
  decide +kernel

private def lowerValues51_192 : Array Int := #[211507817750897078867604825600, -278848234550177261545654108800, 384977958134167689127638278400, -607094711863225889569686604800, -276385858291072412224441545600, -750348322778144463937728595200, 1028455461234256925831166374400]

private theorem valuesOK51_192 (b : Fin models192.size) : lowerValues51_192[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models192[b.val]) := by
  fin_cases b
  · exact checked51_46.symm
  · exact checked51_52.symm
  · exact checked51_57.symm
  · exact checked51_67.symm
  · exact checked51_74.symm
  · exact checked51_85.symm
  · exact checked51_87.symm

theorem liftedValue51_192 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x509b13) = (-76228072612401254583496550400) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x509b13 models192 witnesses192 lowerValues51_192 deletionOK192 valuesOK51_192]
  decide +kernel

end Erdos23Certificate89H7Small
