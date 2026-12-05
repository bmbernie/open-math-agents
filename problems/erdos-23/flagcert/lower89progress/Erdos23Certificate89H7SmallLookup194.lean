import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallBundle056
import Erdos23Certificate89H7SmallBundle088
import Erdos23Certificate89H7SmallBundle094

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models194 : Array Nat := #[34579, 1088275, 1050035, 39347]
private def witnesses194 : Array (Nat × Nat) := #[(0, 797871), (2, 302037), (2, 402879), (3, 466335), (3, 466677), (0, 800667), (1, 800667), (1, 800667)]
private theorem deletionOK194 : checkDeletionWords (h := 7) 0x4309b13 models194 witnesses194 = true := by decide +kernel

private def lowerValues29_194 : Array Int := #[674621929831370734835557689600, 3153308805417567592954602259200, 2752550364671477986672073001600, -899828339454399108640293792000]

private theorem valuesOK29_194 (b : Fin models194.size) : lowerValues29_194[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models194[b.val]) := by
  fin_cases b
  · exact checked29_45.symm
  · exact checked29_57.symm
  · exact checked29_88.symm
  · exact checked29_94.symm

theorem liftedValue29_194 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x4309b13) = (11361305520932034411643878316800) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x4309b13 models194 witnesses194 lowerValues29_194 deletionOK194 valuesOK29_194]
  decide +kernel

private def lowerValues37_194 : Array Int := #[6537982615882448370861870633600, 7944594998958788329095532041600, 5048605079520700636377668275200, -2278329536911473672859481356800]

private theorem valuesOK37_194 (b : Fin models194.size) : lowerValues37_194[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models194[b.val]) := by
  fin_cases b
  · exact checked37_45.symm
  · exact checked37_57.symm
  · exact checked37_88.symm
  · exact checked37_94.symm

theorem liftedValue37_194 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x4309b13) = (34505706314900927326951179187200) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x4309b13 models194 witnesses194 lowerValues37_194 deletionOK194 valuesOK37_194]
  decide +kernel

private def lowerValues48_194 : Array Int := #[267243250658997863016899193600, -3985935695516903264661500236800, -3296047469591656659992888160000, 2805422450559042916901194156800]

private theorem valuesOK48_194 (b : Fin models194.size) : lowerValues48_194[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models194[b.val]) := by
  fin_cases b
  · exact checked48_45.symm
  · exact checked48_57.symm
  · exact checked48_88.symm
  · exact checked48_94.symm

theorem liftedValue48_194 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x4309b13) = (-8418634927781038289472590092800) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x4309b13 models194 witnesses194 lowerValues48_194 deletionOK194 valuesOK48_194]
  decide +kernel

private def lowerValues49_194 : Array Int := #[669765406396875832644578208000, 742293835671138457671717984000, 327299100086031205648635504000, -614758980076105754462070960000]

private theorem valuesOK49_194 (b : Fin models194.size) : lowerValues49_194[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models194[b.val]) := by
  fin_cases b
  · exact checked49_45.symm
  · exact checked49_57.symm
  · exact checked49_88.symm
  · exact checked49_94.symm

theorem liftedValue49_194 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x4309b13) = (2249198724155879483005721472000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x4309b13 models194 witnesses194 lowerValues49_194 deletionOK194 valuesOK49_194]
  decide +kernel

private def lowerValues51_194 : Array Int := #[-973602175819259888379532454400, 384977958134167689127638278400, 423253752293611051388738870400, -365109231231080814045619497600]

private theorem valuesOK51_194 (b : Fin models194.size) : lowerValues51_194[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models194[b.val]) := by
  fin_cases b
  · exact checked51_45.symm
  · exact checked51_57.symm
  · exact checked51_88.symm
  · exact checked51_94.symm

theorem liftedValue51_194 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x4309b13) = (-1060959393245123923817549606400) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x4309b13 models194 witnesses194 lowerValues51_194 deletionOK194 valuesOK51_194]
  decide +kernel

end Erdos23Certificate89H7Small
