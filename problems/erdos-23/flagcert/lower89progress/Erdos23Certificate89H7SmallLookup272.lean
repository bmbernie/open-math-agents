import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle042
import Erdos23Certificate89H7SmallBundle038
import Erdos23Certificate89H7SmallBundle073

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models272 : Array Nat := #[1065099, 2163, 532595, 149619]
private def witnesses272 : Array (Nat × Nat) := #[(0, 612063), (0, 782139), (1, 694947), (2, 695415), (2, 800367), (1, 800625), (3, 748329), (3, 800667)]
private theorem deletionOK272 : checkDeletionWords (h := 7) 0x4024873 models272 witnesses272 = true := by decide +kernel

private def lowerValues29_272 : Array Int := #[1511856040446462533260162032000, -866279305912579178158872748800, -2274610773260036066109011049600, 1033910895007696203898375852800]

private theorem valuesOK29_272 (b : Fin models272.size) : lowerValues29_272[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models272[b.val]) := by
  fin_cases b
  · exact checked29_32.symm
  · exact checked29_69.symm
  · exact checked29_73.symm
  · exact checked29_79.symm

theorem liftedValue29_272 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x4024873) = (-1190246287436913014218691827200) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x4024873 models272 witnesses272 lowerValues29_272 deletionOK272 valuesOK29_272]
  decide +kernel

private def lowerValues37_272 : Array Int := #[-2042638031803489341105141734400, -3368934975157217783710787116800, 490032198314168576463301766400, -625702665993684145547766624000]

private theorem valuesOK37_272 (b : Fin models272.size) : lowerValues37_272[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models272[b.val]) := by
  fin_cases b
  · exact checked37_32.symm
  · exact checked37_69.symm
  · exact checked37_73.symm
  · exact checked37_79.symm

theorem liftedValue37_272 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x4024873) = (-11094486949280445387800787417600) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x4024873 models272 witnesses272 lowerValues37_272 deletionOK272 valuesOK37_272]
  decide +kernel

private def lowerValues48_272 : Array Int := #[-1661306652117309767655460636800, 306878893393678357781504428800, 761998575256432488408503731200, -2749652604329978664685901702400]

private theorem valuesOK48_272 (b : Fin models272.size) : lowerValues48_272[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models272[b.val]) := by
  fin_cases b
  · exact checked48_32.symm
  · exact checked48_69.symm
  · exact checked48_73.symm
  · exact checked48_79.symm

theorem liftedValue48_272 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x4024873) = (-6684163575594355172302708358400) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x4024873 models272 witnesses272 lowerValues48_272 deletionOK272 valuesOK48_272]
  decide +kernel

private def lowerValues49_272 : Array Int := #[-567457307525423266236519696000, -388099806102229107008574144000, -997423992502159615780353120000, -803726944710589900319025168000]

private theorem valuesOK49_272 (b : Fin models272.size) : lowerValues49_272[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models272[b.val]) := by
  fin_cases b
  · exact checked49_32.symm
  · exact checked49_69.symm
  · exact checked49_73.symm
  · exact checked49_79.symm

theorem liftedValue49_272 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x4024873) = (-5513416101680803778688944256000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x4024873 models272 witnesses272 lowerValues49_272 deletionOK272 valuesOK49_272]
  decide +kernel

private def lowerValues51_272 : Array Int := #[49678217950167832442330390400, 434420447946039178993158451200, 409239919838390372322691161600, 389479871070852015740256432000]

private theorem valuesOK51_272 (b : Fin models272.size) : lowerValues51_272[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models272[b.val]) := by
  fin_cases b
  · exact checked51_32.symm
  · exact checked51_69.symm
  · exact checked51_73.symm
  · exact checked51_79.symm

theorem liftedValue51_272 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x4024873) = (2565636913610898798996872870400) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x4024873 models272 witnesses272 lowerValues51_272 deletionOK272 valuesOK51_272]
  decide +kernel

end Erdos23Certificate89H7Small
