import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle031
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallChecked071
import Erdos23Certificate89H7SmallBundle073

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models245 : Array Nat := #[526433, 528523, 526451, 16499]
private def witnesses245 : Array (Nat × Nat) := #[(0, 734181), (0, 631323), (1, 697173), (1, 800373), (3, 699525), (3, 800667), (2, 785961), (2, 800667)]
private theorem deletionOK245 : checkDeletionWords (h := 7) 0x4080873 models245 witnesses245 = true := by decide +kernel

private def lowerValues29_245 : Array Int := #[-549377871611792701209301785600, -654141045511679354704528992000, 895355648268914974026892406400, 81469256508927805599428054400]

private theorem valuesOK29_245 (b : Fin models245.size) : lowerValues29_245[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models245[b.val]) := by
  fin_cases b
  · exact checked29_12.symm
  · exact checked29_29.symm
  · exact checked29_71.symm
  · exact checked29_74.symm

theorem liftedValue29_245 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x4080873) = (-453388024691258552575020633600) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x4080873 models245 witnesses245 lowerValues29_245 deletionOK245 valuesOK29_245]
  decide +kernel

private def lowerValues37_245 : Array Int := #[-5412034325883229969026681532800, 1580449274097620061166790774400, -1312475001981582142722678105600, -2069152568151576973437461443200]

private theorem valuesOK37_245 (b : Fin models245.size) : lowerValues37_245[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models245[b.val]) := by
  fin_cases b
  · exact checked37_12.symm
  · exact checked37_29.symm
  · exact checked37_71.symm
  · exact checked37_74.symm

theorem liftedValue37_245 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x4080873) = (-14426425243837538048040060614400) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x4080873 models245 witnesses245 lowerValues37_245 deletionOK245 valuesOK37_245]
  decide +kernel

private def lowerValues48_245 : Array Int := #[1064325964555999968013556534400, 1392456492246659127518473689600, -553719748353381615767264025600, -341529167579325975724980489600]

private theorem valuesOK48_245 (b : Fin models245.size) : lowerValues48_245[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models245[b.val]) := by
  fin_cases b
  · exact checked48_12.symm
  · exact checked48_29.symm
  · exact checked48_71.symm
  · exact checked48_74.symm

theorem liftedValue48_245 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x4080873) = (3123067081739903008079571417600) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x4080873 models245 witnesses245 lowerValues48_245 deletionOK245 valuesOK48_245]
  decide +kernel

private def lowerValues49_245 : Array Int := #[15589104694978808211194592000, 3790740125291144107742352000, 353593448509019607439445664000, 469970777908572297703814160000]

private theorem valuesOK49_245 (b : Fin models245.size) : lowerValues49_245[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models245[b.val]) := by
  fin_cases b
  · exact checked49_12.symm
  · exact checked49_29.symm
  · exact checked49_71.symm
  · exact checked49_74.symm

theorem liftedValue49_245 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x4080873) = (1685888142475723714924393536000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x4080873 models245 witnesses245 lowerValues49_245 deletionOK245 valuesOK49_245]
  decide +kernel

private def lowerValues51_245 : Array Int := #[-356677631403199516815149606400, 125093571170958986558433609600, 265751188234251636228535238400, -276385858291072412224441545600]

private theorem valuesOK51_245 (b : Fin models245.size) : lowerValues51_245[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models245[b.val]) := by
  fin_cases b
  · exact checked51_12.symm
  · exact checked51_29.symm
  · exact checked51_71.symm
  · exact checked51_74.symm

theorem liftedValue51_245 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x4080873) = (-484437460578122612505244608000) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x4080873 models245 witnesses245 lowerValues51_245 deletionOK245 valuesOK51_245]
  decide +kernel

end Erdos23Certificate89H7Small
