import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallBundle023
import Erdos23Certificate89H7SmallBundle073
import Erdos23Certificate89H7SmallBundle038

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models270 : Array Nat := #[528523, 133235, 16499, 149619]
private def witnesses270 : Array (Nat × Nat) := #[(0, 448695), (0, 580455), (2, 695115), (2, 796257), (1, 669987), (1, 785619), (3, 785961), (3, 800667)]
private theorem deletionOK270 : checkDeletionWords (h := 7) 0x1024873 models270 witnesses270 = true := by decide +kernel

private def lowerValues29_270 : Array Int := #[-654141045511679354704528992000, 224739718834462331380567948800, 81469256508927805599428054400, 1033910895007696203898375852800]

private theorem valuesOK29_270 (b : Fin models270.size) : lowerValues29_270[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models270[b.val]) := by
  fin_cases b
  · exact checked29_29.symm
  · exact checked29_70.symm
  · exact checked29_74.symm
  · exact checked29_79.symm

theorem liftedValue29_270 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x1024873) = (1371957649678813972347685728000) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x1024873 models270 witnesses270 lowerValues29_270 deletionOK270 valuesOK29_270]
  decide +kernel

private def lowerValues37_270 : Array Int := #[1580449274097620061166790774400, 2581839086601794969411045337600, -2069152568151576973437461443200, -625702665993684145547766624000]

private theorem valuesOK37_270 (b : Fin models270.size) : lowerValues37_270[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models270[b.val]) := by
  fin_cases b
  · exact checked37_29.symm
  · exact checked37_70.symm
  · exact checked37_74.symm
  · exact checked37_79.symm

theorem liftedValue37_270 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x1024873) = (2934866253108307823185216089600) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x1024873 models270 witnesses270 lowerValues37_270 deletionOK270 valuesOK37_270]
  decide +kernel

private def lowerValues48_270 : Array Int := #[1392456492246659127518473689600, 1384438679948184314801033702400, -341529167579325975724980489600, -2749652604329978664685901702400]

private theorem valuesOK48_270 (b : Fin models270.size) : lowerValues48_270[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models270[b.val]) := by
  fin_cases b
  · exact checked48_29.symm
  · exact checked48_70.symm
  · exact checked48_74.symm
  · exact checked48_79.symm

theorem liftedValue48_270 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x1024873) = (-628573199428922396182749600000) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x1024873 models270 witnesses270 lowerValues48_270 deletionOK270 valuesOK48_270]
  decide +kernel

private def lowerValues49_270 : Array Int := #[3790740125291144107742352000, -335937626577089987388179472000, 469970777908572297703814160000, -803726944710589900319025168000]

private theorem valuesOK49_270 (b : Fin models270.size) : lowerValues49_270[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models270[b.val]) := by
  fin_cases b
  · exact checked49_29.symm
  · exact checked49_70.symm
  · exact checked49_74.symm
  · exact checked49_79.symm

theorem liftedValue49_270 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x1024873) = (-1331806106507632891791296256000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x1024873 models270 witnesses270 lowerValues49_270 deletionOK270 valuesOK49_270]
  decide +kernel

private def lowerValues51_270 : Array Int := #[125093571170958986558433609600, 1018507588083758596922774121600, -276385858291072412224441545600, 389479871070852015740256432000]

private theorem valuesOK51_270 (b : Fin models270.size) : lowerValues51_270[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models270[b.val]) := by
  fin_cases b
  · exact checked51_29.symm
  · exact checked51_70.symm
  · exact checked51_74.symm
  · exact checked51_79.symm

theorem liftedValue51_270 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x1024873) = (2513390344068994373994045235200) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x1024873 models270 witnesses270 lowerValues51_270 deletionOK270 valuesOK51_270]
  decide +kernel

end Erdos23Certificate89H7Small
