import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle043
import Erdos23Certificate89H7SmallBundle088
import Erdos23Certificate89H7SmallBundle073
import Erdos23Certificate89H7SmallBundle038
import Erdos23Certificate89H7SmallBundle023

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models219 : Array Nat := #[133195, 2187, 275, 66675, 133235]
private def witnesses219 : Array (Nat × Nat) := #[(2, 537189), (1, 695415), (1, 796257), (0, 800667), (4, 800667), (4, 800667), (3, 800625), (3, 800667)]
private theorem deletionOK219 : checkDeletionWords (h := 7) 0x810473 models219 witnesses219 = true := by decide +kernel

private def lowerValues29_219 : Array Int := #[-1532056977741388617404410694400, -3424574351099560995417533760000, -549377871611792701209301785600, 193781598709935348902155766400, 224739718834462331380567948800]

private theorem valuesOK29_219 (b : Fin models219.size) : lowerValues29_219[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models219[b.val]) := by
  fin_cases b
  · exact checked29_22.symm
  · exact checked29_25.symm
  · exact checked29_34.symm
  · exact checked29_65.symm
  · exact checked29_70.symm

theorem liftedValue29_219 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x810473) = (-8093540916463507948883332569600) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x810473 models219 witnesses219 lowerValues29_219 deletionOK219 valuesOK29_219]
  decide +kernel

private def lowerValues37_219 : Array Int := #[-1531655957242976959384647148800, -5770875889663880311558727654400, -1113783469065278413234571692800, -3398540754362475539347082784000, 2581839086601794969411045337600]

private theorem valuesOK37_219 (b : Fin models219.size) : lowerValues37_219[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models219[b.val]) := by
  fin_cases b
  · exact checked37_22.symm
  · exact checked37_25.symm
  · exact checked37_34.symm
  · exact checked37_65.symm
  · exact checked37_70.symm

theorem liftedValue37_219 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x810473) = (-15820594541157377135608749043200) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x810473 models219 witnesses219 lowerValues37_219 deletionOK219 valuesOK37_219]
  decide +kernel

private def lowerValues48_219 : Array Int := #[-794477010369854439938828179200, -3374448683975942402063498880000, 1843202616262612537009889011200, -1926333555432157387863550156800, 1384438679948184314801033702400]

private theorem valuesOK48_219 (b : Fin models219.size) : lowerValues48_219[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models219[b.val]) := by
  fin_cases b
  · exact checked48_22.symm
  · exact checked48_25.symm
  · exact checked48_34.symm
  · exact checked48_65.symm
  · exact checked48_70.symm

theorem liftedValue48_219 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x810473) = (-6783961513027072853180969836800) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x810473 models219 witnesses219 lowerValues48_219 deletionOK219 valuesOK48_219]
  decide +kernel

private def lowerValues49_219 : Array Int := #[-1466249451903254575340185248000, -1539945070751477036920664160000, 938450847811345864665959520000, -325176794371911316670689392000, -335937626577089987388179472000]

private theorem valuesOK49_219 (b : Fin models219.size) : lowerValues49_219[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models219[b.val]) := by
  fin_cases b
  · exact checked49_22.symm
  · exact checked49_25.symm
  · exact checked49_34.symm
  · exact checked49_65.symm
  · exact checked49_70.symm

theorem liftedValue49_219 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x810473) = (-4929917587492865392633291776000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x810473 models219 witnesses219 lowerValues49_219 deletionOK219 valuesOK49_219]
  decide +kernel

private def lowerValues51_219 : Array Int := #[-292563821053431016752500006400, 1000110595486073056884293472000, -356677631403199516815149606400, -557253331811653260917315952000, 1018507588083758596922774121600]

private theorem valuesOK51_219 (b : Fin models219.size) : lowerValues51_219[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models219[b.val]) := by
  fin_cases b
  · exact checked51_22.symm
  · exact checked51_25.symm
  · exact checked51_34.symm
  · exact checked51_65.symm
  · exact checked51_70.symm

theorem liftedValue51_219 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x810473) = (2273488251059726252211853670400) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x810473 models219 witnesses219 lowerValues51_219 deletionOK219 valuesOK51_219]
  decide +kernel

end Erdos23Certificate89H7Small
