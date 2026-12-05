import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle036
import Erdos23Certificate89H7SmallBundle043
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallChecked044
import Erdos23Certificate89H7SmallChecked048

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models120 : Array Nat := #[2145, 133195, 528523, 1811, 34579, 1050387]
private def witnesses120 : Array (Nat × Nat) := #[(0, 607329), (2, 345261), (2, 460509), (1, 768873), (1, 769209), (3, 800667), (5, 800667), (4, 800667)]
private theorem deletionOK120 : checkDeletionWords (h := 7) 0x4008713 models120 witnesses120 = true := by decide +kernel

private def lowerValues29_120 : Array Int := #[85170087107672567488363814400, -1532056977741388617404410694400, -654141045511679354704528992000, 354234988131729372353972563200, 674621929831370734835557689600, 582294787049009174106134044800]

private theorem valuesOK29_120 (b : Fin models120.size) : lowerValues29_120[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models120[b.val]) := by
  fin_cases b
  · exact checked29_10.symm
  · exact checked29_22.symm
  · exact checked29_29.symm
  · exact checked29_44.symm
  · exact checked29_45.symm
  · exact checked29_48.symm

theorem liftedValue29_120 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x4008713) = (-2676074254386354095433851260800) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x4008713 models120 witnesses120 lowerValues29_120 deletionOK120 valuesOK29_120]
  decide +kernel

private def lowerValues37_120 : Array Int := #[-2606307482873319156802992844800, -1531655957242976959384647148800, 1580449274097620061166790774400, 4900955635690986876448720953600, 6537982615882448370861870633600, -669285467868656232585539856000]

private theorem valuesOK37_120 (b : Fin models120.size) : lowerValues37_120[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models120[b.val]) := by
  fin_cases b
  · exact checked37_10.symm
  · exact checked37_22.symm
  · exact checked37_29.symm
  · exact checked37_44.symm
  · exact checked37_45.symm
  · exact checked37_48.symm

theorem liftedValue37_120 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x4008713) = (8260931934540746061486346137600) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x4008713 models120 witnesses120 lowerValues37_120 deletionOK120 valuesOK37_120]
  decide +kernel

private def lowerValues48_120 : Array Int := #[-1314656483899980299548200192000, -794477010369854439938828179200, 1392456492246659127518473689600, -787188880721609326021022438400, 267243250658997863016899193600, 365251955056177348555166601600]

private theorem valuesOK48_120 (b : Fin models120.size) : lowerValues48_120[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models120[b.val]) := by
  fin_cases b
  · exact checked48_10.symm
  · exact checked48_22.symm
  · exact checked48_29.symm
  · exact checked48_44.symm
  · exact checked48_45.symm
  · exact checked48_48.symm

theorem liftedValue48_120 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x4008713) = (-273391195152805038837865814400) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x4008713 models120 witnesses120 lowerValues48_120 deletionOK120 valuesOK48_120]
  decide +kernel

private def lowerValues49_120 : Array Int := #[20547522365491402567846560000, -1466249451903254575340185248000, 3790740125291144107742352000, 648093231678346454432401200000, 669765406396875832644578208000, 503286694411793857594389360000]

private theorem valuesOK49_120 (b : Fin models120.size) : lowerValues49_120[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models120[b.val]) := by
  fin_cases b
  · exact checked49_10.symm
  · exact checked49_22.symm
  · exact checked49_29.symm
  · exact checked49_44.symm
  · exact checked49_45.symm
  · exact checked49_48.symm

theorem liftedValue49_120 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x4008713) = (-1083224568703419315225670464000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x4008713 models120 witnesses120 lowerValues49_120 deletionOK120 valuesOK49_120]
  decide +kernel

private def lowerValues51_120 : Array Int := #[-143952536825986365303596985600, -292563821053431016752500006400, 125093571170958986558433609600, -374476044699813436126313212800, -973602175819259888379532454400, -540509981686145711803941840000]

private theorem valuesOK51_120 (b : Fin models120.size) : lowerValues51_120[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models120[b.val]) := by
  fin_cases b
  · exact checked51_10.symm
  · exact checked51_22.symm
  · exact checked51_29.symm
  · exact checked51_44.symm
  · exact checked51_45.symm
  · exact checked51_48.symm

theorem liftedValue51_120 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x4008713) = (-2367481238796149462001517286400) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x4008713 models120 witnesses120 lowerValues51_120 deletionOK120 valuesOK51_120]
  decide +kernel

end Erdos23Certificate89H7Small
