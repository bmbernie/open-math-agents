import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallChecked035
import Erdos23Certificate89H7SmallChecked046
import Erdos23Certificate89H7SmallChecked049
import Erdos23Certificate89H7SmallBundle038
import Erdos23Certificate89H7SmallBundle023
import Erdos23Certificate89H7SmallChecked071

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models134 : Array Nat := #[528523, 8467, 34579, 67347, 1115923, 66675, 525427, 526451]
private def witnesses134 : Array (Nat × Nat) := #[(1, 733593), (0, 328797), (7, 460209), (6, 460509), (5, 460509), (3, 699825), (2, 800667), (4, 800667)]
private theorem deletionOK134 : checkDeletionWords (h := 7) 0x310713 models134 witnesses134 = true := by decide +kernel

private def lowerValues29_134 : Array Int := #[-654141045511679354704528992000, 133560412755661979098446758400, 674621929831370734835557689600, 25712583628479413679588960000, 682506673156217943157978022400, 193781598709935348902155766400, -2713029819108330554182150416000, 895355648268914974026892406400]

private theorem valuesOK29_134 (b : Fin models134.size) : lowerValues29_134[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models134[b.val]) := by
  fin_cases b
  · exact checked29_29.symm
  · exact checked29_35.symm
  · exact checked29_45.symm
  · exact checked29_46.symm
  · exact checked29_49.symm
  · exact checked29_65.symm
  · exact checked29_67.symm
  · exact checked29_71.symm

theorem liftedValue29_134 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x310713) = (-761632018269429515186059804800) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x310713 models134 witnesses134 lowerValues29_134 deletionOK134 valuesOK29_134]
  decide +kernel

private def lowerValues37_134 : Array Int := #[1580449274097620061166790774400, 797613613920120477024525657600, 6537982615882448370861870633600, 3561814673124411597657324422400, 7543656989636623095524107824000, -3398540754362475539347082784000, -1851786567192021352597125590400, -1312475001981582142722678105600]

private theorem valuesOK37_134 (b : Fin models134.size) : lowerValues37_134[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models134[b.val]) := by
  fin_cases b
  · exact checked37_29.symm
  · exact checked37_35.symm
  · exact checked37_45.symm
  · exact checked37_46.symm
  · exact checked37_49.symm
  · exact checked37_65.symm
  · exact checked37_67.symm
  · exact checked37_71.symm

theorem liftedValue37_134 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x310713) = (13458714843125144567567732832000) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x310713 models134 witnesses134 lowerValues37_134 deletionOK134 valuesOK37_134]
  decide +kernel

private def lowerValues48_134 : Array Int := #[1392456492246659127518473689600, -303947401700680831595448038400, 267243250658997863016899193600, 1396860221739739043392680220800, 246772469647638797528259686400, -1926333555432157387863550156800, -135263918076422351983604745600, -553719748353381615767264025600]

private theorem valuesOK48_134 (b : Fin models134.size) : lowerValues48_134[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models134[b.val]) := by
  fin_cases b
  · exact checked48_29.symm
  · exact checked48_35.symm
  · exact checked48_45.symm
  · exact checked48_46.symm
  · exact checked48_49.symm
  · exact checked48_65.symm
  · exact checked48_67.symm
  · exact checked48_71.symm

theorem liftedValue48_134 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x310713) = (384067810730392644246445824000) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x310713 models134 witnesses134 lowerValues48_134 deletionOK134 valuesOK48_134]
  decide +kernel

private def lowerValues49_134 : Array Int := #[3790740125291144107742352000, 718563999632457588938808480000, 669765406396875832644578208000, 713825670052156370924099808000, 391365550227252111658386624000, -325176794371911316670689392000, -215016694147189821938036832000, 353593448509019607439445664000]

private theorem valuesOK49_134 (b : Fin models134.size) : lowerValues49_134[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models134[b.val]) := by
  fin_cases b
  · exact checked49_29.symm
  · exact checked49_35.symm
  · exact checked49_45.symm
  · exact checked49_46.symm
  · exact checked49_49.symm
  · exact checked49_65.symm
  · exact checked49_67.symm
  · exact checked49_71.symm

theorem liftedValue49_134 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x310713) = (2310711326423951517104334912000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x310713 models134 witnesses134 lowerValues49_134 deletionOK134 valuesOK49_134]
  decide +kernel

private def lowerValues51_134 : Array Int := #[125093571170958986558433609600, -570487344476278294873378771200, -973602175819259888379532454400, 211507817750897078867604825600, -411630721048957355587888646400, -557253331811653260917315952000, -607094711863225889569686604800, 265751188234251636228535238400]

private theorem valuesOK51_134 (b : Fin models134.size) : lowerValues51_134[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models134[b.val]) := by
  fin_cases b
  · exact checked51_29.symm
  · exact checked51_35.symm
  · exact checked51_45.symm
  · exact checked51_46.symm
  · exact checked51_49.symm
  · exact checked51_65.symm
  · exact checked51_67.symm
  · exact checked51_71.symm

theorem liftedValue51_134 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x310713) = (-2517715707863266987673228755200) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x310713 models134 witnesses134 lowerValues51_134 deletionOK134 valuesOK51_134]
  decide +kernel

end Erdos23Certificate89H7Small
