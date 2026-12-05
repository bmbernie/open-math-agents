import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallBundle043
import Erdos23Certificate89H7SmallChecked048
import Erdos23Certificate89H7SmallBundle023
import Erdos23Certificate89H7SmallChecked051
import Erdos23Certificate89H7SmallChecked071

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models150 : Array Nat := #[528523, 1049363, 1050387, 6931, 39699, 526451]
private def witnesses150 : Array (Nat × Nat) := #[(1, 793569), (0, 753033), (0, 769791), (5, 769755), (5, 769797), (2, 800667), (3, 800667), (4, 800667)]
private theorem deletionOK150 : checkDeletionWords (h := 7) 0x8009b13 models150 witnesses150 = true := by decide +kernel

private def lowerValues29_150 : Array Int := #[-654141045511679354704528992000, -2555102613230177024650914432000, 582294787049009174106134044800, 500676877157019962562043372800, 699491875204907883050974560000, 895355648268914974026892406400]

private theorem valuesOK29_150 (b : Fin models150.size) : lowerValues29_150[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models150[b.val]) := by
  fin_cases b
  · exact checked29_29.symm
  · exact checked29_43.symm
  · exact checked29_48.symm
  · exact checked29_50.symm
  · exact checked29_51.symm
  · exact checked29_71.symm

theorem liftedValue29_150 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x8009b13) = (-290209868304768766287035625600) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x8009b13 models150 witnesses150 lowerValues29_150 deletionOK150 valuesOK29_150]
  decide +kernel

private def lowerValues37_150 : Array Int := #[1580449274097620061166790774400, -5996671359567949331270944560000, -669285467868656232585539856000, 7295488224418930948961973177600, -1111083929317249292894754988800, -1312475001981582142722678105600]

private theorem valuesOK37_150 (b : Fin models150.size) : lowerValues37_150[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models150[b.val]) := by
  fin_cases b
  · exact checked37_29.symm
  · exact checked37_43.symm
  · exact checked37_48.symm
  · exact checked37_50.symm
  · exact checked37_51.symm
  · exact checked37_71.symm

theorem liftedValue37_150 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x8009b13) = (54396011897151929098959110400) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x8009b13 models150 witnesses150 lowerValues37_150 deletionOK150 valuesOK37_150]
  decide +kernel

private def lowerValues48_150 : Array Int := #[1392456492246659127518473689600, -304107701451196761439179936000, 365251955056177348555166601600, 994841975989667199424832524800, 1137207957409222351258488960000, -553719748353381615767264025600]

private theorem valuesOK48_150 (b : Fin models150.size) : lowerValues48_150[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models150[b.val]) := by
  fin_cases b
  · exact checked48_29.symm
  · exact checked48_43.symm
  · exact checked48_48.symm
  · exact checked48_50.symm
  · exact checked48_51.symm
  · exact checked48_71.symm

theorem liftedValue48_150 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x8009b13) = (3870667674790425161301727478400) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x8009b13 models150 witnesses150 lowerValues48_150 deletionOK150 valuesOK48_150]
  decide +kernel

private def lowerValues49_150 : Array Int := #[3790740125291144107742352000, 815712715530995008499609760000, 503286694411793857594389360000, -162091121590358179904716416000, 713365545788675549243291664000, 353593448509019607439445664000]

private theorem valuesOK49_150 (b : Fin models150.size) : lowerValues49_150[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models150[b.val]) := by
  fin_cases b
  · exact checked49_29.symm
  · exact checked49_43.symm
  · exact checked49_48.symm
  · exact checked49_50.symm
  · exact checked49_51.symm
  · exact checked49_71.symm

theorem liftedValue49_150 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x8009b13) = (2585042211409727738526950400000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x8009b13 models150 witnesses150 lowerValues49_150 deletionOK150 valuesOK49_150]
  decide +kernel

private def lowerValues51_150 : Array Int := #[125093571170958986558433609600, -1064167782133998570831101376000, -540509981686145711803941840000, -46816170414889254888464524800, 386808441409773653673294460800, 265751188234251636228535238400]

private theorem valuesOK51_150 (b : Fin models150.size) : lowerValues51_150[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models150[b.val]) := by
  fin_cases b
  · exact checked51_29.symm
  · exact checked51_43.symm
  · exact checked51_48.symm
  · exact checked51_50.symm
  · exact checked51_51.symm
  · exact checked51_71.symm

theorem liftedValue51_150 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x8009b13) = (-482995974014838638276275584000) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x8009b13 models150 witnesses150 lowerValues51_150 deletionOK150 valuesOK51_150]
  decide +kernel

end Erdos23Certificate89H7Small
