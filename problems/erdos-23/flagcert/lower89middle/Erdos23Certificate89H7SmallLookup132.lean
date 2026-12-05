import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle036
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallBundle043
import Erdos23Certificate89H7SmallChecked044
import Erdos23Certificate89H7SmallChecked048

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models132 : Array Nat := #[133217, 528523, 532755, 1049363, 1811, 1050387]
private def witnesses132 : Array (Nat × Nat) := #[(0, 724341), (2, 752745), (2, 769209), (1, 768789), (1, 769083), (3, 800667), (4, 800667), (5, 800667)]
private theorem deletionOK132 : checkDeletionWords (h := 7) 0x8100713 models132 witnesses132 = true := by decide +kernel

private def lowerValues29_132 : Array Int := #[85170087107672567488363814400, -654141045511679354704528992000, -745527067576688255874957849600, -2555102613230177024650914432000, 354234988131729372353972563200, 582294787049009174106134044800]

private theorem valuesOK29_132 (b : Fin models132.size) : lowerValues29_132[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models132[b.val]) := by
  fin_cases b
  · exact checked29_11.symm
  · exact checked29_29.symm
  · exact checked29_36.symm
  · exact checked29_43.symm
  · exact checked29_44.symm
  · exact checked29_48.symm

theorem liftedValue29_132 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x8100713) = (-4332738977118501131861417692800) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x8100713 models132 witnesses132 lowerValues29_132 deletionOK132 valuesOK29_132]
  decide +kernel

private def lowerValues37_132 : Array Int := #[2796734026247208897002277801600, 1580449274097620061166790774400, -219077445174408362500358400000, -5996671359567949331270944560000, 4900955635690986876448720953600, -669285467868656232585539856000]

private theorem valuesOK37_132 (b : Fin models132.size) : lowerValues37_132[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models132[b.val]) := by
  fin_cases b
  · exact checked37_11.symm
  · exact checked37_29.symm
  · exact checked37_36.symm
  · exact checked37_43.symm
  · exact checked37_44.symm
  · exact checked37_48.symm

theorem liftedValue37_132 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x8100713) = (3754476492348013606927379088000) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x8100713 models132 witnesses132 lowerValues37_132 deletionOK132 valuesOK37_132]
  decide +kernel

private def lowerValues48_132 : Array Int := #[60636268888534370129660284800, 1392456492246659127518473689600, 1477595734894150442332670092800, -304107701451196761439179936000, -787188880721609326021022438400, 365251955056177348555166601600]

private theorem valuesOK48_132 (b : Fin models132.size) : lowerValues48_132[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models132[b.val]) := by
  fin_cases b
  · exact checked48_11.symm
  · exact checked48_29.symm
  · exact checked48_36.symm
  · exact checked48_43.symm
  · exact checked48_44.symm
  · exact checked48_48.symm

theorem liftedValue48_132 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x8100713) = (5074696096053524770926912076800) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x8100713 models132 witnesses132 lowerValues48_132 deletionOK132 valuesOK48_132]
  decide +kernel

private def lowerValues49_132 : Array Int := #[-94627861314955948089522720000, 3790740125291144107742352000, 331211827113256034555103648000, 815712715530995008499609760000, 648093231678346454432401200000, 503286694411793857594389360000]

private theorem valuesOK49_132 (b : Fin models132.size) : lowerValues49_132[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models132[b.val]) := by
  fin_cases b
  · exact checked49_11.symm
  · exact checked49_29.symm
  · exact checked49_36.symm
  · exact checked49_43.symm
  · exact checked49_44.symm
  · exact checked49_48.symm

theorem liftedValue49_132 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x8100713) = (2542469914783273729762569600000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x8100713 models132 witnesses132 lowerValues49_132 deletionOK132 valuesOK49_132]
  decide +kernel

private def lowerValues51_132 : Array Int := #[-101734937712938604284467488000, 125093571170958986558433609600, -784297057549357072931607936000, -1064167782133998570831101376000, -374476044699813436126313212800, -540509981686145711803941840000]

private theorem valuesOK51_132 (b : Fin models132.size) : lowerValues51_132[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models132[b.val]) := by
  fin_cases b
  · exact checked51_11.symm
  · exact checked51_29.symm
  · exact checked51_36.symm
  · exact checked51_43.symm
  · exact checked51_44.symm
  · exact checked51_48.symm

theorem liftedValue51_132 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x8100713) = (-3399295718989692495792172569600) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x8100713 models132 witnesses132 lowerValues51_132 deletionOK132 valuesOK51_132]
  decide +kernel

end Erdos23Certificate89H7Small
