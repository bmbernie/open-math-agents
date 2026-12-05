import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle073
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallBundle042
import Erdos23Certificate89H7SmallBundle036
import Erdos23Certificate89H7SmallChecked044
import Erdos23Certificate89H7SmallChecked047
import Erdos23Certificate89H7SmallChecked048

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models129 : Array Nat := #[66657, 4235, 528523, 1065099, 532755, 1811, 263955, 1050387]
private def witnesses129 : Array (Nat × Nat) := #[(0, 203961), (4, 695409), (3, 774993), (1, 696843), (2, 697179), (5, 794937), (7, 800667), (6, 800667)]
private theorem deletionOK129 : checkDeletionWords (h := 7) 0x4040713 models129 witnesses129 = true := by decide +kernel

private def lowerValues29_129 : Array Int := #[582299853992409043255784342400, 537155568700823823529704710400, -654141045511679354704528992000, 1511856040446462533260162032000, -745527067576688255874957849600, 354234988131729372353972563200, 325178718279523299371892096000, 582294787049009174106134044800]

private theorem valuesOK29_129 (b : Fin models129.size) : lowerValues29_129[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models129[b.val]) := by
  fin_cases b
  · exact checked29_8.symm
  · exact checked29_27.symm
  · exact checked29_29.symm
  · exact checked29_32.symm
  · exact checked29_36.symm
  · exact checked29_44.symm
  · exact checked29_47.symm
  · exact checked29_48.symm

theorem liftedValue29_129 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x4040713) = (2493351843511589635298162947200) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x4040713 models129 witnesses129 lowerValues29_129 deletionOK129 valuesOK29_129]
  decide +kernel

private def lowerValues37_129 : Array Int := #[-316473811093875333032785728000, 351755114303051438603926579200, 1580449274097620061166790774400, -2042638031803489341105141734400, -219077445174408362500358400000, 4900955635690986876448720953600, -4220897224597142739457158489600, -669285467868656232585539856000]

private theorem valuesOK37_129 (b : Fin models129.size) : lowerValues37_129[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models129[b.val]) := by
  fin_cases b
  · exact checked37_8.symm
  · exact checked37_27.symm
  · exact checked37_29.symm
  · exact checked37_32.symm
  · exact checked37_36.symm
  · exact checked37_44.symm
  · exact checked37_47.symm
  · exact checked37_48.symm

theorem liftedValue37_129 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x4040713) = (-635211956445913632461545900800) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x4040713 models129 witnesses129 lowerValues37_129 deletionOK129 valuesOK37_129]
  decide +kernel

private def lowerValues48_129 : Array Int := #[-1786849162559231282324639164800, -349477996729480462804448611200, 1392456492246659127518473689600, -1661306652117309767655460636800, 1477595734894150442332670092800, -787188880721609326021022438400, 2011281538740326196841109289600, 365251955056177348555166601600]

private theorem valuesOK48_129 (b : Fin models129.size) : lowerValues48_129[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models129[b.val]) := by
  fin_cases b
  · exact checked48_8.symm
  · exact checked48_27.symm
  · exact checked48_29.symm
  · exact checked48_32.symm
  · exact checked48_36.symm
  · exact checked48_44.symm
  · exact checked48_47.symm
  · exact checked48_48.symm

theorem liftedValue48_129 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x4040713) = (661763028809682276441848822400) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x4040713 models129 witnesses129 lowerValues48_129 deletionOK129 valuesOK48_129]
  decide +kernel

private def lowerValues49_129 : Array Int := #[-1160407429430324955094519920000, -284028580335698554704972624000, 3790740125291144107742352000, -567457307525423266236519696000, 331211827113256034555103648000, 648093231678346454432401200000, 304404569030087604391176864000, 503286694411793857594389360000]

private theorem valuesOK49_129 (b : Fin models129.size) : lowerValues49_129[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models129[b.val]) := by
  fin_cases b
  · exact checked49_8.symm
  · exact checked49_27.symm
  · exact checked49_29.symm
  · exact checked49_32.symm
  · exact checked49_36.symm
  · exact checked49_44.symm
  · exact checked49_47.symm
  · exact checked49_48.symm

theorem liftedValue49_129 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x4040713) = (-221106254932671680955198816000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x4040713 models129 witnesses129 lowerValues49_129 deletionOK129 valuesOK49_129]
  decide +kernel

private def lowerValues51_129 : Array Int := #[481017585317646282192459849600, 342623225465358658250333904000, 125093571170958986558433609600, 49678217950167832442330390400, -784297057549357072931607936000, -374476044699813436126313212800, 333246150434043309953282284800, -540509981686145711803941840000]

private theorem valuesOK51_129 (b : Fin models129.size) : lowerValues51_129[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models129[b.val]) := by
  fin_cases b
  · exact checked51_8.symm
  · exact checked51_27.symm
  · exact checked51_29.symm
  · exact checked51_32.symm
  · exact checked51_36.symm
  · exact checked51_44.symm
  · exact checked51_47.symm
  · exact checked51_48.symm

theorem liftedValue51_129 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x4040713) = (-367624333597141151465022950400) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x4040713 models129 witnesses129 lowerValues51_129 deletionOK129 valuesOK51_129]
  decide +kernel

end Erdos23Certificate89H7Small
