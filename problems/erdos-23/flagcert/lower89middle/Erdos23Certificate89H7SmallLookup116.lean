import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle031
import Erdos23Certificate89H7SmallChecked030
import Erdos23Certificate89H7SmallBundle036
import Erdos23Certificate89H7SmallChecked044
import Erdos23Certificate89H7SmallBundle029

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models116 : Array Nat := #[2123, 16523, 19, 1811, 34579]
private def witnesses116 : Array (Nat × Nat) := #[(2, 799899), (1, 748629), (1, 763035), (0, 769755), (0, 769797), (3, 800667), (3, 800667), (4, 800667)]
private theorem deletionOK116 : checkDeletionWords (h := 7) 0x8713 models116 witnesses116 = true := by decide +kernel

private def lowerValues29_116 : Array Int := #[1207433914341362645620692240000, -278307989616621319567925328000, 85170087107672567488363814400, 354234988131729372353972563200, 674621929831370734835557689600]

private theorem valuesOK29_116 (b : Fin models116.size) : lowerValues29_116[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models116[b.val]) := by
  fin_cases b
  · exact checked29_20.symm
  · exact checked29_30.symm
  · exact checked29_33.symm
  · exact checked29_44.symm
  · exact checked29_45.symm

theorem liftedValue29_116 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x8713) = (3326513842651984699137400454400) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x8713 models116 witnesses116 lowerValues29_116 deletionOK116 valuesOK29_116]
  decide +kernel

private def lowerValues37_116 : Array Int := #[-3479593897784324736403508505600, 2345716412576554737306084220800, -2287191339816260421765118867200, 4900955635690986876448720953600, 6537982615882448370861870633600]

private theorem valuesOK37_116 (b : Fin models116.size) : lowerValues37_116[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models116[b.val]) := by
  fin_cases b
  · exact checked37_20.symm
  · exact checked37_30.symm
  · exact checked37_33.symm
  · exact checked37_44.symm
  · exact checked37_45.symm

theorem liftedValue37_116 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x8713) = (11784947577032621703799345104000) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x8713 models116 witnesses116 lowerValues37_116 deletionOK116 valuesOK37_116]
  decide +kernel

private def lowerValues48_116 : Array Int := #[-351967291824817980059998233600, -1043315004664060203969594624000, 610090317556186784777428953600, -787188880721609326021022438400, 267243250658997863016899193600]

private theorem valuesOK48_116 (b : Fin models116.size) : lowerValues48_116[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models116[b.val]) := by
  fin_cases b
  · exact checked48_20.symm
  · exact checked48_30.symm
  · exact checked48_33.symm
  · exact checked48_44.symm
  · exact checked48_45.symm

theorem liftedValue48_116 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x8713) = (-3487608786205790372306902444800) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x8713 models116 witnesses116 lowerValues48_116 deletionOK116 valuesOK48_116]
  decide +kernel

private def lowerValues49_116 : Array Int := #[-230490187273820344182615072000, 34823295502153969517684208000, 779544072752310803646944928000, 648093231678346454432401200000, 669765406396875832644578208000]

private theorem valuesOK49_116 (b : Fin models116.size) : lowerValues49_116[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models116[b.val]) := by
  fin_cases b
  · exact checked49_20.symm
  · exact checked49_30.symm
  · exact checked49_33.symm
  · exact checked49_44.symm
  · exact checked49_45.symm

theorem liftedValue49_116 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x8713) = (2354162158962546795826463808000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x8713 models116 witnesses116 lowerValues49_116 deletionOK116 valuesOK49_116]
  decide +kernel

private def lowerValues51_116 : Array Int := #[-461628994956636314078941824000, 264572549519112237047236099200, -143952536825986365303596985600, -374476044699813436126313212800, -973602175819259888379532454400]

private theorem valuesOK51_116 (b : Fin models116.size) : lowerValues51_116[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models116[b.val]) := by
  fin_cases b
  · exact checked51_20.symm
  · exact checked51_30.symm
  · exact checked51_33.symm
  · exact checked51_44.symm
  · exact checked51_45.symm

theorem liftedValue51_116 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x8713) = (-2260619692919921279999167315200) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x8713 models116 witnesses116 lowerValues51_116 deletionOK116 valuesOK51_116]
  decide +kernel

end Erdos23Certificate89H7Small
