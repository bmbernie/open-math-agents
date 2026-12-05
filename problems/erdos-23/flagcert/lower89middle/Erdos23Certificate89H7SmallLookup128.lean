import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallChecked024
import Erdos23Certificate89H7SmallChecked030
import Erdos23Certificate89H7SmallChecked035
import Erdos23Certificate89H7SmallChecked044
import Erdos23Certificate89H7SmallChecked047

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models128 : Array Nat := #[139, 16523, 8467, 1811, 263955]
private def witnesses128 : Array (Nat × Nat) := #[(0, 777261), (2, 800241), (1, 774993), (0, 798567), (1, 798609), (3, 794937), (3, 800667), (4, 800667)]
private theorem deletionOK128 : checkDeletionWords (h := 7) 0x40713 models128 witnesses128 = true := by decide +kernel

private def lowerValues29_128 : Array Int := #[582299853992409043255784342400, -278307989616621319567925328000, 133560412755661979098446758400, 354234988131729372353972563200, 325178718279523299371892096000]

private theorem valuesOK29_128 (b : Fin models128.size) : lowerValues29_128[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models128[b.val]) := by
  fin_cases b
  · exact checked29_24.symm
  · exact checked29_30.symm
  · exact checked29_35.symm
  · exact checked29_44.symm
  · exact checked29_47.symm

theorem liftedValue29_128 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x40713) = (1775192836050219470554002009600) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x40713 models128 witnesses128 lowerValues29_128 deletionOK128 valuesOK29_128]
  decide +kernel

private def lowerValues37_128 : Array Int := #[3802089674281500853555408473600, 2345716412576554737306084220800, 797613613920120477024525657600, 4900955635690986876448720953600, -4220897224597142739457158489600]

private theorem valuesOK37_128 (b : Fin models128.size) : lowerValues37_128[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models128[b.val]) := by
  fin_cases b
  · exact checked37_24.symm
  · exact checked37_30.symm
  · exact checked37_35.symm
  · exact checked37_44.symm
  · exact checked37_47.symm

theorem liftedValue37_128 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x40713) = (18674239834421062672187794464000) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x40713 models128 witnesses128 lowerValues37_128 deletionOK128 valuesOK37_128]
  decide +kernel

private def lowerValues48_128 : Array Int := #[66837154013066557162593936000, -1043315004664060203969594624000, -303947401700680831595448038400, -787188880721609326021022438400, 2011281538740326196841109289600]

private theorem valuesOK48_128 (b : Fin models128.size) : lowerValues48_128[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models128[b.val]) := by
  fin_cases b
  · exact checked48_24.symm
  · exact checked48_30.symm
  · exact checked48_35.symm
  · exact checked48_44.symm
  · exact checked48_47.symm

theorem liftedValue48_128 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x40713) = (-1819999325705560580410385001600) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x40713 models128 witnesses128 lowerValues48_128 deletionOK128 valuesOK48_128]
  decide +kernel

private def lowerValues49_128 : Array Int := #[-631789648196759066041196400000, 34823295502153969517684208000, 718563999632457588938808480000, 648093231678346454432401200000, 304404569030087604391176864000]

private theorem valuesOK49_128 (b : Fin models128.size) : lowerValues49_128[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models128[b.val]) := by
  fin_cases b
  · exact checked49_24.symm
  · exact checked49_30.symm
  · exact checked49_35.symm
  · exact checked49_44.symm
  · exact checked49_47.symm

theorem liftedValue49_128 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x40713) = (1125222326630027909147763360000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x40713 models128 witnesses128 lowerValues49_128 deletionOK128 valuesOK49_128]
  decide +kernel

private def lowerValues51_128 : Array Int := #[481017585317646282192459849600, 264572549519112237047236099200, -570487344476278294873378771200, -374476044699813436126313212800, 333246150434043309953282284800]

private theorem valuesOK51_128 (b : Fin models128.size) : lowerValues51_128[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models128[b.val]) := by
  fin_cases b
  · exact checked51_24.symm
  · exact checked51_30.symm
  · exact checked51_35.symm
  · exact checked51_44.symm
  · exact checked51_47.symm

theorem liftedValue51_128 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x40713) = (504986986231655181306668985600) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x40713 models128 witnesses128 lowerValues51_128 deletionOK128 valuesOK51_128]
  decide +kernel

end Erdos23Certificate89H7Small
