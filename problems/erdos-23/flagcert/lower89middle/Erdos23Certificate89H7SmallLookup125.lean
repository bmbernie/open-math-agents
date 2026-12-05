import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle031
import Erdos23Certificate89H7SmallBundle042
import Erdos23Certificate89H7SmallBundle043
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallChecked035
import Erdos23Certificate89H7SmallChecked044
import Erdos23Certificate89H7SmallChecked046
import Erdos23Certificate89H7SmallChecked048

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models125 : Array Nat := #[526433, 133259, 266379, 528523, 8467, 1811, 67347, 1050387]
private def witnesses125 : Array (Nat × Nat) := #[(0, 211143), (4, 637497), (3, 767733), (2, 769797), (1, 798021), (5, 800367), (7, 800667), (6, 800667)]
private theorem deletionOK125 : checkDeletionWords (h := 7) 0x4010713 models125 witnesses125 = true := by decide +kernel

private def lowerValues29_125 : Array Int := #[-549377871611792701209301785600, -633518642184641007832408694400, 4550644438224659086665220560000, -654141045511679354704528992000, 133560412755661979098446758400, 354234988131729372353972563200, 25712583628479413679588960000, 582294787049009174106134044800]

private theorem valuesOK29_125 (b : Fin models125.size) : lowerValues29_125[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models125[b.val]) := by
  fin_cases b
  · exact checked29_12.symm
  · exact checked29_26.symm
  · exact checked29_28.symm
  · exact checked29_29.symm
  · exact checked29_35.symm
  · exact checked29_44.symm
  · exact checked29_46.symm
  · exact checked29_48.symm

theorem liftedValue29_125 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x4010713) = (3809409650481425962157123414400) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x4010713 models125 witnesses125 lowerValues29_125 deletionOK125 valuesOK29_125]
  decide +kernel

private def lowerValues37_125 : Array Int := #[-5412034325883229969026681532800, 1922743349755618590486394416000, -6332774548271618845878652972800, 1580449274097620061166790774400, 797613613920120477024525657600, 4900955635690986876448720953600, 3561814673124411597657324422400, -669285467868656232585539856000]

private theorem valuesOK37_125 (b : Fin models125.size) : lowerValues37_125[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models125[b.val]) := by
  fin_cases b
  · exact checked37_12.symm
  · exact checked37_26.symm
  · exact checked37_28.symm
  · exact checked37_29.symm
  · exact checked37_35.symm
  · exact checked37_44.symm
  · exact checked37_46.symm
  · exact checked37_48.symm

theorem liftedValue37_125 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x4010713) = (349482204565252555292881862400) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x4010713 models125 witnesses125 lowerValues37_125 deletionOK125 valuesOK37_125]
  decide +kernel

private def lowerValues48_125 : Array Int := #[1064325964555999968013556534400, -619262838271701873187143004800, 1600459465711090902560740944000, 1392456492246659127518473689600, -303947401700680831595448038400, -787188880721609326021022438400, 1396860221739739043392680220800, 365251955056177348555166601600]

private theorem valuesOK48_125 (b : Fin models125.size) : lowerValues48_125[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models125[b.val]) := by
  fin_cases b
  · exact checked48_12.symm
  · exact checked48_26.symm
  · exact checked48_28.symm
  · exact checked48_29.symm
  · exact checked48_35.symm
  · exact checked48_44.symm
  · exact checked48_46.symm
  · exact checked48_48.symm

theorem liftedValue48_125 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x4010713) = (4108954978615674359237004508800) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x4010713 models125 witnesses125 lowerValues48_125 deletionOK125 valuesOK48_125]
  decide +kernel

private def lowerValues49_125 : Array Int := #[15589104694978808211194592000, -473149535352928492954962528000, 164886936144047866573680240000, 3790740125291144107742352000, 718563999632457588938808480000, 648093231678346454432401200000, 713825670052156370924099808000, 503286694411793857594389360000]

private theorem valuesOK49_125 (b : Fin models125.size) : lowerValues49_125[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models125[b.val]) := by
  fin_cases b
  · exact checked49_12.symm
  · exact checked49_26.symm
  · exact checked49_28.symm
  · exact checked49_29.symm
  · exact checked49_35.symm
  · exact checked49_44.symm
  · exact checked49_46.symm
  · exact checked49_48.symm

theorem liftedValue49_125 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x4010713) = (2294886841386143597827353504000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x4010713 models125 witnesses125 lowerValues49_125 deletionOK125 valuesOK49_125]
  decide +kernel

private def lowerValues51_125 : Array Int := #[-356677631403199516815149606400, 859080912908330165855172940800, 178758525470757635666058364800, 125093571170958986558433609600, -570487344476278294873378771200, -374476044699813436126313212800, 211507817750897078867604825600, -540509981686145711803941840000]

private theorem valuesOK51_125 (b : Fin models125.size) : lowerValues51_125[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models125[b.val]) := by
  fin_cases b
  · exact checked51_12.symm
  · exact checked51_26.symm
  · exact checked51_28.symm
  · exact checked51_29.symm
  · exact checked51_35.symm
  · exact checked51_44.symm
  · exact checked51_46.symm
  · exact checked51_48.symm

theorem liftedValue51_125 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x4010713) = (-467710174964493092671513689600) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x4010713 models125 witnesses125 lowerValues51_125 deletionOK125 valuesOK51_125]
  decide +kernel

end Erdos23Certificate89H7Small
