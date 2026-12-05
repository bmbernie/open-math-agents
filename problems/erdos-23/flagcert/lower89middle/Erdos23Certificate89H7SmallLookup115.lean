import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallChecked024
import Erdos23Certificate89H7SmallBundle036
import Erdos23Certificate89H7SmallBundle073
import Erdos23Certificate89H7SmallBundle042
import Erdos23Certificate89H7SmallChecked044

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models115 : Array Nat := #[139, 19, 275, 787, 1811]
private def witnesses115 : Array (Nat × Nat) := #[(1, 799899), (2, 796251), (2, 798603), (0, 798567), (0, 798609), (3, 800667), (4, 800667), (4, 800667)]
private theorem deletionOK115 : checkDeletionWords (h := 7) 0x713 models115 witnesses115 = true := by decide +kernel

private def lowerValues29_115 : Array Int := #[582299853992409043255784342400, 85170087107672567488363814400, -549377871611792701209301785600, -2555102613230177024650914432000, 354234988131729372353972563200]

private theorem valuesOK29_115 (b : Fin models115.size) : lowerValues29_115[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models115[b.val]) := by
  fin_cases b
  · exact checked29_24.symm
  · exact checked29_33.symm
  · exact checked29_34.symm
  · exact checked29_42.symm
  · exact checked29_44.symm

theorem liftedValue29_115 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x713) = (-1695618585097813028361640377600) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x713 models115 witnesses115 lowerValues29_115 deletionOK115 valuesOK29_115]
  decide +kernel

private def lowerValues37_115 : Array Int := #[3802089674281500853555408473600, -2287191339816260421765118867200, -1113783469065278413234571692800, 1587288663038814500299594752000, 4900955635690986876448720953600]

private theorem valuesOK37_115 (b : Fin models115.size) : lowerValues37_115[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models115[b.val]) := by
  fin_cases b
  · exact checked37_24.symm
  · exact checked37_33.symm
  · exact checked37_34.symm
  · exact checked37_42.symm
  · exact checked37_44.symm

theorem liftedValue37_115 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x713) = (14478621005036972712073591353600) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x713 models115 witnesses115 lowerValues37_115 deletionOK115 valuesOK37_115]
  decide +kernel

private def lowerValues48_115 : Array Int := #[66837154013066557162593936000, 610090317556186784777428953600, 1843202616262612537009889011200, 239265112443595010756960592000, -787188880721609326021022438400]

private theorem valuesOK48_115 (b : Fin models115.size) : lowerValues48_115[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models115[b.val]) := by
  fin_cases b
  · exact checked48_24.symm
  · exact checked48_33.symm
  · exact checked48_34.symm
  · exact checked48_42.symm
  · exact checked48_44.symm

theorem liftedValue48_115 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x713) = (3095057209107921331837310563200) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x713 models115 witnesses115 lowerValues48_115 deletionOK115 valuesOK48_115]
  decide +kernel

private def lowerValues49_115 : Array Int := #[-631789648196759066041196400000, 779544072752310803646944928000, 938450847811345864665959520000, 1508195689494108552928599840000, 648093231678346454432401200000]

private theorem valuesOK49_115 (b : Fin models115.size) : lowerValues49_115[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models115[b.val]) := by
  fin_cases b
  · exact checked49_24.symm
  · exact checked49_33.symm
  · exact checked49_34.symm
  · exact checked49_42.symm
  · exact checked49_44.symm

theorem liftedValue49_115 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x713) = (4197248624832285862689873408000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x713 models115 witnesses115 lowerValues49_115 deletionOK115 valuesOK49_115]
  decide +kernel

private def lowerValues51_115 : Array Int := #[481017585317646282192459849600, -143952536825986365303596985600, -356677631403199516815149606400, -1064167782133998570831101376000, -374476044699813436126313212800]

private theorem valuesOK51_115 (b : Fin models115.size) : lowerValues51_115[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models115[b.val]) := by
  fin_cases b
  · exact checked51_24.symm
  · exact checked51_33.symm
  · exact checked51_34.symm
  · exact checked51_42.symm
  · exact checked51_44.symm

theorem liftedValue51_115 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x713) = (-1708392500530718277632704300800) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x713 models115 witnesses115 lowerValues51_115 deletionOK115 valuesOK51_115]
  decide +kernel

end Erdos23Certificate89H7Small
