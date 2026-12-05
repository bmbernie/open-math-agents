import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle043
import Erdos23Certificate89H7SmallChecked044
import Erdos23Certificate89H7SmallChecked051
import Erdos23Certificate89H7SmallBundle023

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models149 : Array Nat := #[266379, 1811, 39699, 133235]
private def witnesses149 : Array (Nat × Nat) := #[(1, 697029), (0, 753033), (0, 769791), (3, 797673), (3, 798015), (1, 800667), (2, 716637), (2, 800667)]
private theorem deletionOK149 : checkDeletionWords (h := 7) 0x4009b13 models149 witnesses149 = true := by decide +kernel

private def lowerValues29_149 : Array Int := #[4550644438224659086665220560000, 354234988131729372353972563200, 699491875204907883050974560000, 224739718834462331380567948800]

private theorem valuesOK29_149 (b : Fin models149.size) : lowerValues29_149[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models149[b.val]) := by
  fin_cases b
  · exact checked29_28.symm
  · exact checked29_44.symm
  · exact checked29_51.symm
  · exact checked29_70.symm

theorem liftedValue29_149 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x4009b13) = (11658222040791517346901471264000) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x4009b13 models149 witnesses149 lowerValues29_149 deletionOK149 valuesOK29_149]
  decide +kernel

private def lowerValues37_149 : Array Int := #[-6332774548271618845878652972800, 4900955635690986876448720953600, -1111083929317249292894754988800, 2581839086601794969411045337600]

private theorem valuesOK37_149 (b : Fin models149.size) : lowerValues37_149[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models149[b.val]) := by
  fin_cases b
  · exact checked37_28.symm
  · exact checked37_44.symm
  · exact checked37_51.symm
  · exact checked37_70.symm

theorem liftedValue37_149 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x4009b13) = (77872489407827414172716659200) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x4009b13 models149 witnesses149 lowerValues37_149 deletionOK149 valuesOK37_149]
  decide +kernel

private def lowerValues48_149 : Array Int := #[1600459465711090902560740944000, -787188880721609326021022438400, 1137207957409222351258488960000, 1384438679948184314801033702400]

private theorem valuesOK48_149 (b : Fin models149.size) : lowerValues48_149[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models149[b.val]) := by
  fin_cases b
  · exact checked48_28.symm
  · exact checked48_44.symm
  · exact checked48_51.symm
  · exact checked48_70.symm

theorem liftedValue48_149 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x4009b13) = (6669834444693776485198482336000) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x4009b13 models149 witnesses149 lowerValues48_149 deletionOK149 valuesOK48_149]
  decide +kernel

private def lowerValues49_149 : Array Int := #[164886936144047866573680240000, 648093231678346454432401200000, 713365545788675549243291664000, -335937626577089987388179472000]

private theorem valuesOK49_149 (b : Fin models149.size) : lowerValues49_149[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models149[b.val]) := by
  fin_cases b
  · exact checked49_28.symm
  · exact checked49_44.symm
  · exact checked49_51.symm
  · exact checked49_70.symm

theorem liftedValue49_149 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x4009b13) = (2380816174067959765722387264000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x4009b13 models149 witnesses149 lowerValues49_149 deletionOK149 valuesOK49_149]
  decide +kernel

private def lowerValues51_149 : Array Int := #[178758525470757635666058364800, -374476044699813436126313212800, 386808441409773653673294460800, 1018507588083758596922774121600]

private theorem valuesOK51_149 (b : Fin models149.size) : lowerValues51_149[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models149[b.val]) := by
  fin_cases b
  · exact checked51_28.symm
  · exact checked51_44.symm
  · exact checked51_51.symm
  · exact checked51_70.symm

theorem liftedValue51_149 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x4009b13) = (2419197020528952900271627468800) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x4009b13 models149 witnesses149 lowerValues51_149 deletionOK149 valuesOK51_149]
  decide +kernel

end Erdos23Certificate89H7Small
