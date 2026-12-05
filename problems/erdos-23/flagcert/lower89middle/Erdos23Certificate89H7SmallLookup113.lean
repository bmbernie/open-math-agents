import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle073
import Erdos23Certificate89H7SmallBundle036
import Erdos23Certificate89H7SmallBundle031
import Erdos23Certificate89H7SmallBundle043
import Erdos23Certificate89H7SmallChecked044

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models113 : Array Nat := #[66657, 2145, 526433, 1049363, 1811]
private def witnesses113 : Array (Nat × Nat) := #[(1, 724635), (2, 345255), (2, 460503), (0, 458115), (0, 460509), (4, 699825), (4, 699825), (3, 800667)]
private theorem deletionOK113 : checkDeletionWords (h := 7) 0x300313 models113 witnesses113 = true := by decide +kernel

private def lowerValues29_113 : Array Int := #[582299853992409043255784342400, 85170087107672567488363814400, -549377871611792701209301785600, -2555102613230177024650914432000, 354234988131729372353972563200]

private theorem valuesOK29_113 (b : Fin models113.size) : lowerValues29_113[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models113[b.val]) := by
  fin_cases b
  · exact checked29_8.symm
  · exact checked29_10.symm
  · exact checked29_12.symm
  · exact checked29_43.symm
  · exact checked29_44.symm

theorem liftedValue29_113 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x300313) = (-1695618585097813028361640377600) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x300313 models113 witnesses113 lowerValues29_113 deletionOK113 valuesOK29_113]
  decide +kernel

private def lowerValues37_113 : Array Int := #[-316473811093875333032785728000, -2606307482873319156802992844800, -5412034325883229969026681532800, -5996671359567949331270944560000, 4900955635690986876448720953600]

private theorem valuesOK37_113 (b : Fin models113.size) : lowerValues37_113[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models113[b.val]) := by
  fin_cases b
  · exact checked37_8.symm
  · exact checked37_10.symm
  · exact checked37_12.symm
  · exact checked37_43.symm
  · exact checked37_44.symm

theorem liftedValue37_113 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x300313) = (-10258083845013505339295430019200) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x300313 models113 witnesses113 lowerValues37_113 deletionOK113 valuesOK37_113]
  decide +kernel

private def lowerValues48_113 : Array Int := #[-1786849162559231282324639164800, -1314656483899980299548200192000, 1064325964555999968013556534400, -304107701451196761439179936000, -787188880721609326021022438400]

private theorem valuesOK48_113 (b : Fin models113.size) : lowerValues48_113[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models113[b.val]) := by
  fin_cases b
  · exact checked48_8.symm
  · exact checked48_10.symm
  · exact checked48_12.symm
  · exact checked48_43.symm
  · exact checked48_44.symm

theorem liftedValue48_113 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x300313) = (-4638188342800858341651590265600) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x300313 models113 witnesses113 lowerValues48_113 deletionOK113 valuesOK48_113]
  decide +kernel

private def lowerValues49_113 : Array Int := #[-1160407429430324955094519920000, 20547522365491402567846560000, 15589104694978808211194592000, 815712715530995008499609760000, 648093231678346454432401200000]

private theorem valuesOK49_113 (b : Fin models113.size) : lowerValues49_113[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models113[b.val]) := by
  fin_cases b
  · exact checked49_8.symm
  · exact checked49_10.symm
  · exact checked49_12.symm
  · exact checked49_43.symm
  · exact checked49_44.symm

theorem liftedValue49_113 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x300313) = (-157189948217512973834391936000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x300313 models113 witnesses113 lowerValues49_113 deletionOK113 valuesOK49_113]
  decide +kernel

private def lowerValues51_113 : Array Int := #[481017585317646282192459849600, -143952536825986365303596985600, -356677631403199516815149606400, -1064167782133998570831101376000, -374476044699813436126313212800]

private theorem valuesOK51_113 (b : Fin models113.size) : lowerValues51_113[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models113[b.val]) := by
  fin_cases b
  · exact checked51_8.symm
  · exact checked51_10.symm
  · exact checked51_12.symm
  · exact checked51_43.symm
  · exact checked51_44.symm

theorem liftedValue51_113 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x300313) = (-1708392500530718277632704300800) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x300313 models113 witnesses113 lowerValues51_113 deletionOK113 valuesOK51_113]
  decide +kernel

end Erdos23Certificate89H7Small
