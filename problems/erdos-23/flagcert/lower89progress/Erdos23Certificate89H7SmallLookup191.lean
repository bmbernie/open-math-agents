import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallChecked044
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallChecked051
import Erdos23Certificate89H7SmallBundle056
import Erdos23Certificate89H7SmallChecked071
import Erdos23Certificate89H7SmallBundle086

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models191 : Array Nat := #[1811, 34579, 39699, 1088275, 526451, 66995]
private def witnesses191 : Array (Nat × Nat) := #[(0, 797871), (4, 345255), (4, 460503), (5, 768861), (5, 769203), (1, 800667), (2, 800667), (3, 800667)]
private theorem deletionOK191 : checkDeletionWords (h := 7) 0x309b13 models191 witnesses191 = true := by decide +kernel

private def lowerValues29_191 : Array Int := #[354234988131729372353972563200, 674621929831370734835557689600, 699491875204907883050974560000, 3153308805417567592954602259200, 895355648268914974026892406400, -651921960820186200393346204800]

private theorem valuesOK29_191 (b : Fin models191.size) : lowerValues29_191[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models191[b.val]) := by
  fin_cases b
  · exact checked29_44.symm
  · exact checked29_45.symm
  · exact checked29_51.symm
  · exact checked29_57.symm
  · exact checked29_71.symm
  · exact checked29_86.symm

theorem liftedValue29_191 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x309b13) = (5368524973483033130462199475200) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x309b13 models191 witnesses191 lowerValues29_191 deletionOK191 valuesOK29_191]
  decide +kernel

private def lowerValues37_191 : Array Int := #[4900955635690986876448720953600, 6537982615882448370861870633600, -1111083929317249292894754988800, 7944594998958788329095532041600, -1312475001981582142722678105600, 1695320945780467181287047552000]

private theorem valuesOK37_191 (b : Fin models191.size) : lowerValues37_191[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models191[b.val]) := by
  fin_cases b
  · exact checked37_44.symm
  · exact checked37_45.symm
  · exact checked37_51.symm
  · exact checked37_57.symm
  · exact checked37_71.symm
  · exact checked37_86.symm

theorem liftedValue37_191 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x309b13) = (19038141208812744360640107532800) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x309b13 models191 witnesses191 lowerValues37_191 deletionOK191 valuesOK37_191]
  decide +kernel

private def lowerValues48_191 : Array Int := #[-787188880721609326021022438400, 267243250658997863016899193600, 1137207957409222351258488960000, -3985935695516903264661500236800, -553719748353381615767264025600, -585356277557445131501876851200]

private theorem valuesOK48_191 (b : Fin models191.size) : lowerValues48_191[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models191[b.val]) := by
  fin_cases b
  · exact checked48_44.symm
  · exact checked48_45.symm
  · exact checked48_51.symm
  · exact checked48_57.symm
  · exact checked48_71.symm
  · exact checked48_86.symm

theorem liftedValue48_191 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x309b13) = (-5646825419991945870945416275200) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x309b13 models191 witnesses191 lowerValues48_191 deletionOK191 valuesOK48_191]
  decide +kernel

private def lowerValues49_191 : Array Int := #[648093231678346454432401200000, 669765406396875832644578208000, 713365545788675549243291664000, 742293835671138457671717984000, 353593448509019607439445664000, -257065872686820662942141280000]

private theorem valuesOK49_191 (b : Fin models191.size) : lowerValues49_191[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models191[b.val]) := by
  fin_cases b
  · exact checked49_44.symm
  · exact checked49_45.symm
  · exact checked49_51.symm
  · exact checked49_57.symm
  · exact checked49_71.symm
  · exact checked49_86.symm

theorem liftedValue49_191 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x309b13) = (2966573171179434182986597824000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x309b13 models191 witnesses191 lowerValues49_191 deletionOK191 valuesOK49_191]
  decide +kernel

private def lowerValues51_191 : Array Int := #[-374476044699813436126313212800, -973602175819259888379532454400, 386808441409773653673294460800, 384977958134167689127638278400, 265751188234251636228535238400, -24944303646753456864689683200]

private theorem valuesOK51_191 (b : Fin models191.size) : lowerValues51_191[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models191[b.val]) := by
  fin_cases b
  · exact checked51_44.symm
  · exact checked51_45.symm
  · exact checked51_51.symm
  · exact checked51_57.symm
  · exact checked51_71.symm
  · exact checked51_86.symm

theorem liftedValue51_191 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x309b13) = (-94678051800135622977221817600) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x309b13 models191 witnesses191 lowerValues51_191 deletionOK191 valuesOK51_191]
  decide +kernel

end Erdos23Certificate89H7Small
