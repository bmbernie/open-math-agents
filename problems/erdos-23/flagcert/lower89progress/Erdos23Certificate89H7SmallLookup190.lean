import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallChecked044
import Erdos23Certificate89H7SmallBundle023
import Erdos23Certificate89H7SmallBundle056
import Erdos23Certificate89H7SmallBundle073
import Erdos23Certificate89H7SmallBundle081

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models190 : Array Nat := #[1811, 6931, 1088275, 16499, 1459]
private def witnesses190 : Array (Nat × Nat) := #[(0, 797871), (3, 748623), (3, 763029), (4, 768861), (4, 769203), (0, 800667), (1, 800667), (2, 800667)]
private theorem deletionOK190 : checkDeletionWords (h := 7) 0x109b13 models190 witnesses190 = true := by decide +kernel

private def lowerValues29_190 : Array Int := #[354234988131729372353972563200, 500676877157019962562043372800, 3153308805417567592954602259200, 81469256508927805599428054400, -118342753093386193776425683200]

private theorem valuesOK29_190 (b : Fin models190.size) : lowerValues29_190[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models190[b.val]) := by
  fin_cases b
  · exact checked29_44.symm
  · exact checked29_50.symm
  · exact checked29_57.symm
  · exact checked29_74.symm
  · exact checked29_84.symm

theorem liftedValue29_190 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x109b13) = (4288708665669129523870595500800) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x109b13 models190 witnesses190 lowerValues29_190 deletionOK190 valuesOK29_190]
  decide +kernel

private def lowerValues37_190 : Array Int := #[4900955635690986876448720953600, 7295488224418930948961973177600, 7944594998958788329095532041600, -2069152568151576973437461443200, -4290111811119011337301835347200]

private theorem valuesOK37_190 (b : Fin models190.size) : lowerValues37_190[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models190[b.val]) := by
  fin_cases b
  · exact checked37_44.symm
  · exact checked37_50.symm
  · exact checked37_57.symm
  · exact checked37_74.symm
  · exact checked37_84.symm

theorem liftedValue37_190 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x109b13) = (12323465736218516409476353545600) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x109b13 models190 witnesses190 lowerValues37_190 deletionOK190 valuesOK37_190]
  decide +kernel

private def lowerValues48_190 : Array Int := #[-787188880721609326021022438400, 994841975989667199424832524800, -3985935695516903264661500236800, -341529167579325975724980489600, -98316111050967740498205792000]

private theorem valuesOK48_190 (b : Fin models190.size) : lowerValues48_190[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models190[b.val]) := by
  fin_cases b
  · exact checked48_44.symm
  · exact checked48_50.symm
  · exact checked48_57.symm
  · exact checked48_74.symm
  · exact checked48_84.symm

theorem liftedValue48_190 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x109b13) = (-5445162038231042149725085152000) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x109b13 models190 witnesses190 lowerValues48_190 deletionOK190 valuesOK48_190]
  decide +kernel

private def lowerValues49_190 : Array Int := #[648093231678346454432401200000, -162091121590358179904716416000, 742293835671138457671717984000, 469970777908572297703814160000, -707171892656719801968751248000]

private theorem valuesOK49_190 (b : Fin models190.size) : lowerValues49_190[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models190[b.val]) := by
  fin_cases b
  · exact checked49_44.symm
  · exact checked49_50.symm
  · exact checked49_57.symm
  · exact checked49_74.symm
  · exact checked49_84.symm

theorem liftedValue49_190 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x109b13) = (1401986947941178178101929792000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x109b13 models190 witnesses190 lowerValues49_190 deletionOK190 valuesOK49_190]
  decide +kernel

private def lowerValues51_190 : Array Int := #[-374476044699813436126313212800, -46816170414889254888464524800, 384977958134167689127638278400, -276385858291072412224441545600, 596727571722585114333709756800]

private theorem valuesOK51_190 (b : Fin models190.size) : lowerValues51_190[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models190[b.val]) := by
  fin_cases b
  · exact checked51_44.symm
  · exact checked51_50.symm
  · exact checked51_57.symm
  · exact checked51_74.symm
  · exact checked51_84.symm

theorem liftedValue51_190 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x109b13) = (229893125182676966205083750400) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x109b13 models190 witnesses190 lowerValues51_190 deletionOK190 valuesOK51_190]
  decide +kernel

end Erdos23Certificate89H7Small
