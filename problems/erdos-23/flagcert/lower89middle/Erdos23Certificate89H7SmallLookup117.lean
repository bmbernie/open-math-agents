import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle088
import Erdos23Certificate89H7SmallBundle023
import Erdos23Certificate89H7SmallBundle036
import Erdos23Certificate89H7SmallBundle029

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models117 : Array Nat := #[66635, 1050699, 19, 34579]
private def witnesses117 : Array (Nat × Nat) := #[(2, 799899), (1, 302043), (1, 402885), (0, 467229), (0, 467271), (3, 800667), (3, 800667), (3, 800667)]
private theorem deletionOK117 : checkDeletionWords (h := 7) 0x208713 models117 witnesses117 = true := by decide +kernel

private def lowerValues29_117 : Array Int := #[4096438986398705548274405779200, 614424346780339930730923843200, 85170087107672567488363814400, 674621929831370734835557689600]

private theorem valuesOK29_117 (b : Fin models117.size) : lowerValues29_117[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models117[b.val]) := by
  fin_cases b
  · exact checked29_19.symm
  · exact checked29_23.symm
  · exact checked29_33.symm
  · exact checked29_45.symm

theorem liftedValue29_117 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x208713) = (11530762542959875730005696128000) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x208713 models117 witnesses117 lowerValues29_117 deletionOK117 valuesOK29_117]
  decide +kernel

private def lowerValues37_117 : Array Int := #[-684112364784030758823399398400, 4298072538106325925331469884800, -2287191339816260421765118867200, 6537982615882448370861870633600]

private theorem valuesOK37_117 (b : Fin models117.size) : lowerValues37_117[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models117[b.val]) := by
  fin_cases b
  · exact checked37_19.symm
  · exact checked37_23.symm
  · exact checked37_33.symm
  · exact checked37_45.symm

theorem liftedValue37_117 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x208713) = (24554676854475675023836634006400) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x208713 models117 witnesses117 lowerValues37_117 deletionOK117 valuesOK37_117]
  decide +kernel

private def lowerValues48_117 : Array Int := #[2077122351783760109872132320000, -612882173850858915884289763200, 610090317556186784777428953600, 267243250658997863016899193600]

private theorem valuesOK48_117 (b : Fin models117.size) : lowerValues48_117[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models117[b.val]) := by
  fin_cases b
  · exact checked48_19.symm
  · exact checked48_23.symm
  · exact checked48_33.symm
  · exact checked48_45.symm

theorem liftedValue48_117 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x208713) = (4340300425398982761803811648000) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x208713 models117 witnesses117 lowerValues48_117 deletionOK117 valuesOK48_117]
  decide +kernel

private def lowerValues49_117 : Array Int := #[391777028746416018898825248000, 1561708943983772788603180320000, 779544072752310803646944928000, 669765406396875832644578208000]

private theorem valuesOK49_117 (b : Fin models117.size) : lowerValues49_117[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models117[b.val]) := by
  fin_cases b
  · exact checked49_19.symm
  · exact checked49_23.symm
  · exact checked49_33.symm
  · exact checked49_45.symm

theorem liftedValue49_117 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x208713) = (6695812237403315916584690688000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x208713 models117 witnesses117 lowerValues49_117 deletionOK117 valuesOK49_117]
  decide +kernel

private def lowerValues51_117 : Array Int := #[-916833761806787586186176505600, -658958954559633121302681696000, -143952536825986365303596985600, -973602175819259888379532454400]

private theorem valuesOK51_117 (b : Fin models117.size) : lowerValues51_117[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models117[b.val]) := by
  fin_cases b
  · exact checked51_19.symm
  · exact checked51_23.symm
  · exact checked51_33.symm
  · exact checked51_45.symm

theorem liftedValue51_117 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x208713) = (-6216344497016607445419910752000) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x208713 models117 witnesses117 lowerValues51_117 deletionOK117 valuesOK51_117]
  decide +kernel

end Erdos23Certificate89H7Small
