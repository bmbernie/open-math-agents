import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle036
import Erdos23Certificate89H7SmallBundle043
import Erdos23Certificate89H7SmallBundle042
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallBundle038
import Erdos23Certificate89H7SmallBundle023
import Erdos23Certificate89H7SmallChecked071

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models221 : Array Nat := #[2145, 133195, 133259, 4235, 66675, 525427, 2163, 526451]
private def witnesses221 : Array (Nat × Nat) := #[(0, 501627), (3, 695415), (2, 796257), (1, 800373), (6, 800667), (7, 800667), (5, 800667), (4, 800667)]
private theorem deletionOK221 : checkDeletionWords (h := 7) 0x2010473 models221 witnesses221 = true := by decide +kernel

private def lowerValues29_221 : Array Int := #[85170087107672567488363814400, -1532056977741388617404410694400, -633518642184641007832408694400, 537155568700823823529704710400, 193781598709935348902155766400, -2713029819108330554182150416000, -866279305912579178158872748800, 895355648268914974026892406400]

private theorem valuesOK29_221 (b : Fin models221.size) : lowerValues29_221[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models221[b.val]) := by
  fin_cases b
  · exact checked29_10.symm
  · exact checked29_22.symm
  · exact checked29_26.symm
  · exact checked29_27.symm
  · exact checked29_65.symm
  · exact checked29_67.symm
  · exact checked29_69.symm
  · exact checked29_71.symm

theorem liftedValue29_221 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x2010473) = (-4033421842159592643630725856000) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x2010473 models221 witnesses221 lowerValues29_221 deletionOK221 valuesOK29_221]
  decide +kernel

private def lowerValues37_221 : Array Int := #[-2606307482873319156802992844800, -1531655957242976959384647148800, 1922743349755618590486394416000, 351755114303051438603926579200, -3398540754362475539347082784000, -1851786567192021352597125590400, -3368934975157217783710787116800, -1312475001981582142722678105600]

private theorem valuesOK37_221 (b : Fin models221.size) : lowerValues37_221[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models221[b.val]) := by
  fin_cases b
  · exact checked37_10.symm
  · exact checked37_22.symm
  · exact checked37_26.symm
  · exact checked37_27.symm
  · exact checked37_65.symm
  · exact checked37_67.symm
  · exact checked37_69.symm
  · exact checked37_71.symm

theorem liftedValue37_221 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x2010473) = (-11795202274750922905474992595200) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x2010473 models221 witnesses221 lowerValues37_221 deletionOK221 valuesOK37_221]
  decide +kernel

private def lowerValues48_221 : Array Int := #[-1314656483899980299548200192000, -794477010369854439938828179200, -619262838271701873187143004800, -349477996729480462804448611200, -1926333555432157387863550156800, -135263918076422351983604745600, 306878893393678357781504428800, -553719748353381615767264025600]

private theorem valuesOK48_221 (b : Fin models221.size) : lowerValues48_221[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models221[b.val]) := by
  fin_cases b
  · exact checked48_10.symm
  · exact checked48_22.symm
  · exact checked48_26.symm
  · exact checked48_27.symm
  · exact checked48_65.symm
  · exact checked48_67.symm
  · exact checked48_69.symm
  · exact checked48_71.symm

theorem liftedValue48_221 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x2010473) = (-5386312657739300073311534486400) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x2010473 models221 witnesses221 lowerValues48_221 deletionOK221 valuesOK48_221]
  decide +kernel

private def lowerValues49_221 : Array Int := #[20547522365491402567846560000, -1466249451903254575340185248000, -473149535352928492954962528000, -284028580335698554704972624000, -325176794371911316670689392000, -215016694147189821938036832000, -388099806102229107008574144000, 353593448509019607439445664000]

private theorem valuesOK49_221 (b : Fin models221.size) : lowerValues49_221[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models221[b.val]) := by
  fin_cases b
  · exact checked49_10.symm
  · exact checked49_22.symm
  · exact checked49_26.symm
  · exact checked49_27.symm
  · exact checked49_65.symm
  · exact checked49_67.symm
  · exact checked49_69.symm
  · exact checked49_71.symm

theorem liftedValue49_221 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x2010473) = (-2777579891338700858610128544000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x2010473 models221 witnesses221 lowerValues49_221 deletionOK221 valuesOK49_221]
  decide +kernel

private def lowerValues51_221 : Array Int := #[-143952536825986365303596985600, -292563821053431016752500006400, 859080912908330165855172940800, 342623225465358658250333904000, -557253331811653260917315952000, -607094711863225889569686604800, 434420447946039178993158451200, 265751188234251636228535238400]

private theorem valuesOK51_221 (b : Fin models221.size) : lowerValues51_221[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models221[b.val]) := by
  fin_cases b
  · exact checked51_10.symm
  · exact checked51_22.symm
  · exact checked51_26.symm
  · exact checked51_27.symm
  · exact checked51_65.symm
  · exact checked51_67.symm
  · exact checked51_69.symm
  · exact checked51_71.symm

theorem liftedValue51_221 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x2010473) = (301011372999683106784100985600) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x2010473 models221 witnesses221 lowerValues51_221 deletionOK221 valuesOK51_221]
  decide +kernel

end Erdos23Certificate89H7Small
