import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle073
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallChecked035
import Erdos23Certificate89H7SmallBundle038
import Erdos23Certificate89H7SmallBundle023
import Erdos23Certificate89H7SmallChecked071

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models242 : Array Nat := #[66657, 4235, 528523, 8467, 2163, 133235, 526451, 532595]
private def witnesses242 : Array (Nat × Nat) := #[(3, 451941), (0, 444039), (1, 697173), (2, 800667), (7, 800367), (4, 800625), (6, 785961), (5, 800667)]
private theorem deletionOK242 : checkDeletionWords (h := 7) 0x4020873 models242 witnesses242 = true := by decide +kernel

private def lowerValues29_242 : Array Int := #[582299853992409043255784342400, 537155568700823823529704710400, -654141045511679354704528992000, 133560412755661979098446758400, -866279305912579178158872748800, 224739718834462331380567948800, 895355648268914974026892406400, -2274610773260036066109011049600]

private theorem valuesOK29_242 (b : Fin models242.size) : lowerValues29_242[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models242[b.val]) := by
  fin_cases b
  · exact checked29_8.symm
  · exact checked29_27.symm
  · exact checked29_29.symm
  · exact checked29_35.symm
  · exact checked29_69.symm
  · exact checked29_70.symm
  · exact checked29_71.symm
  · exact checked29_73.symm

theorem liftedValue29_242 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x4020873) = (-1421919922132022447681016624000) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x4020873 models242 witnesses242 lowerValues29_242 deletionOK242 valuesOK29_242]
  decide +kernel

private def lowerValues37_242 : Array Int := #[-316473811093875333032785728000, 351755114303051438603926579200, 1580449274097620061166790774400, 797613613920120477024525657600, -3368934975157217783710787116800, 2581839086601794969411045337600, -1312475001981582142722678105600, 490032198314168576463301766400]

private theorem valuesOK37_242 (b : Fin models242.size) : lowerValues37_242[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models242[b.val]) := by
  fin_cases b
  · exact checked37_8.symm
  · exact checked37_27.symm
  · exact checked37_29.symm
  · exact checked37_35.symm
  · exact checked37_69.symm
  · exact checked37_70.symm
  · exact checked37_71.symm
  · exact checked37_73.symm

theorem liftedValue37_242 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x4020873) = (803805499004080263203339164800) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x4020873 models242 witnesses242 lowerValues37_242 deletionOK242 valuesOK37_242]
  decide +kernel

private def lowerValues48_242 : Array Int := #[-1786849162559231282324639164800, -349477996729480462804448611200, 1392456492246659127518473689600, -303947401700680831595448038400, 306878893393678357781504428800, 1384438679948184314801033702400, -553719748353381615767264025600, 761998575256432488408503731200]

private theorem valuesOK48_242 (b : Fin models242.size) : lowerValues48_242[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models242[b.val]) := by
  fin_cases b
  · exact checked48_8.symm
  · exact checked48_27.symm
  · exact checked48_29.symm
  · exact checked48_35.symm
  · exact checked48_69.symm
  · exact checked48_70.symm
  · exact checked48_71.symm
  · exact checked48_73.symm

theorem liftedValue48_242 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x4020873) = (851778331502180096017715712000) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x4020873 models242 witnesses242 lowerValues48_242 deletionOK242 valuesOK48_242]
  decide +kernel

private def lowerValues49_242 : Array Int := #[-1160407429430324955094519920000, -284028580335698554704972624000, 3790740125291144107742352000, 718563999632457588938808480000, -388099806102229107008574144000, -335937626577089987388179472000, 353593448509019607439445664000, -997423992502159615780353120000]

private theorem valuesOK49_242 (b : Fin models242.size) : lowerValues49_242[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models242[b.val]) := by
  fin_cases b
  · exact checked49_8.symm
  · exact checked49_27.symm
  · exact checked49_29.symm
  · exact checked49_35.symm
  · exact checked49_69.symm
  · exact checked49_70.symm
  · exact checked49_71.symm
  · exact checked49_73.symm

theorem liftedValue49_242 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x4020873) = (-2089949246680733879490602784000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x4020873 models242 witnesses242 lowerValues49_242 deletionOK242 valuesOK49_242]
  decide +kernel

private def lowerValues51_242 : Array Int := #[481017585317646282192459849600, 342623225465358658250333904000, 125093571170958986558433609600, -570487344476278294873378771200, 434420447946039178993158451200, 1018507588083758596922774121600, 265751188234251636228535238400, 409239919838390372322691161600]

private theorem valuesOK51_242 (b : Fin models242.size) : lowerValues51_242[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models242[b.val]) := by
  fin_cases b
  · exact checked51_8.symm
  · exact checked51_27.symm
  · exact checked51_29.symm
  · exact checked51_35.symm
  · exact checked51_69.symm
  · exact checked51_70.symm
  · exact checked51_71.symm
  · exact checked51_73.symm

theorem liftedValue51_242 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x4020873) = (2506166181580125416595007564800) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x4020873 models242 witnesses242 lowerValues51_242 deletionOK242 valuesOK51_242]
  decide +kernel

end Erdos23Certificate89H7Small
