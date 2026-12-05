import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle042
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallChecked044
import Erdos23Certificate89H7SmallChecked047
import Erdos23Certificate89H7SmallChecked051
import Erdos23Certificate89H7SmallChecked054
import Erdos23Certificate89H7SmallBundle038
import Erdos23Certificate89H7SmallChecked071

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models148 : Array Nat := #[133259, 528523, 1811, 263955, 39699, 269075, 2163, 526451]
private def witnesses148 : Array (Nat × Nat) := #[(2, 693009), (1, 796125), (0, 697677), (6, 769755), (7, 798015), (3, 800667), (5, 800667), (4, 800667)]
private theorem deletionOK148 : checkDeletionWords (h := 7) 0x1009b13 models148 witnesses148 = true := by decide +kernel

private def lowerValues29_148 : Array Int := #[-633518642184641007832408694400, -654141045511679354704528992000, 354234988131729372353972563200, 325178718279523299371892096000, 699491875204907883050974560000, 1896003151224906060954646444800, -866279305912579178158872748800, 895355648268914974026892406400]

private theorem valuesOK29_148 (b : Fin models148.size) : lowerValues29_148[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models148[b.val]) := by
  fin_cases b
  · exact checked29_26.symm
  · exact checked29_29.symm
  · exact checked29_44.symm
  · exact checked29_47.symm
  · exact checked29_51.symm
  · exact checked29_54.symm
  · exact checked29_69.symm
  · exact checked29_71.symm

theorem liftedValue29_148 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x1009b13) = (2016325387501082049062567635200) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x1009b13 models148 witnesses148 lowerValues29_148 deletionOK148 valuesOK29_148]
  decide +kernel

private def lowerValues37_148 : Array Int := #[1922743349755618590486394416000, 1580449274097620061166790774400, 4900955635690986876448720953600, -4220897224597142739457158489600, -1111083929317249292894754988800, 2280431749169613002449632854400, -3368934975157217783710787116800, -1312475001981582142722678105600]

private theorem valuesOK37_148 (b : Fin models148.size) : lowerValues37_148[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models148[b.val]) := by
  fin_cases b
  · exact checked37_26.symm
  · exact checked37_29.symm
  · exact checked37_44.symm
  · exact checked37_47.symm
  · exact checked37_51.symm
  · exact checked37_54.symm
  · exact checked37_69.symm
  · exact checked37_71.symm

theorem liftedValue37_148 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x1009b13) = (671188877660646571766160297600) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x1009b13 models148 witnesses148 lowerValues37_148 deletionOK148 valuesOK37_148]
  decide +kernel

private def lowerValues48_148 : Array Int := #[-619262838271701873187143004800, 1392456492246659127518473689600, -787188880721609326021022438400, 2011281538740326196841109289600, 1137207957409222351258488960000, 2228611807838111134411785120000, 306878893393678357781504428800, -553719748353381615767264025600]

private theorem valuesOK48_148 (b : Fin models148.size) : lowerValues48_148[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models148[b.val]) := by
  fin_cases b
  · exact checked48_26.symm
  · exact checked48_29.symm
  · exact checked48_44.symm
  · exact checked48_47.symm
  · exact checked48_51.symm
  · exact checked48_54.symm
  · exact checked48_69.symm
  · exact checked48_71.symm

theorem liftedValue48_148 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x1009b13) = (5116265222281304352835932019200) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x1009b13 models148 witnesses148 lowerValues48_148 deletionOK148 valuesOK48_148]
  decide +kernel

private def lowerValues49_148 : Array Int := #[-473149535352928492954962528000, 3790740125291144107742352000, 648093231678346454432401200000, 304404569030087604391176864000, 713365545788675549243291664000, 274725913642359331376823984000, -388099806102229107008574144000, 353593448509019607439445664000]

private theorem valuesOK49_148 (b : Fin models148.size) : lowerValues49_148[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models148[b.val]) := by
  fin_cases b
  · exact checked49_26.symm
  · exact checked49_29.symm
  · exact checked49_44.symm
  · exact checked49_47.symm
  · exact checked49_51.symm
  · exact checked49_54.symm
  · exact checked49_69.symm
  · exact checked49_71.symm

theorem liftedValue49_148 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x1009b13) = (1436724107318622091027345056000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x1009b13 models148 witnesses148 lowerValues49_148 deletionOK148 valuesOK49_148]
  decide +kernel

private def lowerValues51_148 : Array Int := #[859080912908330165855172940800, 125093571170958986558433609600, -374476044699813436126313212800, 333246150434043309953282284800, 386808441409773653673294460800, 551308971522440724753236630400, 434420447946039178993158451200, 265751188234251636228535238400]

private theorem valuesOK51_148 (b : Fin models148.size) : lowerValues51_148[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models148[b.val]) := by
  fin_cases b
  · exact checked51_26.symm
  · exact checked51_29.symm
  · exact checked51_44.symm
  · exact checked51_47.symm
  · exact checked51_51.symm
  · exact checked51_54.symm
  · exact checked51_69.symm
  · exact checked51_71.symm

theorem liftedValue51_148 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x1009b13) = (2581233638926024219888800403200) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x1009b13 models148 witnesses148 lowerValues51_148 deletionOK148 valuesOK51_148]
  decide +kernel

end Erdos23Certificate89H7Small
