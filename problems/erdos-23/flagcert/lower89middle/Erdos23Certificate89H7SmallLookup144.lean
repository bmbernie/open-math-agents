import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle073
import Erdos23Certificate89H7SmallBundle043
import Erdos23Certificate89H7SmallBundle023
import Erdos23Certificate89H7SmallBundle072

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models144 : Array Nat := #[66657, 1049363, 6931, 49203]
private def witnesses144 : Array (Nat × Nat) := #[(1, 793569), (0, 304851), (0, 422493), (3, 466335), (3, 466677), (1, 800667), (2, 800667), (2, 800667)]
private theorem deletionOK144 : checkDeletionWords (h := 7) 0x8001b13 models144 witnesses144 = true := by decide +kernel

private def lowerValues29_144 : Array Int := #[582299853992409043255784342400, -2555102613230177024650914432000, 500676877157019962562043372800, 84192641439810050489632012800]

private theorem valuesOK29_144 (b : Fin models144.size) : lowerValues29_144[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models144[b.val]) := by
  fin_cases b
  · exact checked29_8.symm
  · exact checked29_43.symm
  · exact checked29_50.symm
  · exact checked29_60.symm

theorem liftedValue29_144 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x8001b13) = (-2775866481281875936686909408000) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x8001b13 models144 witnesses144 lowerValues29_144 deletionOK144 valuesOK29_144]
  decide +kernel

private def lowerValues37_144 : Array Int := #[-316473811093875333032785728000, -5996671359567949331270944560000, 7295488224418930948961973177600, -3559260998376929231346950035200]

private theorem valuesOK37_144 (b : Fin models144.size) : lowerValues37_144[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models144[b.val]) := by
  fin_cases b
  · exact checked37_8.symm
  · exact checked37_43.symm
  · exact checked37_50.symm
  · exact checked37_60.symm

theorem liftedValue37_144 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x8001b13) = (-5153835889239645893377414291200) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x8001b13 models144 witnesses144 lowerValues37_144 deletionOK144 valuesOK37_144]
  decide +kernel

private def lowerValues48_144 : Array Int := #[-1786849162559231282324639164800, -304107701451196761439179936000, 994841975989667199424832524800, 536815915157538973136319955200]

private theorem valuesOK48_144 (b : Fin models144.size) : lowerValues48_144[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models144[b.val]) := by
  fin_cases b
  · exact checked48_8.symm
  · exact checked48_43.symm
  · exact checked48_50.symm
  · exact checked48_60.symm

theorem liftedValue48_144 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x8001b13) = (-1118597945726443742405333241600) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x8001b13 models144 witnesses144 lowerValues48_144 deletionOK144 valuesOK48_144]
  decide +kernel

private def lowerValues49_144 : Array Int := #[-1160407429430324955094519920000, 815712715530995008499609760000, -162091121590358179904716416000, 149072978754499238857723536000]

private theorem valuesOK49_144 (b : Fin models144.size) : lowerValues49_144[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models144[b.val]) := by
  fin_cases b
  · exact checked49_8.symm
  · exact checked49_43.symm
  · exact checked49_50.symm
  · exact checked49_60.symm

theorem liftedValue49_144 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x8001b13) = (-715425713470377775283806080000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x8001b13 models144 witnesses144 lowerValues49_144 deletionOK144 valuesOK49_144]
  decide +kernel

private def lowerValues51_144 : Array Int := #[481017585317646282192459849600, -1064167782133998570831101376000, -46816170414889254888464524800, -110351921304740136546812918400]

private theorem valuesOK51_144 (b : Fin models144.size) : lowerValues51_144[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models144[b.val]) := by
  fin_cases b
  · exact checked51_8.symm
  · exact checked51_43.symm
  · exact checked51_50.symm
  · exact checked51_60.symm

theorem liftedValue51_144 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x8001b13) = (-1480636577071963360147837939200) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x8001b13 models144 witnesses144 lowerValues51_144 deletionOK144 valuesOK51_144]
  decide +kernel

end Erdos23Certificate89H7Small
