import Erdos23Certificate90H8CoreHost140GramsMemoPureB38B41B47B49B51
import Erdos23Certificate90H8CoreBoost38Proof
import Erdos23Certificate90H8CoreBoost41Proof
import Erdos23Certificate90H8CoreQuad44Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreBoost47Proof
import Erdos23Certificate90H8CoreQuad48Proof
import Erdos23Certificate90H8CoreBoost49Proof
import Erdos23Certificate90H8CoreHalf50Proof
import Erdos23Certificate90H8CoreBoost51Proof
import Erdos23Certificate90H8CoreQuad53Proof
import Erdos23Certificate90H8CoreQuad54Proof
import Erdos23Certificate90H8HostPadding

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core Erdos23Enumeration

private theorem computedSymm140 : Symmetric host140 := by
  have eq : host140 = Erdos23Enumeration.matrix 8 68224787 := Erdos23Certificate90H8.padded_eq 68224787 padding140 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number140_Grams0 : (treeFast38 host140 tags140_4 + 0) = -39203495870131308725969812586173440 := by
  rw [add_zero]
  exact ((treeFastOK38 host140 tags140_4).trans (boostFastOK38 host140 tags140_4).symm).trans halfNumber140_38

theorem number140_Grams1 : (treeFast41 host140 tags140_4 + 0) = -495271636517724183735270977308723200 := by
  rw [add_zero]
  exact ((treeFastOK41 host140 tags140_4).trans (boostFastOK41 host140 tags140_4).symm).trans halfNumber140_41

theorem number140_Grams2 : (symFast44 host140 tags140_2 + 0) = -10747743249634566253050374199705600 := by
  rw [add_zero]
  exact ((symFastOK44 host140 tags140_2).trans (quadFastOK44 host140 computedSymm140 tags140_2 tagOK140_2).symm).trans halfNumber140_44

theorem number140_Grams3 : (treeFast46 host140 tags140_4 + 0) = 132743100439061171132202508639518720 := by
  rw [add_zero]
  exact ((treeFastOK46 host140 tags140_4).trans (halfFastOK46 host140 tags140_4).symm).trans halfNumber140_46

theorem number140_Grams4 : (treeFast47 host140 tags140_4 + 0) = -36507874488915731669675905519441920 := by
  rw [add_zero]
  exact ((treeFastOK47 host140 tags140_4).trans (boostFastOK47 host140 tags140_4).symm).trans halfNumber140_47

theorem number140_Grams5 : (symFast48 host140 tags140_3 + 0) = 10571597474302725560460946315468800 := by
  rw [add_zero]
  exact ((symFastOK48 host140 tags140_3).trans (quadFastOK48 host140 computedSymm140 tags140_3 tagOK140_3).symm).trans halfNumber140_48

theorem number140_Grams6 : (treeFast49 host140 tags140_4 + 0) = -93929317619050169888686073758126080 := by
  rw [add_zero]
  exact ((treeFastOK49 host140 tags140_4).trans (boostFastOK49 host140 tags140_4).symm).trans halfNumber140_49

theorem number140_Grams7 : (treeFast50 host140 tags140_4 + 0) = 146520145585575418269123131269017600 := by
  rw [add_zero]
  exact ((treeFastOK50 host140 tags140_4).trans (halfFastOK50 host140 tags140_4).symm).trans halfNumber140_50

theorem number140_Grams8 : (treeFast51 host140 tags140_4 + 0) = -68891934597589493128483226487667200 := by
  rw [add_zero]
  exact ((treeFastOK51 host140 tags140_4).trans (boostFastOK51 host140 tags140_4).symm).trans halfNumber140_51

theorem number140_Grams9 : (symFast53 host140 tags140_3 + 0) = 41531754618745161508246405420339200 := by
  rw [add_zero]
  exact ((symFastOK53 host140 tags140_3).trans (quadFastOK53 host140 computedSymm140 tags140_3 tagOK140_3).symm).trans halfNumber140_53

theorem number140_Grams10 : (symFast54 host140 tags140_3 + 0) = 230074544833503376027686819943219200 := by
  rw [add_zero]
  exact ((symFastOK54 host140 tags140_3).trans (quadFastOK54 host140 computedSymm140 tags140_3 tagOK140_3).symm).trans halfNumber140_54

end Erdos23Certificate90H8Core
