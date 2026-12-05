import Erdos23Certificate90H8CoreHost166GramsMemoPureB38B41B47B49B510
import Erdos23Certificate90H8CoreHost166GramsMemoPureB38B41B47B49B511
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

private theorem computedSymm166 : Symmetric host166 := by
  have eq : host166 = Erdos23Enumeration.matrix 8 69409555 := Erdos23Certificate90H8.padded_eq 69409555 padding166 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number166_Grams0 : (treeFast38 host166 tags166_4 + 0) = -554444315706421488757343624115148800 := by
  rw [add_zero]
  exact ((treeFastOK38 host166 tags166_4).trans (boostFastOK38 host166 tags166_4).symm).trans halfNumber166_38

theorem number166_Grams1 : (treeFast41 host166 tags166_4 + 0) = -296807207252163205873678551936184320 := by
  rw [add_zero]
  exact ((treeFastOK41 host166 tags166_4).trans (boostFastOK41 host166 tags166_4).symm).trans halfNumber166_41

theorem number166_Grams2 : (symFast44 host166 tags166_2 + 0) = -31405817484502475776241046832742400 := by
  rw [add_zero]
  exact ((symFastOK44 host166 tags166_2).trans (quadFastOK44 host166 computedSymm166 tags166_2 tagOK166_2).symm).trans halfNumber166_44

theorem number166_Grams3 : (treeFast46 host166 tags166_4 + 0) = -147161721120393885592027958926848000 := by
  rw [add_zero]
  exact ((treeFastOK46 host166 tags166_4).trans (halfFastOK46 host166 tags166_4).symm).trans halfNumber166_46

theorem number166_Grams4 : (treeFast47 host166 tags166_4 + 0) = 655899142849329301620311463701913600 := by
  rw [add_zero]
  exact ((treeFastOK47 host166 tags166_4).trans (boostFastOK47 host166 tags166_4).symm).trans halfNumber166_47

theorem number166_Grams5 : (symFast48 host166 tags166_3 + 0) = -350417189826942688162657820884377600 := by
  rw [add_zero]
  exact ((symFastOK48 host166 tags166_3).trans (quadFastOK48 host166 computedSymm166 tags166_3 tagOK166_3).symm).trans halfNumber166_48

theorem number166_Grams6 : (treeFast49 host166 tags166_4 + 0) = -1991066017206069077878992595733729280 := by
  rw [add_zero]
  exact ((treeFastOK49 host166 tags166_4).trans (boostFastOK49 host166 tags166_4).symm).trans halfNumber166_49

theorem number166_Grams7 : (treeFast50 host166 tags166_4 + 0) = -348420473167653178389329798565457920 := by
  rw [add_zero]
  exact ((treeFastOK50 host166 tags166_4).trans (halfFastOK50 host166 tags166_4).symm).trans halfNumber166_50

theorem number166_Grams8 : (treeFast51 host166 tags166_4 + 0) = 61927970387358905457571997872896000 := by
  rw [add_zero]
  exact ((treeFastOK51 host166 tags166_4).trans (boostFastOK51 host166 tags166_4).symm).trans halfNumber166_51

theorem number166_Grams9 : (symFast53 host166 tags166_3 + 0) = -50277120400729711746421465132339200 := by
  rw [add_zero]
  exact ((symFastOK53 host166 tags166_3).trans (quadFastOK53 host166 computedSymm166 tags166_3 tagOK166_3).symm).trans halfNumber166_53

theorem number166_Grams10 : (symFast54 host166 tags166_3 + 0) = -25214343105923258083098970506854400 := by
  rw [add_zero]
  exact ((symFastOK54 host166 tags166_3).trans (quadFastOK54 host166 computedSymm166 tags166_3 tagOK166_3).symm).trans halfNumber166_54

end Erdos23Certificate90H8Core
