import Erdos23Certificate90H8CoreHost321GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm321 : Symmetric host321 := by
  have eq : host321 = Erdos23Enumeration.matrix 8 67242419 := Erdos23Certificate90H8.padded_eq 67242419 padding321 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number321_Grams0 : (treeFast38 host321 tags321_4 + 0) = 323627260364907907257321067049287680 := by
  rw [add_zero]
  exact ((treeFastOK38 host321 tags321_4).trans (boostFastOK38 host321 tags321_4).symm).trans halfNumber321_38

theorem number321_Grams1 : (treeFast41 host321 tags321_4 + 0) = -365690514696299572756445674699253760 := by
  rw [add_zero]
  exact ((treeFastOK41 host321 tags321_4).trans (boostFastOK41 host321 tags321_4).symm).trans halfNumber321_41

theorem number321_Grams2 : (symFast44 host321 tags321_2 + 0) = -1344237352460849082452400827596800 := by
  rw [add_zero]
  exact ((symFastOK44 host321 tags321_2).trans (quadFastOK44 host321 computedSymm321 tags321_2 tagOK321_2).symm).trans halfNumber321_44

theorem number321_Grams3 : (treeFast46 host321 tags321_4 + 0) = -190658066431920386282853918367334400 := by
  rw [add_zero]
  exact ((treeFastOK46 host321 tags321_4).trans (halfFastOK46 host321 tags321_4).symm).trans halfNumber321_46

theorem number321_Grams4 : (treeFast47 host321 tags321_4 + 0) = -394577183972153311417708271101071360 := by
  rw [add_zero]
  exact ((treeFastOK47 host321 tags321_4).trans (boostFastOK47 host321 tags321_4).symm).trans halfNumber321_47

theorem number321_Grams5 : (symFast48 host321 tags321_3 + 0) = -273654622456679805805828215300556800 := by
  rw [add_zero]
  exact ((symFastOK48 host321 tags321_3).trans (quadFastOK48 host321 computedSymm321 tags321_3 tagOK321_3).symm).trans halfNumber321_48

theorem number321_Grams6 : (treeFast49 host321 tags321_4 + 0) = 530097476192894062313958214074101760 := by
  rw [add_zero]
  exact ((treeFastOK49 host321 tags321_4).trans (boostFastOK49 host321 tags321_4).symm).trans halfNumber321_49

theorem number321_Grams7 : (treeFast50 host321 tags321_4 + 0) = -827347109759002052173422494297395200 := by
  rw [add_zero]
  exact ((treeFastOK50 host321 tags321_4).trans (halfFastOK50 host321 tags321_4).symm).trans halfNumber321_50

theorem number321_Grams8 : (treeFast51 host321 tags321_4 + 0) = -67918450788046626306853022063308800 := by
  rw [add_zero]
  exact ((treeFastOK51 host321 tags321_4).trans (boostFastOK51 host321 tags321_4).symm).trans halfNumber321_51

theorem number321_Grams9 : (symFast53 host321 tags321_3 + 0) = 153406166907144582209905846775193600 := by
  rw [add_zero]
  exact ((symFastOK53 host321 tags321_3).trans (quadFastOK53 host321 computedSymm321 tags321_3 tagOK321_3).symm).trans halfNumber321_53

theorem number321_Grams10 : (symFast54 host321 tags321_3 + 0) = -317760432944137010656353214444339200 := by
  rw [add_zero]
  exact ((symFastOK54 host321 tags321_3).trans (quadFastOK54 host321 computedSymm321 tags321_3 tagOK321_3).symm).trans halfNumber321_54

end Erdos23Certificate90H8Core
