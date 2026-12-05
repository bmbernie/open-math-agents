import Erdos23Certificate90H8CoreHost095GramsMemoPureB38B41B47B49B510
import Erdos23Certificate90H8CoreHost095GramsMemoPureB38B41B47B49B511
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

private theorem computedSymm95 : Symmetric host95 := by
  have eq : host95 = Erdos23Enumeration.matrix 8 12804371 := Erdos23Certificate90H8.padded_eq 12804371 padding95 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number95_Grams0 : (treeFast38 host95 tags95_4 + 0) = 145151860544427557814063458267658240 := by
  rw [add_zero]
  exact ((treeFastOK38 host95 tags95_4).trans (boostFastOK38 host95 tags95_4).symm).trans halfNumber95_38

theorem number95_Grams1 : (treeFast41 host95 tags95_4 + 0) = 221475642004701570918016070686126080 := by
  rw [add_zero]
  exact ((treeFastOK41 host95 tags95_4).trans (boostFastOK41 host95 tags95_4).symm).trans halfNumber95_41

theorem number95_Grams2 : (symFast44 host95 tags95_2 + 0) = -63394062626376122661172445007052800 := by
  rw [add_zero]
  exact ((symFastOK44 host95 tags95_2).trans (quadFastOK44 host95 computedSymm95 tags95_2 tagOK95_2).symm).trans halfNumber95_44

theorem number95_Grams3 : (treeFast46 host95 tags95_4 + 0) = -1048816357994221888767537295217111040 := by
  rw [add_zero]
  exact ((treeFastOK46 host95 tags95_4).trans (halfFastOK46 host95 tags95_4).symm).trans halfNumber95_46

theorem number95_Grams4 : (treeFast47 host95 tags95_4 + 0) = -490407375871711612745817419601469440 := by
  rw [add_zero]
  exact ((treeFastOK47 host95 tags95_4).trans (boostFastOK47 host95 tags95_4).symm).trans halfNumber95_47

theorem number95_Grams5 : (symFast48 host95 tags95_3 + 0) = -374652733590923279987417425742131200 := by
  rw [add_zero]
  exact ((symFastOK48 host95 tags95_3).trans (quadFastOK48 host95 computedSymm95 tags95_3 tagOK95_3).symm).trans halfNumber95_48

theorem number95_Grams6 : (treeFast49 host95 tags95_4 + 0) = -497430441715049506822455321274736640 := by
  rw [add_zero]
  exact ((treeFastOK49 host95 tags95_4).trans (boostFastOK49 host95 tags95_4).symm).trans halfNumber95_49

theorem number95_Grams7 : (treeFast50 host95 tags95_4 + 0) = -367649084070205786640125174721126400 := by
  rw [add_zero]
  exact ((treeFastOK50 host95 tags95_4).trans (halfFastOK50 host95 tags95_4).symm).trans halfNumber95_50

theorem number95_Grams8 : (treeFast51 host95 tags95_4 + 0) = 290664793141271291490741774932659200 := by
  rw [add_zero]
  exact ((treeFastOK51 host95 tags95_4).trans (boostFastOK51 host95 tags95_4).symm).trans halfNumber95_51

theorem number95_Grams9 : (symFast53 host95 tags95_3 + 0) = 554492407836507127763456742118041600 := by
  rw [add_zero]
  exact ((symFastOK53 host95 tags95_3).trans (quadFastOK53 host95 computedSymm95 tags95_3 tagOK95_3).symm).trans halfNumber95_53

theorem number95_Grams10 : (symFast54 host95 tags95_3 + 0) = 78134904227737220433490547756236800 := by
  rw [add_zero]
  exact ((symFastOK54 host95 tags95_3).trans (quadFastOK54 host95 computedSymm95 tags95_3 tagOK95_3).symm).trans halfNumber95_54

end Erdos23Certificate90H8Core
