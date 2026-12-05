import Erdos23Certificate90H8CoreHost322GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm322 : Symmetric host322 := by
  have eq : host322 = Erdos23Enumeration.matrix 8 1051059 := Erdos23Certificate90H8.padded_eq 1051059 padding322 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number322_Grams0 : (treeFast38 host322 tags322_4 + 0) = 615426166556075965115011642156892160 := by
  rw [add_zero]
  exact ((treeFastOK38 host322 tags322_4).trans (boostFastOK38 host322 tags322_4).symm).trans halfNumber322_38

theorem number322_Grams1 : (treeFast41 host322 tags322_4 + 0) = 629563703786820180495333726892462080 := by
  rw [add_zero]
  exact ((treeFastOK41 host322 tags322_4).trans (boostFastOK41 host322 tags322_4).symm).trans halfNumber322_41

theorem number322_Grams2 : (symFast44 host322 tags322_2 + 0) = -14833530004235333568093389478297600 := by
  rw [add_zero]
  exact ((symFastOK44 host322 tags322_2).trans (quadFastOK44 host322 computedSymm322 tags322_2 tagOK322_2).symm).trans halfNumber322_44

theorem number322_Grams3 : (treeFast46 host322 tags322_4 + 0) = -120802627668845723744054765883617280 := by
  rw [add_zero]
  exact ((treeFastOK46 host322 tags322_4).trans (halfFastOK46 host322 tags322_4).symm).trans halfNumber322_46

theorem number322_Grams4 : (treeFast47 host322 tags322_4 + 0) = 178952395422453467064932550927421440 := by
  rw [add_zero]
  exact ((treeFastOK47 host322 tags322_4).trans (boostFastOK47 host322 tags322_4).symm).trans halfNumber322_47

theorem number322_Grams5 : (symFast48 host322 tags322_3 + 0) = -83040554266998047637796169183692800 := by
  rw [add_zero]
  exact ((symFastOK48 host322 tags322_3).trans (quadFastOK48 host322 computedSymm322 tags322_3 tagOK322_3).symm).trans halfNumber322_48

theorem number322_Grams6 : (treeFast49 host322 tags322_4 + 0) = 1075068631957358552322302585175490560 := by
  rw [add_zero]
  exact ((treeFastOK49 host322 tags322_4).trans (boostFastOK49 host322 tags322_4).symm).trans halfNumber322_49

theorem number322_Grams7 : (treeFast50 host322 tags322_4 + 0) = 307917785810368095979966266351329280 := by
  rw [add_zero]
  exact ((treeFastOK50 host322 tags322_4).trans (halfFastOK50 host322 tags322_4).symm).trans halfNumber322_50

theorem number322_Grams8 : (treeFast51 host322 tags322_4 + 0) = 76071238331318046427128443075082240 := by
  rw [add_zero]
  exact ((treeFastOK51 host322 tags322_4).trans (boostFastOK51 host322 tags322_4).symm).trans halfNumber322_51

theorem number322_Grams9 : (symFast53 host322 tags322_3 + 0) = 121200917835563677651127442517555200 := by
  rw [add_zero]
  exact ((symFastOK53 host322 tags322_3).trans (quadFastOK53 host322 computedSymm322 tags322_3 tagOK322_3).symm).trans halfNumber322_53

theorem number322_Grams10 : (symFast54 host322 tags322_3 + 0) = -190916746571940562820799950399078400 := by
  rw [add_zero]
  exact ((symFastOK54 host322 tags322_3).trans (quadFastOK54 host322 computedSymm322 tags322_3 tagOK322_3).symm).trans halfNumber322_54

end Erdos23Certificate90H8Core
