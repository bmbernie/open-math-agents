import Erdos23Certificate90H8CoreHost103GramsMemoPureB38B41B47B49B510
import Erdos23Certificate90H8CoreHost103GramsMemoPureB38B41B47B49B511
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

private theorem computedSymm103 : Symmetric host103 := by
  have eq : host103 = Erdos23Enumeration.matrix 8 71524627 := Erdos23Certificate90H8.padded_eq 71524627 padding103 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number103_Grams0 : (treeFast38 host103 tags103_4 + 0) = 28363563513324836702508653026099200 := by
  rw [add_zero]
  exact ((treeFastOK38 host103 tags103_4).trans (boostFastOK38 host103 tags103_4).symm).trans halfNumber103_38

theorem number103_Grams1 : (treeFast41 host103 tags103_4 + 0) = -454019269764346512168246531880181760 := by
  rw [add_zero]
  exact ((treeFastOK41 host103 tags103_4).trans (boostFastOK41 host103 tags103_4).symm).trans halfNumber103_41

theorem number103_Grams2 : (symFast44 host103 tags103_2 + 0) = -31519345100283505433101987794124800 := by
  rw [add_zero]
  exact ((symFastOK44 host103 tags103_2).trans (quadFastOK44 host103 computedSymm103 tags103_2 tagOK103_2).symm).trans halfNumber103_44

theorem number103_Grams3 : (treeFast46 host103 tags103_4 + 0) = 156318039994211126918529566468751360 := by
  rw [add_zero]
  exact ((treeFastOK46 host103 tags103_4).trans (halfFastOK46 host103 tags103_4).symm).trans halfNumber103_46

theorem number103_Grams4 : (treeFast47 host103 tags103_4 + 0) = 95429540872990450324624489592094720 := by
  rw [add_zero]
  exact ((treeFastOK47 host103 tags103_4).trans (boostFastOK47 host103 tags103_4).symm).trans halfNumber103_47

theorem number103_Grams5 : (symFast48 host103 tags103_3 + 0) = -62660252907234722849202961143091200 := by
  rw [add_zero]
  exact ((symFastOK48 host103 tags103_3).trans (quadFastOK48 host103 computedSymm103 tags103_3 tagOK103_3).symm).trans halfNumber103_48

theorem number103_Grams6 : (treeFast49 host103 tags103_4 + 0) = -889005655649626157052829702249021440 := by
  rw [add_zero]
  exact ((treeFastOK49 host103 tags103_4).trans (boostFastOK49 host103 tags103_4).symm).trans halfNumber103_49

theorem number103_Grams7 : (treeFast50 host103 tags103_4 + 0) = -223472350579558221981645317097062400 := by
  rw [add_zero]
  exact ((treeFastOK50 host103 tags103_4).trans (halfFastOK50 host103 tags103_4).symm).trans halfNumber103_50

theorem number103_Grams8 : (treeFast51 host103 tags103_4 + 0) = 213613523321652634967596886952099840 := by
  rw [add_zero]
  exact ((treeFastOK51 host103 tags103_4).trans (boostFastOK51 host103 tags103_4).symm).trans halfNumber103_51

theorem number103_Grams9 : (symFast53 host103 tags103_3 + 0) = 556467211407229745148982705774694400 := by
  rw [add_zero]
  exact ((symFastOK53 host103 tags103_3).trans (quadFastOK53 host103 computedSymm103 tags103_3 tagOK103_3).symm).trans halfNumber103_53

theorem number103_Grams10 : (symFast54 host103 tags103_3 + 0) = -19904165011270718351071507729612800 := by
  rw [add_zero]
  exact ((symFastOK54 host103 tags103_3).trans (quadFastOK54 host103 computedSymm103 tags103_3 tagOK103_3).symm).trans halfNumber103_54

end Erdos23Certificate90H8Core
