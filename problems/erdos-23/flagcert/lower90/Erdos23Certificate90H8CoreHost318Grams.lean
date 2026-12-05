import Erdos23Certificate90H8CoreHost318GramsMemoPureB38B41B47B49B510
import Erdos23Certificate90H8CoreHost318GramsMemoPureB38B41B47B49B511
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

private theorem computedSymm318 : Symmetric host318 := by
  have eq : host318 = Erdos23Enumeration.matrix 8 8456627 := Erdos23Certificate90H8.padded_eq 8456627 padding318 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number318_Grams0 : (treeFast38 host318 tags318_4 + 0) = 394181397483022604258301671733288960 := by
  rw [add_zero]
  exact ((treeFastOK38 host318 tags318_4).trans (boostFastOK38 host318 tags318_4).symm).trans halfNumber318_38

theorem number318_Grams1 : (treeFast41 host318 tags318_4 + 0) = -327596826064834946626687498387046400 := by
  rw [add_zero]
  exact ((treeFastOK41 host318 tags318_4).trans (boostFastOK41 host318 tags318_4).symm).trans halfNumber318_41

theorem number318_Grams2 : (symFast44 host318 tags318_2 + 0) = -53587174446866345349879408358195200 := by
  rw [add_zero]
  exact ((symFastOK44 host318 tags318_2).trans (quadFastOK44 host318 computedSymm318 tags318_2 tagOK318_2).symm).trans halfNumber318_44

theorem number318_Grams3 : (treeFast46 host318 tags318_4 + 0) = -1162726580439888281612509401450086400 := by
  rw [add_zero]
  exact ((treeFastOK46 host318 tags318_4).trans (halfFastOK46 host318 tags318_4).symm).trans halfNumber318_46

theorem number318_Grams4 : (treeFast47 host318 tags318_4 + 0) = 184758631533289011987984828788305920 := by
  rw [add_zero]
  exact ((treeFastOK47 host318 tags318_4).trans (boostFastOK47 host318 tags318_4).symm).trans halfNumber318_47

theorem number318_Grams5 : (symFast48 host318 tags318_3 + 0) = -277946828948553025637486810846361600 := by
  rw [add_zero]
  exact ((symFastOK48 host318 tags318_3).trans (quadFastOK48 host318 computedSymm318 tags318_3 tagOK318_3).symm).trans halfNumber318_48

theorem number318_Grams6 : (treeFast49 host318 tags318_4 + 0) = -1324512522974882620854701166699601920 := by
  rw [add_zero]
  exact ((treeFastOK49 host318 tags318_4).trans (boostFastOK49 host318 tags318_4).symm).trans halfNumber318_49

theorem number318_Grams7 : (treeFast50 host318 tags318_4 + 0) = -95333707713169482042286296848056320 := by
  rw [add_zero]
  exact ((treeFastOK50 host318 tags318_4).trans (halfFastOK50 host318 tags318_4).symm).trans halfNumber318_50

theorem number318_Grams8 : (treeFast51 host318 tags318_4 + 0) = 31479944558316631854070791575347200 := by
  rw [add_zero]
  exact ((treeFastOK51 host318 tags318_4).trans (boostFastOK51 host318 tags318_4).symm).trans halfNumber318_51

theorem number318_Grams9 : (symFast53 host318 tags318_3 + 0) = 42625308766560180934258491522508800 := by
  rw [add_zero]
  exact ((symFastOK53 host318 tags318_3).trans (quadFastOK53 host318 computedSymm318 tags318_3 tagOK318_3).symm).trans halfNumber318_53

theorem number318_Grams10 : (symFast54 host318 tags318_3 + 0) = 12949034087289455719750091656396800 := by
  rw [add_zero]
  exact ((symFastOK54 host318 tags318_3).trans (quadFastOK54 host318 computedSymm318 tags318_3 tagOK318_3).symm).trans halfNumber318_54

end Erdos23Certificate90H8Core
