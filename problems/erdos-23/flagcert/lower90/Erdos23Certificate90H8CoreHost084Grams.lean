import Erdos23Certificate90H8CoreHost084GramsMixedPure
import Erdos23Certificate90H8CoreHalf38Proof
import Erdos23Certificate90H8CoreHalf41Proof
import Erdos23Certificate90H8CoreQuad44Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreHalf47Proof
import Erdos23Certificate90H8CoreQuad48Proof
import Erdos23Certificate90H8CoreHalf49Proof
import Erdos23Certificate90H8CoreHalf50Proof
import Erdos23Certificate90H8CoreHalf51Proof
import Erdos23Certificate90H8CoreQuad53Proof
import Erdos23Certificate90H8CoreQuad54Proof
import Erdos23Certificate90H8HostPadding

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core Erdos23Enumeration

private theorem computedSymm84 : Symmetric host84 := by
  have eq : host84 = Erdos23Enumeration.matrix 8 57619 := Erdos23Certificate90H8.padded_eq 57619 padding84 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number84_Grams0 : (treeFast38 host84 tags84_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host84 tags84_4).trans (halfFastOK38 host84 tags84_4).symm).trans halfNumber84_38

theorem number84_Grams1 : (treeFast41 host84 tags84_4 + 0) = 384232538962600728280094002433863680 := by
  rw [add_zero]
  exact ((treeFastOK41 host84 tags84_4).trans (halfFastOK41 host84 tags84_4).symm).trans halfNumber84_41

theorem number84_Grams2 : (symFast44 host84 tags84_2 + 0) = -73122589133244860655146399819366400 := by
  rw [add_zero]
  exact ((symFastOK44 host84 tags84_2).trans (quadFastOK44 host84 computedSymm84 tags84_2 tagOK84_2).symm).trans halfNumber84_44

theorem number84_Grams3 : (treeFast46 host84 tags84_4 + 0) = 679778402262279687953418465379676160 := by
  rw [add_zero]
  exact ((treeFastOK46 host84 tags84_4).trans (halfFastOK46 host84 tags84_4).symm).trans halfNumber84_46

theorem number84_Grams4 : (treeFast47 host84 tags84_4 + 0) = -48988228936215571330922921020108800 := by
  rw [add_zero]
  exact ((treeFastOK47 host84 tags84_4).trans (halfFastOK47 host84 tags84_4).symm).trans halfNumber84_47

theorem number84_Grams5 : (symFast48 host84 tags84_3 + 0) = -19966889219098759979661154863820800 := by
  rw [add_zero]
  exact ((symFastOK48 host84 tags84_3).trans (quadFastOK48 host84 computedSymm84 tags84_3 tagOK84_3).symm).trans halfNumber84_48

theorem number84_Grams6 : (treeFast49 host84 tags84_4 + 0) = 56952075030109907660563146395627520 := by
  rw [add_zero]
  exact ((treeFastOK49 host84 tags84_4).trans (halfFastOK49 host84 tags84_4).symm).trans halfNumber84_49

theorem number84_Grams7 : (treeFast50 host84 tags84_4 + 0) = -597931955461718746820381297330749440 := by
  rw [add_zero]
  exact ((treeFastOK50 host84 tags84_4).trans (halfFastOK50 host84 tags84_4).symm).trans halfNumber84_50

theorem number84_Grams8 : (treeFast51 host84 tags84_4 + 0) = -95794162943322365811763653858201600 := by
  rw [add_zero]
  exact ((treeFastOK51 host84 tags84_4).trans (halfFastOK51 host84 tags84_4).symm).trans halfNumber84_51

theorem number84_Grams9 : (symFast53 host84 tags84_3 + 0) = -196835636934808104758842589868288000 := by
  rw [add_zero]
  exact ((symFastOK53 host84 tags84_3).trans (quadFastOK53 host84 computedSymm84 tags84_3 tagOK84_3).symm).trans halfNumber84_53

theorem number84_Grams10 : (symFast54 host84 tags84_3 + 0) = 126934016178773468904830005601894400 := by
  rw [add_zero]
  exact ((symFastOK54 host84 tags84_3).trans (quadFastOK54 host84 computedSymm84 tags84_3 tagOK84_3).symm).trans halfNumber84_54

end Erdos23Certificate90H8Core
