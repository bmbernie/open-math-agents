import Erdos23Certificate90H8CoreHost341GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm341 : Symmetric host341 := by
  have eq : host341 = Erdos23Enumeration.matrix 8 301491 := Erdos23Certificate90H8.padded_eq 301491 padding341 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number341_Grams0 : (treeFast38 host341 tags341_4 + 0) = 1693511815196689695425193596439920640 := by
  rw [add_zero]
  exact ((treeFastOK38 host341 tags341_4).trans (boostFastOK38 host341 tags341_4).symm).trans halfNumber341_38

theorem number341_Grams1 : (treeFast41 host341 tags341_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host341 tags341_4).trans (boostFastOK41 host341 tags341_4).symm).trans halfNumber341_41

theorem number341_Grams2 : (symFast44 host341 tags341_2 + 0) = -11004663060632173176737254637568000 := by
  rw [add_zero]
  exact ((symFastOK44 host341 tags341_2).trans (quadFastOK44 host341 computedSymm341 tags341_2 tagOK341_2).symm).trans halfNumber341_44

theorem number341_Grams3 : (treeFast46 host341 tags341_4 + 0) = 128129357490957818650602914777395200 := by
  rw [add_zero]
  exact ((treeFastOK46 host341 tags341_4).trans (halfFastOK46 host341 tags341_4).symm).trans halfNumber341_46

theorem number341_Grams4 : (treeFast47 host341 tags341_4 + 0) = -3335893772169399564764028719063040 := by
  rw [add_zero]
  exact ((treeFastOK47 host341 tags341_4).trans (boostFastOK47 host341 tags341_4).symm).trans halfNumber341_47

theorem number341_Grams5 : (symFast48 host341 tags341_3 + 0) = -241291251983144205878156543742566400 := by
  rw [add_zero]
  exact ((symFastOK48 host341 tags341_3).trans (quadFastOK48 host341 computedSymm341 tags341_3 tagOK341_3).symm).trans halfNumber341_48

theorem number341_Grams6 : (treeFast49 host341 tags341_4 + 0) = 935292807335323846217997952187719680 := by
  rw [add_zero]
  exact ((treeFastOK49 host341 tags341_4).trans (boostFastOK49 host341 tags341_4).symm).trans halfNumber341_49

theorem number341_Grams7 : (treeFast50 host341 tags341_4 + 0) = 277721758397361101654429605384519680 := by
  rw [add_zero]
  exact ((treeFastOK50 host341 tags341_4).trans (halfFastOK50 host341 tags341_4).symm).trans halfNumber341_50

theorem number341_Grams8 : (treeFast51 host341 tags341_4 + 0) = 86897254827663916576238769389614080 := by
  rw [add_zero]
  exact ((treeFastOK51 host341 tags341_4).trans (boostFastOK51 host341 tags341_4).symm).trans halfNumber341_51

theorem number341_Grams9 : (symFast53 host341 tags341_3 + 0) = 40258213514541572642217910474905600 := by
  rw [add_zero]
  exact ((symFastOK53 host341 tags341_3).trans (quadFastOK53 host341 computedSymm341 tags341_3 tagOK341_3).symm).trans halfNumber341_53

theorem number341_Grams10 : (symFast54 host341 tags341_3 + 0) = -149656354048637215350857743564800000 := by
  rw [add_zero]
  exact ((symFastOK54 host341 tags341_3).trans (quadFastOK54 host341 computedSymm341 tags341_3 tagOK341_3).symm).trans halfNumber341_54

end Erdos23Certificate90H8Core
