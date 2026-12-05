import Erdos23Certificate90H8CoreHost359GramsMixedPure0
import Erdos23Certificate90H8CoreHost359GramsMixedPure1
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

private theorem computedSymm359 : Symmetric host359 := by
  have eq : host359 = Erdos23Enumeration.matrix 8 67151283 := Erdos23Certificate90H8.padded_eq 67151283 padding359 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number359_Grams0 : (treeFast38 host359 tags359_4 + 0) = -59797235308978048367362867750932480 := by
  rw [add_zero]
  exact ((treeFastOK38 host359 tags359_4).trans (halfFastOK38 host359 tags359_4).symm).trans halfNumber359_38

theorem number359_Grams1 : (treeFast41 host359 tags359_4 + 0) = 18274149950690773749803296796098560 := by
  rw [add_zero]
  exact ((treeFastOK41 host359 tags359_4).trans (halfFastOK41 host359 tags359_4).symm).trans halfNumber359_41

theorem number359_Grams2 : (symFast44 host359 tags359_2 + 0) = 67873775459703871353469239081369600 := by
  rw [add_zero]
  exact ((symFastOK44 host359 tags359_2).trans (quadFastOK44 host359 computedSymm359 tags359_2 tagOK359_2).symm).trans halfNumber359_44

theorem number359_Grams3 : (treeFast46 host359 tags359_4 + 0) = 902209996855721598459552345610321920 := by
  rw [add_zero]
  exact ((treeFastOK46 host359 tags359_4).trans (halfFastOK46 host359 tags359_4).symm).trans halfNumber359_46

theorem number359_Grams4 : (treeFast47 host359 tags359_4 + 0) = 411731577421920117610800767016130560 := by
  rw [add_zero]
  exact ((treeFastOK47 host359 tags359_4).trans (halfFastOK47 host359 tags359_4).symm).trans halfNumber359_47

theorem number359_Grams5 : (symFast48 host359 tags359_3 + 0) = 186330446751211970562402008716339200 := by
  rw [add_zero]
  exact ((symFastOK48 host359 tags359_3).trans (quadFastOK48 host359 computedSymm359 tags359_3 tagOK359_3).symm).trans halfNumber359_48

theorem number359_Grams6 : (treeFast49 host359 tags359_4 + 0) = -401773656995370152481696601926574080 := by
  rw [add_zero]
  exact ((treeFastOK49 host359 tags359_4).trans (halfFastOK49 host359 tags359_4).symm).trans halfNumber359_49

theorem number359_Grams7 : (treeFast50 host359 tags359_4 + 0) = 703778149588479272478020746621992960 := by
  rw [add_zero]
  exact ((treeFastOK50 host359 tags359_4).trans (halfFastOK50 host359 tags359_4).symm).trans halfNumber359_50

theorem number359_Grams8 : (treeFast51 host359 tags359_4 + 0) = -90891152539029586730163518340679680 := by
  rw [add_zero]
  exact ((treeFastOK51 host359 tags359_4).trans (halfFastOK51 host359 tags359_4).symm).trans halfNumber359_51

theorem number359_Grams9 : (symFast53 host359 tags359_3 + 0) = -117820741664544685841284669015603200 := by
  rw [add_zero]
  exact ((symFastOK53 host359 tags359_3).trans (quadFastOK53 host359 computedSymm359 tags359_3 tagOK359_3).symm).trans halfNumber359_53

theorem number359_Grams10 : (symFast54 host359 tags359_3 + 0) = -20680129725300037267916235846451200 := by
  rw [add_zero]
  exact ((symFastOK54 host359 tags359_3).trans (quadFastOK54 host359 computedSymm359 tags359_3 tagOK359_3).symm).trans halfNumber359_54

end Erdos23Certificate90H8Core
