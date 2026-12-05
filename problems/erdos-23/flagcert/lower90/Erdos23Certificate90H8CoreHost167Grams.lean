import Erdos23Certificate90H8CoreHost167GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm167 : Symmetric host167 := by
  have eq : host167 = Erdos23Enumeration.matrix 8 269075 := Erdos23Certificate90H8.padded_eq 269075 padding167 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number167_Grams0 : (treeFast38 host167 tags167_4 + 0) = -22854067783860760324084593184296960 := by
  rw [add_zero]
  exact ((treeFastOK38 host167 tags167_4).trans (boostFastOK38 host167 tags167_4).symm).trans halfNumber167_38

theorem number167_Grams1 : (treeFast41 host167 tags167_4 + 0) = 188995380488139746673785069632419840 := by
  rw [add_zero]
  exact ((treeFastOK41 host167 tags167_4).trans (boostFastOK41 host167 tags167_4).symm).trans halfNumber167_41

theorem number167_Grams2 : (symFast44 host167 tags167_2 + 0) = 18514720382892370587703974238617600 := by
  rw [add_zero]
  exact ((symFastOK44 host167 tags167_2).trans (quadFastOK44 host167 computedSymm167 tags167_2 tagOK167_2).symm).trans halfNumber167_44

theorem number167_Grams3 : (treeFast46 host167 tags167_4 + 0) = 969035195457393179283820366831226880 := by
  rw [add_zero]
  exact ((treeFastOK46 host167 tags167_4).trans (halfFastOK46 host167 tags167_4).symm).trans halfNumber167_46

theorem number167_Grams4 : (treeFast47 host167 tags167_4 + 0) = 177239612489293510123716695304314880 := by
  rw [add_zero]
  exact ((treeFastOK47 host167 tags167_4).trans (boostFastOK47 host167 tags167_4).symm).trans halfNumber167_47

theorem number167_Grams5 : (symFast48 host167 tags167_3 + 0) = 19476307127163946891624929658368000 := by
  rw [add_zero]
  exact ((symFastOK48 host167 tags167_3).trans (quadFastOK48 host167 computedSymm167 tags167_3 tagOK167_3).symm).trans halfNumber167_48

theorem number167_Grams6 : (treeFast49 host167 tags167_4 + 0) = -485140012177971022864602995718512640 := by
  rw [add_zero]
  exact ((treeFastOK49 host167 tags167_4).trans (boostFastOK49 host167 tags167_4).symm).trans halfNumber167_49

theorem number167_Grams7 : (treeFast50 host167 tags167_4 + 0) = 471977103193624084424354383243714560 := by
  rw [add_zero]
  exact ((treeFastOK50 host167 tags167_4).trans (halfFastOK50 host167 tags167_4).symm).trans halfNumber167_50

theorem number167_Grams8 : (treeFast51 host167 tags167_4 + 0) = -28768237705144409003681046745774080 := by
  rw [add_zero]
  exact ((treeFastOK51 host167 tags167_4).trans (boostFastOK51 host167 tags167_4).symm).trans halfNumber167_51

theorem number167_Grams9 : (symFast53 host167 tags167_3 + 0) = 5603091215226349478402968551475200 := by
  rw [add_zero]
  exact ((symFastOK53 host167 tags167_3).trans (quadFastOK53 host167 computedSymm167 tags167_3 tagOK167_3).symm).trans halfNumber167_53

theorem number167_Grams10 : (symFast54 host167 tags167_3 + 0) = 274894779661983690693905966520729600 := by
  rw [add_zero]
  exact ((symFastOK54 host167 tags167_3).trans (quadFastOK54 host167 computedSymm167 tags167_3 tagOK167_3).symm).trans halfNumber167_54

end Erdos23Certificate90H8Core
