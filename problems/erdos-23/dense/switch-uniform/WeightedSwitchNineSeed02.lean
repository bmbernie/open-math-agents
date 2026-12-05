import WeightedSwitchGraph
import WeightedSwitchNineSeed02Check00
import WeightedSwitchNineSeed02Check01

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace NineReducedH57Seed04
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.split (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2))) (.split (.split (.bucket checked3) (.bucket checked4)) (.split (.bucket checked5) (.bucket checked6)))) (.split (.split (.bucket checked7) (.split (.bucket checked8) (.bucket checked9))) (.split (.split (.bucket checked10) (.bucket checked11)) (.split (.bucket checked12) (.bucket checked13)))))
theorem closed : tree.checkUnsat 212 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 verified.all 212 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end NineReducedH57Seed04
end Erdos23SwitchSat
