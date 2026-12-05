import WeightedSwitchGraph
import WeightedSwitchNineSeed03Check00
import WeightedSwitchNineSeed03Check01

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace NineReducedH57Seed11
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.bucket checked3))) (.split (.split (.bucket checked4) (.bucket checked5)) (.split (.bucket checked6) (.split (.bucket checked7) (.bucket checked8))))) (.split (.split (.split (.bucket checked9) (.bucket checked10)) (.split (.bucket checked11) (.split (.bucket checked12) (.bucket checked13)))) (.split (.split (.bucket checked14) (.bucket checked15)) (.split (.bucket checked16) (.split (.bucket checked17) (.bucket checked18))))))
theorem closed : tree.checkUnsat 293 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 verified.all 293 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end NineReducedH57Seed11
end Erdos23SwitchSat
