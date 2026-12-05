import WeightedSwitchGraph
import WeightedSwitchNineSeed00Check00
import WeightedSwitchNineSeed00Check01

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace NineReducedH57Seed02
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.split (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2))) (.split (.bucket checked3) (.split (.bucket checked4) (.bucket checked5)))) (.split (.split (.bucket checked6) (.split (.bucket checked7) (.bucket checked8))) (.split (.split (.bucket checked9) (.bucket checked10)) (.split (.bucket checked11) (.bucket checked12)))))
theorem closed : tree.checkUnsat 199 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 verified.all 199 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end NineReducedH57Seed02
end Erdos23SwitchSat
