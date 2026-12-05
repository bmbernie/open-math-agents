import WeightedSwitchGraph
import WeightedSwitchExtraSeeds01Check00
import WeightedSwitchExtraSeeds01Check01

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace ExtraMinH56Seed01
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 10) tree :=
  (.split (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.bucket checked3))) (.split (.split (.bucket checked4) (.bucket checked5)) (.split (.bucket checked6) (.bucket checked7)))) (.split (.split (.split (.bucket checked8) (.bucket checked9)) (.split (.bucket checked10) (.bucket checked11))) (.split (.split (.bucket checked12) (.bucket checked13)) (.split (.bucket checked14) (.bucket checked15)))))
theorem closed : tree.checkUnsat 243 = true := by decide +kernel
def certificate : CertifiedSeed 10 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 10 verified.all 243 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end ExtraMinH56Seed01
end Erdos23SwitchSat
