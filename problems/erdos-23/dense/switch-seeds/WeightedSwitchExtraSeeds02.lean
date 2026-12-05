import WeightedSwitchGraph
import WeightedSwitchExtraSeeds02Check00
import WeightedSwitchExtraSeeds02Check01

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace ExtraMinH56Seed02
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 10) tree :=
  (.split (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.bucket checked3))) (.split (.split (.bucket checked4) (.bucket checked5)) (.split (.bucket checked6) (.split (.bucket checked7) (.bucket checked8))))) (.split (.split (.split (.bucket checked9) (.bucket checked10)) (.split (.bucket checked11) (.bucket checked12))) (.split (.split (.bucket checked13) (.bucket checked14)) (.split (.bucket checked15) (.split (.bucket checked16) (.bucket checked17))))))
theorem closed : tree.checkUnsat 277 = true := by decide +kernel
def certificate : CertifiedSeed 10 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 10 verified.all 277 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end ExtraMinH56Seed02
end Erdos23SwitchSat
