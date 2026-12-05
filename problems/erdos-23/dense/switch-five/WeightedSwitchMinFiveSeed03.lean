import WeightedSwitchGraph
import WeightedSwitchMinFiveSeed03Check00
import WeightedSwitchMinFiveSeed03Check01
import WeightedSwitchMinFiveSeed03Check02

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace Min5ReducedH58Seed03
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 8) tree :=
  (.split (.split (.split (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2))) (.split (.bucket checked3) (.split (.bucket checked4) (.bucket checked5)))) (.split (.split (.bucket checked6) (.split (.bucket checked7) (.bucket checked8))) (.split (.split (.bucket checked9) (.bucket checked10)) (.split (.bucket checked11) (.bucket checked12))))) (.split (.split (.split (.bucket checked13) (.split (.bucket checked14) (.bucket checked15))) (.split (.bucket checked16) (.split (.bucket checked17) (.bucket checked18)))) (.split (.split (.bucket checked19) (.split (.bucket checked20) (.bucket checked21))) (.split (.split (.bucket checked22) (.bucket checked23)) (.split (.bucket checked24) (.bucket checked25))))))
theorem closed : tree.checkUnsat 404 = true := by decide +kernel
def certificate : CertifiedSeed 8 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 8 verified.all 404 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end Min5ReducedH58Seed03
end Erdos23SwitchSat
