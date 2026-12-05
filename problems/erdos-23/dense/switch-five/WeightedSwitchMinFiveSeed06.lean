import WeightedSwitchGraph
import WeightedSwitchMinFiveSeed06Check00
import WeightedSwitchMinFiveSeed06Check01
import WeightedSwitchMinFiveSeed06Check02

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace Min5ReducedH59Seed06
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 7) tree :=
  (.split (.split (.split (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2))) (.split (.split (.bucket checked3) (.bucket checked4)) (.split (.bucket checked5) (.bucket checked6)))) (.split (.split (.bucket checked7) (.split (.bucket checked8) (.bucket checked9))) (.split (.split (.bucket checked10) (.bucket checked11)) (.split (.bucket checked12) (.bucket checked13))))) (.split (.split (.split (.bucket checked14) (.split (.bucket checked15) (.bucket checked16))) (.split (.split (.bucket checked17) (.bucket checked18)) (.split (.bucket checked19) (.bucket checked20)))) (.split (.split (.bucket checked21) (.split (.bucket checked22) (.bucket checked23))) (.split (.split (.bucket checked24) (.bucket checked25)) (.split (.bucket checked26) (.bucket checked27))))))
theorem closed : tree.checkUnsat 440 = true := by decide +kernel
def certificate : CertifiedSeed 7 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 7 verified.all 440 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end Min5ReducedH59Seed06
end Erdos23SwitchSat
