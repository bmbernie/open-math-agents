import WeightedSwitchGraph
import WeightedSwitchExtraSeeds07Check00

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace ExtraMinH59Seed07
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 7) tree :=
  (.split (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2))) (.split (.split (.bucket checked3) (.bucket checked4)) (.split (.bucket checked5) (.bucket checked6))))
theorem closed : tree.checkUnsat 100 = true := by decide +kernel
def certificate : CertifiedSeed 7 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 7 verified.all 100 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end ExtraMinH59Seed07
end Erdos23SwitchSat
