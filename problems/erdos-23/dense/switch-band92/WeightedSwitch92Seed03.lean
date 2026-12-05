import WeightedSwitchGraph
import WeightedSwitch92Seed03Check00

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak7_007
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 8) tree :=
  (.bucket checked0)
theorem closed : tree.checkUnsat 2 = true := by decide +kernel
def certificate : CertifiedSeed 8 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 8 verified.all 2 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end m92Weak7_007
end Erdos23SwitchSat
