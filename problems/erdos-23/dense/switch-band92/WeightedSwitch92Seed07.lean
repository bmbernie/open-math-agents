import WeightedSwitchGraph
import WeightedSwitch92Seed07Check00

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak9_000
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 10) tree :=
  (.bucket checked0)
theorem closed : tree.checkUnsat 6 = true := by decide +kernel
def certificate : CertifiedSeed 10 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 10 verified.all 6 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end m92Weak9_000
end Erdos23SwitchSat
