import Erdos23ResidualD12Layer12
import Erdos23ResidualD12Cuts
import RootedProfileCut

/-! The exact cut bound when the maximum degree is twelve. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

theorem cut_of_max_degree_twelve (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hE : G.edgeFinset.card ≤ 117) (hmax : ∀ x, G.degree x ≤ 12)
    (v : V) (hv : G.degree v = 12) : ∃ c, loss G c univ ≤ 50 :=
  cut_of_verified_residual G ht v (by decide) hv hmax (Nat.zero_le _) hE
    Erdos23Residual25D12.masks12.toList Erdos23Residual25D12.covered12
    Erdos23Residual25D12.verified

end N5Reduction
