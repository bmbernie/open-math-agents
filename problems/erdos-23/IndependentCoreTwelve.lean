import IndependentCoreTightSupport
import IndependentCoreTails9
import IndependentCoreTightLeafData
import IndependentCoreTightSeeds26
import IndependentCoreTightSeeds27

/-! Exclude a 12-vertex independent set in the remaining edge range. -/

namespace N5Reduction

open Finset Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout
open scoped Classical

theorem independentCore_twelve (G : SimpleGraph V) (S : Finset V) (size : S.card = 12)
    (triangleFree : G.CliqueFree 3) (independent : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (cap : ∀ x, G.degree x ≤ 9) (minimum : G.edgeFinset.card ≤ 100 → ∀ x, 4 ≤ G.degree x)
    (bad : ∀ c, 52 ≤ loss G c univ) (edgeLo : 87 ≤ G.edgeFinset.card)
    (edgeHi : G.edgeFinset.card ≤ 100) : False := by
  apply independentCore_twelve_of_catalogue IndependentCoreTails9.covered _
    IndependentCoreTightLeafData.targets_eq G S size triangleFree independent cap minimum bad
    edgeLo edgeHi
  intro e he
  rcases he with rfl | rfl
  · exact IndependentCoreTightSeeds26.covered
  · exact IndependentCoreTightSeeds27.covered

end N5Reduction
