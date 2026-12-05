import IndependentCoreCanonical
import IndependentCoreTightChecks

/-! Combine the tight core census with the certified cuts for its targets. -/

namespace N5Reduction

open Finset Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout
open scoped Classical

theorem independentCore_twelve_of_catalogue {words : List ℕ} {targets : GraphWordTable}
    (covered : Covers 9 0 words)
    (replay : ∀ e, e = 26 ∨ e = 27 → ∀ seed ∈ tightSeeds e words, TightSeedCovered targets seed)
    (targetWords : targets.maskArray.toList = IndependentCoreTight.words)
    (G : SimpleGraph V) (S : Finset V) (size : S.card = 12)
    (triangleFree : G.CliqueFree 3) (independent : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (cap : ∀ x, G.degree x ≤ 9) (minimum : G.edgeFinset.card ≤ 100 → ∀ x, 4 ≤ G.degree x)
    (bad : ∀ c, 52 ≤ loss G c univ) (edgeLo : 87 ≤ G.edgeFinset.card)
    (edgeHi : G.edgeFinset.card ≤ 100) : False := by
  obtain ⟨target, mem, label, adjacency⟩ :=
    independentCore_tight_canonical covered replay G S size triangleFree independent
      cap minimum bad edgeLo
  rw [targetWords] at mem
  exact (IndependentCoreTight.checked mem).eliminates G S size label adjacency triangleFree
    independent cap (fun x _ => minimum edgeHi x) (by omega) bad

end N5Reduction
