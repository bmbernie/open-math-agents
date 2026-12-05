import IndependentCore28Transfer
import IndependentCore28ScreenData61
import IndependentCore28Aggregate89
import IndependentCore28Fine89Case0
import IndependentCore28Fine89Case1

/-! Rule out a 28-edge core on the 89-edge branch. -/

namespace N5Reduction

open Finset SimpleGraph Core28Histograms
open scoped Classical

namespace Core28Histograms.Data61

private def allWitnesses : List WitnessCase :=
  Aggregate89.cases ++ [Fine89Case0.box,Fine89Case1.box]

private theorem witnesses_cover :
    cases.all (fun k => decide (k ∈ allWitnesses.map WitnessCase.key)) = true := by
  decide +kernel

theorem witnesses (k : Case) (hk : k ∈ cases) : Nonempty (BaseWitness k.1 k.2) :=
  witness_of_mem_key allWitnesses (of_decide_eq_true (List.all_eq_true.mp witnesses_cover k hk))

end Core28Histograms.Data61

theorem independentCore_28_no_89 (G : SimpleGraph V) (S : Finset V) (size : S.card = 11)
    (tf : G.CliqueFree 3) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (cap : ∀ a, G.degree a ≤ 9) (minimum : ∀ a, 4 ≤ G.degree a)
    (bad : ∀ c, 52 ≤ loss G c univ)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 28)
    (edgeCount : G.edgeFinset.card = 89) : False :=
  eliminates_screen G S size tf ind cap minimum bad saturated edges edgeCount
    Data61.coreExact Data61.profileExact Data61.checked Data61.witnesses

end N5Reduction
