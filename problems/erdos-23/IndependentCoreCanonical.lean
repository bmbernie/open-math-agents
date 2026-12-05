import IndependentCoreSeedCoverage
import IndependentCoreWeightedGraph
import IndependentCoreTightReplay

/-! Reduce the remaining twelve-vertex independent-set case to checked canonical words. -/

namespace N5Reduction

open Finset SimpleGraph Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout
open IndependentCoreSlope
open scoped Classical

theorem independentCore_canonical {words7 words9 : List ℕ} {targets : GraphWordTable}
    (cover7 : Covers 7 0 words7) (cover9 : Covers 9 0 words9)
    (replay7 : ∀ e, e = 26 ∨ e = 27 → ∀ seed ∈ seedsFor 6 7 e words7,
      SeedCovered 6 7 targets seed)
    (replay9 : ∀ e, e = 26 ∨ e = 27 → ∀ seed ∈ seedsFor 4 9 e words9,
      SeedCovered 4 9 targets seed)
    (G : SimpleGraph V) (S : Finset V) (size : S.card = 12)
    (tf : G.CliqueFree 3) (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (cap : ∀ x, G.degree x ≤ 9) (minDegree : G.edgeFinset.card ≤ 100 → ∀ x, 4 ≤ G.degree x)
    (bad : ∀ c, 52 ≤ loss G c univ) (edgeLo : 88 ≤ G.edgeFinset.card) :
    ∃ target ∈ targets.maskArray.toList, ∃ label : Fin 13 ≃ ↥(Sᶜ : Finset V),
      ∀ i j, decide (G.Adj (label i) (label j)) = matrix 13 target i j := by
  let e := (G.induce (Sᶜ : Finset V)).edgeFinset.card
  have ne28 : e ≠ 28 := fun he =>
    independentCore_e28_impossible G S size tf ind cap minDegree bad edgeLo he
  obtain ⟨h,t,word,profiles,layout,shape,generated,_,label,labels⟩ :=
    independentCore_word_generated cover7 cover9 G S size tf ind cap minDegree bad
  change candidateProfile e h (e - orderedEdges (matrix t word) / 2) at shape
  change profiles ∈ sharpAssignments h (matrix t word) e (e - orderedEdges (matrix t word) / 2)
    at generated
  have edgeChoice : e = 26 ∨ e = 27 := by
    unfold candidateProfile at shape
    omega
  have line : ∃ target ∈ targets.maskArray.toList, ∃ p : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord h t word profiles)) p = matrix 13 target := by
    rcases layout with ⟨rfl,rfl,hw⟩ | ⟨rfl,rfl,hw⟩
    · exact replay9 e edgeChoice _ (seed_mem_seedsFor hw shape) profiles generated
    · exact replay7 e edgeChoice _ (seed_mem_seedsFor hw shape) profiles generated
  obtain ⟨target, inTable, p, canon⟩ := line
  refine ⟨target,inTable,p.trans label,?_⟩
  intro i j
  exact (labels (p i) (p j)).trans (congrFun (congrFun canon i) j)

theorem independentCore_tight_canonical {words : List ℕ} {targets : GraphWordTable}
    (covered : Covers 9 0 words)
    (replay : ∀ e, e = 26 ∨ e = 27 → ∀ seed ∈ tightSeeds e words,
      TightSeedCovered targets seed)
    (G : SimpleGraph V) (S : Finset V) (size : S.card = 12)
    (tf : G.CliqueFree 3) (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (cap : ∀ x, G.degree x ≤ 9) (minDegree : G.edgeFinset.card ≤ 100 → ∀ x, 4 ≤ G.degree x)
    (bad : ∀ c, 52 ≤ loss G c univ) (edgeLo : 87 ≤ G.edgeFinset.card) :
    ∃ target ∈ targets.maskArray.toList, ∃ label : Fin 13 ≃ ↥(Sᶜ : Finset V),
      ∀ i j, decide (G.Adj (label i) (label j)) = matrix 13 target i j := by
  let e := (G.induce (Sᶜ : Finset V)).edgeFinset.card
  have shape := (independentCore_sharp G S size tf ind cap minDegree bad).1
  change sharpCore e _ at shape
  have edges : e = 26 ∨ e = 27 := by
    rcases shape with h | h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
    · exact (independentCore_e28_impossible_of_87 G S size tf ind cap minDegree bad edgeLo h.1).elim
  obtain ⟨word, hw, degrees, small, profiles, generated, label, labeled⟩ :=
    independentCore_tight_generated covered G S size tf ind cap minDegree bad edges
  have seed := seed_mem_tightSeeds hw small degrees
  obtain ⟨target, inTable, p, canon⟩ := replay e edges _ seed profiles generated
  refine ⟨target, inTable, p.trans label, ?_⟩
  intro i j
  exact (labeled (p i) (p j)).trans (congrFun (congrFun canon i) j)

end N5Reduction
