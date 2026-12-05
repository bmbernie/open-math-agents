import IndependentCoreSlopeBridge

/-! Use either a slope or a cut certificate for a numbered independent-set complement. -/

namespace N5Reduction

open Finset Erdos23Enumeration
open scoped Classical

def CheckedCore (word : ℕ) : Prop :=
  (∃ p q neighbors, IndependentCoreSlope.verifiesSlope word p q neighbors = true) ∨
  ∃ raw : ℕ, ∃ perm : Equiv.Perm (Fin 13), ∃ rows : List (IndependentCoreMask.Term 13),
    relabel (matrix 13 word) perm = matrix 13 raw ∧
      IndependentCoreMask.verifies 85 9 4 12 raw rows = true

theorem CheckedCore.of_cut {word : ℕ} {rows : List (IndependentCoreMask.Term 13)}
    (checked : IndependentCoreMask.verifies 85 9 4 12 word rows = true) : CheckedCore word :=
  Or.inr ⟨word, Equiv.refl _, rows, rfl, checked⟩

theorem CheckedCore.of_relabelled_cut {word raw code : ℕ}
    {rows : List (IndependentCoreMask.Term 13)} (move : validPerm 13 (by decide) raw word code)
    (checked : IndependentCoreMask.verifies 85 9 4 12 raw rows = true) : CheckedCore word := by
  let map := decodePerm 13 (by decide) code
  have injective : Function.Injective map := fun _ _ eq => move.1 _ _ eq
  let perm := Equiv.ofBijective map ⟨injective, Finite.surjective_of_injective injective⟩
  have forward : relabel (matrix 13 raw) perm = matrix 13 word := by
    funext i j
    exact move.2 i j
  refine Or.inr ⟨raw, perm.symm, rows, ?_, checked⟩
  funext i j
  simpa [relabel] using (congrFun (congrFun forward (perm.symm i)) (perm.symm j)).symm

theorem CheckedCore.eliminates {word : ℕ} (checked : CheckedCore word)
    (G : SimpleGraph V) (S : Finset V) (size : S.card = 12)
    (label : Fin 13 ≃ ↥(Sᶜ : Finset V)) (adjacency : ∀ i j : Fin 13,
      decide (G.Adj (label i) (label j)) = matrix 13 word i j)
    (triangleFree : G.CliqueFree 3) (independent : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
    (cap : ∀ v, G.degree v ≤ 9) (minimum : ∀ v ∈ S, 4 ≤ G.degree v)
    (edges : 85 ≤ G.edgeFinset.card) (bad : ∀ c, 52 ≤ loss G c univ) : False := by
  rcases checked with ⟨p, q, neighbors, slope⟩ | ⟨raw, perm, rows, move, cut⟩
  · exact IndependentCoreSlope.slope_eliminates G S size label adjacency triangleFree
      independent cap minimum bad slope
  · have nonempty : S.Nonempty := card_pos.mp (by omega)
    let moved := perm.trans label
    have edges_match (i j : Fin 13) :
        decide (G.Adj (moved i) (moved j)) = matrix 13 raw i j :=
      (adjacency (perm i) (perm j)).trans (congrFun (congrFun move i) j)
    exact IndependentCoreMask.eliminates G S moved edges_match triangleFree nonempty independent
      cap minimum edges bad rows (by simpa only [size] using cut)

end N5Reduction
