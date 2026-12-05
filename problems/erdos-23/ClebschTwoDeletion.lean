import FiniteTemplateCuts
import DenseEnumeration

/-! Five coordinate cuts for a map to the Clebsch graph after two vertex deletions. -/

namespace Erdos23Clebsch

open Finset N5Reduction Erdos23Enumeration
open scoped Classical

/-- Adjacent bit vectors agree in exactly one of the five coordinates. -/
def adjacent (a b : Fin 32) : Prop :=
  let difference := a.val ^^^ b.val
  difference = 15 ∨ difference = 23 ∨ difference = 27 ∨ difference = 29 ∨ difference = 30

instance (a b : Fin 32) : Decidable (adjacent a b) := by
  unfold adjacent
  infer_instance

def NoDeletionPair (A : AdjMatrix 25) : Prop :=
  ¬ ∃ x y : Fin 25, ∃ g : Fin 25 → Fin 32, x ≠ y ∧
    ∀ v w, v ≠ x → v ≠ y → w ≠ x → w ≠ y → A v w = true → adjacent (g v) (g w)

private def coordinate (i : Fin 5) (a : Fin 32) : Fin 2 :=
  if a.val.testBit i.val then 1 else 0

private theorem one_coordinate (a b : Fin 32) (edge : adjacent a b) :
    (∑ i : Fin 5, if coordinate i a = coordinate i b then (1 : ℕ) else 0) = 1 := by
  revert a b
  decide +kernel

theorem cut (G : SimpleGraph V) (edges : G.edgeFinset.card ≤ 104)
    (x y : V) (distinct : x ≠ y) (dx : G.degree x ≤ 9) (dy : G.degree y ≤ 9)
    (g : V → Fin 32) (hom : ∀ v w, v ≠ x → v ≠ y → w ≠ x → w ≠ y →
      G.Adj v w → adjacent (g v) (g w)) :
    ∃ c : Col, loss G c univ ≤ 50 := by
  let R := (univ : Finset V).erase x
  let U := R.erase y
  have inside : y ∈ R := by simp [R, distinct.symm]
  obtain ⟨c, bound⟩ := cut_from_template G U g adjacent coordinate 1 one_coordinate
    (fun v hv w hw => by
    simp only [U, R, mem_erase, mem_univ, and_true] at hv hw
    exact hom v w hv.2 hv.1 hw.2 hw.1)
  simp only [Fintype.card_fin, one_mul] at bound
  obtain ⟨c₁, addY⟩ := reinsert G R inside c
  obtain ⟨c₂, addX⟩ := reinsert G univ (mem_univ x) c₁
  have massX := mass_erase G univ (mem_univ x)
  have massY := mass_erase G R inside
  let p := degreeOn G (univ : Finset V) x
  let q := degreeOn G R y
  change mass G univ = mass G R + 2 * p at massX
  change mass G R = mass G U + 2 * q at massY
  change loss G c₂ univ ≤ loss G c₁ R + 2 * (p / 2) at addX
  change loss G c₁ R ≤ loss G c U + 2 * (q / 2) at addY
  have pBound : p ≤ 9 := (degreeOn_univ G x).trans_le dx
  have qBound : q ≤ 9 := calc
    _ ≤ degreeOn G univ y := sum_le_sum_of_subset (subset_univ R)
    _ ≤ 9 := (degreeOn_univ G y).trans_le dy
  have allMass := mass_univ G
  have cost (d : ℕ) (hd : d ≤ 9) : 10 * (d / 2) ≤ 2 * d + 24 := by omega
  have pc := cost p pBound
  have qc := cost q qBound
  obtain ⟨b, even⟩ := loss_even G c₂ univ
  exact ⟨c₂, by omega⟩

end Erdos23Clebsch
