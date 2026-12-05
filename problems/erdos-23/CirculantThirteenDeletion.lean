import FiniteTemplateCuts
import DenseEnumeration

/-! A cut for graphs mapping to the circulant C₁₃(1,5) after one deletion. -/

namespace Erdos23CirculantThirteen

open Finset N5Reduction Erdos23Enumeration
open scoped Classical

def adjacent (a b : Fin 13) : Prop :=
  a + 1 = b ∨ b + 1 = a ∨ a + 5 = b ∨ b + 5 = a

instance (a b : Fin 13) : Decidable (adjacent a b) := by
  unfold adjacent
  infer_instance

def NoDeletion (A : AdjMatrix 25) : Prop :=
  ¬ ∃ x : Fin 25, ∃ g : Fin 25 → Fin 13,
    ∀ v w, v ≠ x → w ≠ x → A v w = true → adjacent (g v) (g w)

def NoAffordableDeletionPair (A : AdjMatrix 25) : Prop :=
  ∀ x y : Fin 25, x ≠ y →
    3 * (orderedEdges A / 2) + 7 * (degree A x / 2 + degree A y / 2) < 13 * 26 →
    ¬ ∃ g : Fin 25 → Fin 13, ∀ v w, v ≠ x → v ≠ y → w ≠ x → w ≠ y →
      A v w = true → adjacent (g v) (g w)

/-- Rotate the chosen cut, and also apply the multiplier five. -/
private def paint (i : Fin 26) (v : Fin 13) : Fin 2 :=
  let scale := if i.val < 13 then 1 else 5
  if (0x49b : ℕ).testBit ((scale * v.val + i.val % 13) % 13) then 1 else 0

set_option maxRecDepth 12000 in
private theorem six_cuts (a b : Fin 13) (edge : adjacent a b) :
    (∑ i : Fin 26, if paint i a = paint i b then (1 : ℕ) else 0) = 6 := by
  revert a b
  decide +kernel

theorem cut (G : SimpleGraph V) (edges : G.edgeFinset.card ≤ 103)
    (x : V) (dx : G.degree x ≤ 9) (g : V → Fin 13)
    (hom : ∀ v w, v ≠ x → w ≠ x → G.Adj v w → adjacent (g v) (g w)) :
    ∃ c : Col, loss G c univ ≤ 50 := by
  let R := (univ : Finset V).erase x
  obtain ⟨c, bound⟩ := cut_from_template G R g adjacent paint 6 six_cuts
    (fun v hv w hw => hom v w (mem_erase.mp hv).1 (mem_erase.mp hw).1)
  simp only [Fintype.card_fin] at bound
  obtain ⟨c', reinsertion⟩ := reinsert G univ (mem_univ x) c
  have smaller := mass_erase G univ (mem_univ x)
  have total := mass_univ G
  rw [degreeOn_univ] at smaller reinsertion
  change mass G univ = mass G R + 2 * G.degree x at smaller
  change loss G c' univ ≤ loss G c R + 2 * (G.degree x / 2) at reinsertion
  obtain ⟨b, even⟩ := loss_even G c' univ
  exact ⟨c', by omega⟩

/-- A two-vertex deletion to the template also suffices when the cut and reinsertion
budgets together are strictly below twenty-six edges. -/
theorem cut_after_two (G : SimpleGraph V) (x y : V) (different : x ≠ y)
    (budget : 3 * G.edgeFinset.card + 7 * (G.degree x / 2 + G.degree y / 2) < 13 * 26)
    (g : V → Fin 13) (hom : ∀ v w, v ≠ x → v ≠ y → w ≠ x → w ≠ y →
      G.Adj v w → adjacent (g v) (g w)) :
    ∃ c : Col, loss G c univ ≤ 50 := by
  let U := (univ : Finset V).erase x
  let R := U.erase y
  have hy : y ∈ U := mem_erase.mpr ⟨different.symm, mem_univ _⟩
  obtain ⟨c, template⟩ := cut_from_template G R g adjacent paint 6 six_cuts (fun v hv w hw =>
    hom v w (mem_erase.mp (mem_erase.mp hv).2).1 (mem_erase.mp hv).1
      (mem_erase.mp (mem_erase.mp hw).2).1 (mem_erase.mp hw).1)
  obtain ⟨c₁, insertY⟩ := reinsert G U hy c
  obtain ⟨c₂, insertX⟩ := reinsert G univ (mem_univ x) c₁
  have massY := mass_erase G U hy
  have massX := mass_erase G univ (mem_univ x)
  have degreeY : degreeOn G U y ≤ G.degree y := by
    rw [← degreeOn_univ]
    exact sum_le_sum_of_subset (subset_univ _)
  have halfY : degreeOn G U y / 2 ≤ G.degree y / 2 := Nat.div_le_div_right degreeY
  rw [degreeOn_univ, mass_univ] at massX
  rw [degreeOn_univ] at insertX
  simp only [Fintype.card_fin] at template
  change mass G U = mass G R + 2 * degreeOn G U y at massY
  change 2 * G.edgeFinset.card = mass G U + 2 * G.degree x at massX
  change loss G c₁ U ≤ loss G c R + 2 * (degreeOn G U y / 2) at insertY
  change loss G c₂ univ ≤ loss G c₁ U + 2 * (G.degree x / 2) at insertX
  obtain ⟨b, even⟩ := loss_even G c₂ univ
  exact ⟨c₂, by omega⟩

end Erdos23CirculantThirteen
