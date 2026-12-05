import FiniteTemplateCuts
import TemplateBadEdges

/-! Cuts pulled back from the circulant on nineteen vertices with steps one and seven. -/

namespace Erdos23CirculantNineteen

open Finset N5Reduction Erdos23Enumeration
open scoped Classical

def adjacent (a b : Fin 19) : Prop :=
  a + 1 = b ∨ b + 1 = a ∨ a + 7 = b ∨ b + 7 = a

instance (a b : Fin 19) : Decidable (adjacent a b) := by
  unfold adjacent
  infer_instance

theorem adjacent_symm (a b : Fin 19) : adjacent a b ↔ adjacent b a := by
  simp [adjacent, or_left_comm, or_comm]

def NoDeletion (A : AdjMatrix 25) : Prop :=
  ¬ ∃ x : Fin 25, ∃ g : Fin 25 → Fin 19,
    ∀ v w, v ≠ x → w ≠ x → A v w = true → adjacent (g v) (g w)

def NoDeletionPair (A : AdjMatrix 25) : Prop :=
  ¬ ∃ x y : Fin 25, ∃ g : Fin 25 → Fin 19, x ≠ y ∧
    ∀ v w, v ≠ x → v ≠ y → w ≠ x → w ≠ y → A v w = true → adjacent (g v) (g w)

theorem NoDeletion.noMapAfter {A : AdjMatrix 25} (noHom : NoDeletion A) :
    Erdos23Template.NoMapAfter A adjacent 1 := by
  intro U hU g hom
  obtain ⟨x, rfl⟩ := card_eq_one.mp hU
  exact noHom ⟨x, g, fun v w hv hw edge => hom v w (by simpa) (by simpa) edge⟩

theorem NoDeletionPair.noMapAfter {A : AdjMatrix 25} (noHom : NoDeletionPair A) :
    Erdos23Template.NoMapAfter A adjacent 2 := by
  intro U hU g hom
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hU
  exact noHom ⟨x, y, g, hxy, fun v w hvx hvy hwx hwy edge =>
    hom v w (by simp [hvx, hvy]) (by simp [hwx, hwy]) edge⟩

/-- Rotate the first mask once through the orbit and the second mask three times. -/
private def paint (i : Fin 76) (v : Fin 19) : Fin 2 :=
  let mask := if i.val < 19 then (0x15555 : ℕ) else 0x1292d
  if mask.testBit ((v.val + i.val % 19) % 19) then 1 else 0

set_option maxRecDepth 40000 in
private theorem sixteen_cuts (a b : Fin 19) (edge : adjacent a b) :
    (∑ i : Fin 76, if paint i a = paint i b then (1 : ℕ) else 0) = 16 := by
  revert a b
  decide +kernel

private theorem extend_cut (G : SimpleGraph V) (excluded : Finset V)
    (cap : ∀ v ∈ excluded, G.degree v ≤ 9) (c : Col) :
    ∃ c' : Col, 19 * loss G c' univ + 4 * mass G excludedᶜ ≤
      19 * loss G c excludedᶜ + 4 * mass G univ + 88 * excluded.card := by
  induction excluded using Finset.induction_on generalizing c with
  | empty => exact ⟨c, by simp⟩
  | insert x U fresh ih =>
    have hx : x ∈ Uᶜ := mem_compl.mpr fresh
    have hU (v : V) (hv : v ∈ U) : G.degree v ≤ 9 := cap v (mem_insert_of_mem hv)
    have degreeBound : degreeOn G Uᶜ x ≤ 9 := by
      calc
        degreeOn G Uᶜ x ≤ degreeOn G univ x := sum_le_sum_of_subset (subset_univ _)
        _ = G.degree x := degreeOn_univ G x
        _ ≤ 9 := cap x (mem_insert_self x U)
    have hm := mass_erase G Uᶜ hx
    obtain ⟨c₁, step⟩ := reinsert G Uᶜ hx c
    obtain ⟨c₂, rest⟩ := ih hU c₁
    refine ⟨c₂, ?_⟩
    rw [compl_insert, card_insert_of_notMem fresh]
    omega

/-- The template has cut loss at most four nineteenths of its edge mass. The
reinsertion budget allows three deleted vertices at 90 edges, two at 101, and one at 112. -/
theorem cut_after_deleting (G : SimpleGraph V) (excluded : Finset V)
    (budget : 4 * G.edgeFinset.card + 44 * excluded.card < 19 * 26)
    (cap : ∀ v ∈ excluded, G.degree v ≤ 9) (g : V → Fin 19)
    (hom : ∀ v w, v ∉ excluded → w ∉ excluded → G.Adj v w → adjacent (g v) (g w)) :
    ∃ c : Col, loss G c univ ≤ 50 := by
  obtain ⟨c, hCut⟩ := cut_from_template G excludedᶜ g adjacent paint 16 sixteen_cuts
    (fun v hv w hw => hom v w (mem_compl.mp hv) (mem_compl.mp hw))
  obtain ⟨c', hC'⟩ := extend_cut G excluded cap c
  obtain ⟨b, hEven⟩ := loss_even G c' univ
  simp only [Fintype.card_fin] at hCut
  rw [mass_univ, hEven] at hC'
  exact ⟨c', by omega⟩

theorem cut_after_one (G : SimpleGraph V) (edges : G.edgeFinset.card ≤ 112)
    (x : V) (dx : G.degree x ≤ 9) (g : V → Fin 19)
    (hom : ∀ v w, v ≠ x → w ≠ x → G.Adj v w → adjacent (g v) (g w)) :
    ∃ c : Col, loss G c univ ≤ 50 := by
  refine cut_after_deleting G {x} (by simp; omega) ?_ g ?_
  · simpa
  · simpa

theorem cut_after_two (G : SimpleGraph V) (edges : G.edgeFinset.card ≤ 101)
    (x y : V) (distinct : x ≠ y) (dx : G.degree x ≤ 9) (dy : G.degree y ≤ 9)
    (g : V → Fin 19) (hom : ∀ v w, v ≠ x → v ≠ y → w ≠ x → w ≠ y →
      G.Adj v w → adjacent (g v) (g w)) :
    ∃ c : Col, loss G c univ ≤ 50 := by
  refine cut_after_deleting G {x, y} (by simp [distinct]; omega) ?_ g ?_
  · intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact dx
    · exact dy
  · intro v w hv hw edge
    simp only [mem_insert, mem_singleton, not_or] at hv hw
    exact hom v w hv.1 hv.2 hw.1 hw.2 edge

end Erdos23CirculantNineteen
