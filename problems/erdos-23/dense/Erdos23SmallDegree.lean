import Erdos23N5Reduction

/-! The cut bound for maximal triangle-free graphs with a vertex of degree at most two. -/

open Finset SimpleGraph N5Reduction
open scoped Classical

namespace Erdos23SmallDegree

private theorem cut_of_neighbor_cover (G : SimpleGraph V) (ht : G.CliqueFree 3) (a b : V)
    (hcover : ∀ x, x ≠ a → x ≠ b → G.Adj a x ∨ G.Adj b x) :
    ∃ c, loss G c univ ≤ 50 := by
  let c : Col := fun x => if G.Adj a x then 0 else 1
  have hind {u x y : V} (hx : G.Adj u x) (hy : G.Adj u y) : ¬ G.Adj x y :=
    fun h => ht {u,x,y} (is3Clique_triple_iff.mpr ⟨hx,hy,h⟩)
  have hz : loss G c (univ.erase b) = 0 := by
    unfold loss total
    apply sum_eq_zero
    intro x hx
    apply sum_eq_zero
    intro y hy
    by_cases hax : G.Adj a x <;> by_cases hay : G.Adj a y
    · simp [mono,w,hind hax hay]
    · simp [mono,c,hax,hay]
    · simp [mono,c,hax,hay]
    · have hxy : ¬G.Adj x y := by
        rintro hh
        have hxa : x ≠ a := fun h => hay (h ▸ hh)
        have hya : y ≠ a := fun h => hax (h ▸ hh.symm)
        have hbx := (hcover x hxa (mem_erase.mp hx).1).resolve_left hax
        have hby := (hcover y hya (mem_erase.mp hy).1).resolve_left hay
        exact hind hbx hby hh
      simp [mono,w,hxy]
  obtain ⟨c',hc'⟩ := reinsert G univ (mem_univ b) c
  have hd : degreeOn G univ b ≤ 25 := by
    unfold degreeOn
    calc
      (∑ j : V, w G b j) ≤ ∑ _j : V, 1 := sum_le_sum (fun j _ => by by_cases h : G.Adj b j <;> simp [w,h])
      _ = 25 := by simp
  exact ⟨c', by omega⟩

/-- Saturation means every missing edge has a common neighbor. -/
theorem cut_of_small_degree (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hsat : ∀ x y, x ≠ y → ¬G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (v : V) (hv : G.degree v ≤ 2) :
    ∃ c, loss G c univ ≤ 50 := by
  classical
  let S := G.neighborFinset v
  have hS : S.card = G.degree v := G.card_neighborFinset_eq_degree v
  have hcover (x : V) (hx : x ≠ v) : x ∈ S ∨ ∃ z ∈ S, G.Adj z x := by
    by_cases h : G.Adj v x
    · exact Or.inl ((G.mem_neighborFinset v x).mpr h)
    · obtain ⟨z,hvz,hxz⟩ := hsat v x hx.symm h
      exact Or.inr ⟨z,(G.mem_neighborFinset v z).mpr hvz,hxz.symm⟩
  have hpos : 0 < S.card := by
    let x := v + 1
    have hx : x ≠ v := by
      intro he
      have he' : (1 : V) = 0 := add_left_cancel (b := (1 : V)) (c := 0) (he.trans (add_zero v).symm)
      exact (by decide : (1 : V) ≠ 0) he'
    rcases hcover x hx with h | ⟨z,h,_⟩
    · exact card_pos.mpr ⟨x,h⟩
    · exact card_pos.mpr ⟨z,h⟩
  have hcases : S.card = 1 ∨ S.card = 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨a,ha⟩ := card_eq_one.mp h1
    apply cut_of_neighbor_cover G ht a v
    intro x hxa hxv
    rcases hcover x hxv with hx | ⟨z,hz,hzx⟩
    · simp [ha,hxa] at hx
    · have hza : z = a := by simpa [ha] using hz
      exact Or.inl (hza ▸ hzx)
  · obtain ⟨a,b,hab,he⟩ := card_eq_two.mp h2
    apply cut_of_neighbor_cover G ht a b
    intro x hxa hxb
    by_cases hxv : x = v
    · have ha : a ∈ S := by simp [he]
      exact Or.inl (hxv.symm ▸ ((G.mem_neighborFinset v a).mp ha).symm)
    · rcases hcover x hxv with hx | ⟨z,hz,hzx⟩
      · simp [he,hxa,hxb] at hx
      · have hz' : z = a ∨ z = b := by simpa [he] using hz
        rcases hz' with rfl | rfl
        · exact Or.inl hzx
        · exact Or.inr hzx

end Erdos23SmallDegree

