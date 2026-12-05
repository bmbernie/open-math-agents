import AndrasfaiStructure
import DenseEnumeration

/-!
# Complete bipartite strictly nonneighbors

When strictly nonneighbors of a vertex induce a complete bipartite graph and
isolated vertices, saturation forces the whole graph to be a pentagon blow-up.
-/

namespace Erdos23Catalogue

open SimpleGraph

private def cycle5Adj (i j : Fin 5) : Prop :=
  j = i + 1 ∨ i = j + 1

/-- A pentagon blow-up has no induced six-cycle. -/
private theorem noHexagon_of_pentagon_labels {V : Type*} (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (f : V → Fin 5) (hf : ∀ x y, G.Adj x y ↔ cycle5Adj (f x) (f y)) :
    AndrasfaiStructure.NoHexagon G := by
  classical
  by_contra h
  obtain ⟨p, hp⟩ := AndrasfaiStructure.exists_induced_hexagon G ht h
  have distinguishes : ∀ i j : Fin 6, i ≠ j → ∃ k : Fin 6,
      (i + 1 = k ∨ k + 1 = i) ∧ ¬(j + 1 = k ∨ k + 1 = j) := by
    decide +kernel
  have hi : Function.Injective (fun i => f (p i)) := by
    intro i j hij
    change f (p i) = f (p j) at hij
    by_contra hne
    obtain ⟨k, hik, hjk⟩ := distinguishes i j hne
    apply hjk
    apply (hp j k).mp
    rw [hf, ← hij, ← hf]
    exact (hp i k).mpr hik
  have := Fintype.card_le_of_injective _ hi
  simp at this

/-- A saturated triangle-free graph with a complete bipartite strictly
nonneighbor subgraph, possibly with isolated vertices, has no induced six-cycle. -/
theorem noHexagon_of_complete_bipartite_residual {V : Type*} (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (hsat : AndrasfaiStructure.Saturated G)
    (v : V) (X Y : Set V) (hx : X.Nonempty)
    (hX : ∀ x ∈ X, x ≠ v ∧ ¬G.Adj v x) (hY : ∀ y ∈ Y, y ≠ v ∧ ¬G.Adj v y)
    (hdis : Disjoint X Y)
    (hcore : ∀ x y, x ≠ v → y ≠ v → ¬G.Adj v x → ¬G.Adj v y →
      (G.Adj x y ↔ (x ∈ X ∧ y ∈ Y) ∨ (x ∈ Y ∧ y ∈ X))) :
    AndrasfaiStructure.NoHexagon G := by
  classical
  obtain ⟨x₀, hx₀⟩ := hx
  have hxny (x : V) (hh : x ∈ X) : x ∉ Y := fun h => Set.disjoint_left.1 hdis hh h
  have hAd (x y : V) (hx : ¬G.Adj v x) (hy : ¬G.Adj v y) :
      G.Adj x y ↔ (x ∈ X ∧ y ∈ Y) ∨ (x ∈ Y ∧ y ∈ X) := by
    by_cases h1 : x = v
    · subst x
      have h0X : v ∉ X := fun h => (hX v h).1 rfl
      have h0Y : v ∉ Y := fun h => (hY v h).1 rfl
      simp [hy, h0X, h0Y]
    · by_cases h2 : y = v
      · subst y
        have h0X : v ∉ X := fun h => (hX v h).1 rfl
        have h0Y : v ∉ Y := fun h => (hY v h).1 rfl
        simp [G.adj_comm x v, hx, h0X, h0Y]
      · exact hcore x y h1 h2 hx hy
  have htri (a b c : V) (hab : G.Adj a b) (hac : G.Adj a c) : ¬G.Adj b c :=
    fun hbc => G.isIndepSet_neighborSet_of_triangleFree ht a hab hac hbc.ne hbc
  have hcommon (a w : V) (ha : G.Adj v a) (hw : ¬G.Adj v w) (hn : ¬G.Adj a w) :
      ∃ z, ¬G.Adj v z ∧ G.Adj a z ∧ G.Adj w z := by
    have haw : a ≠ w := fun h => hw (h ▸ ha)
    obtain ⟨z, haz, hwz⟩ := hsat a w haw hn
    exact ⟨z, fun hvz => htri v a z ha hvz haz, haz, hwz⟩
  have hprofile_helper (a : V) (ha : G.Adj v a) (r : V) (hr : r ∈ X)
      (har : G.Adj a r) (w : V) (hw : ¬G.Adj v w) : G.Adj a w ↔ w ∉ Y := by
    have h0 (z : V) (hz : z ∈ Y) : ¬G.Adj a z := by
      intro haz
      exact htri a r z har haz ((hAd r z (hX r hr).2 (hY z hz).2).2 (Or.inl ⟨hr, hz⟩))
    refine ⟨fun haw hwY => h0 w hwY haw, fun hwY => ?_⟩
    by_contra hn
    obtain ⟨z, hnz, haz, hwz⟩ := hcommon a w ha hw hn
    rcases (hAd w z hw hnz).1 hwz with ⟨_, hzY⟩ | ⟨hwY', _⟩
    · exact h0 z hzY haz
    · exact hwY hwY'
  have hprofile (a : V) (ha : G.Adj v a) (w : V) (hw : ¬G.Adj v w) :
      G.Adj a w ↔ if G.Adj a x₀ then w ∉ Y else w ∉ X := by
    by_cases hax : G.Adj a x₀
    · simpa [hax] using hprofile_helper a ha x₀ hx₀ hax w hw
    · obtain ⟨r, hn, har, hxr⟩ := hcommon a x₀ ha (hX x₀ hx₀).2 hax
      have hr : r ∈ Y := by
        rcases (hAd x₀ r (hX x₀ hx₀).2 hn).1 hxr with ⟨_, hr⟩ | ⟨hx', _⟩
        · exact hr
        · exact (hxny x₀ hx₀ hx').elim
      have h0 (z : V) (hz : z ∈ X) : ¬G.Adj a z := by
        intro haz
        exact htri a r z har haz ((hAd r z (hY r hr).2 (hX z hz).2).2 (Or.inr ⟨hr, hz⟩))
      rw [if_neg hax]
      refine ⟨fun haw hwX => h0 w hwX haw, fun hwX => ?_⟩
      by_contra hn'
      obtain ⟨z, hnz, haz, hwz⟩ := hcommon a w ha hw hn'
      rcases (hAd w z hw hnz).1 hwz with ⟨hwX', _⟩ | ⟨_, hzX⟩
      · exact hwX hwX'
      · exact h0 z hzX haz
  let f (x : V) : Fin 5 :=
    if G.Adj v x then (if G.Adj x x₀ then 1 else 4)
    else if x ∈ X then 2 else if x ∈ Y then 3 else 0
  have hsym (i j : Fin 5) : cycle5Adj i j ↔ cycle5Adj j i := by
    unfold cycle5Adj
    exact or_comm
  have hcross (a w : V) (ha : G.Adj v a) (hw : ¬G.Adj v w) :
      G.Adj a w ↔ cycle5Adj (f a) (f w) := by
    rw [hprofile a ha w hw]
    by_cases hax : G.Adj a x₀
    · by_cases hwX : w ∈ X
      · simp [cycle5Adj, f, ha, hw, hax, hwX, hxny w hwX]
      · by_cases hwY : w ∈ Y <;> simp [cycle5Adj, f, ha, hw, hax, hwX, hwY]
    · by_cases hwX : w ∈ X
      · simp [cycle5Adj, f, ha, hw, hax, hwX]
      · by_cases hwY : w ∈ Y <;> simp [cycle5Adj, f, ha, hw, hax, hwX, hwY]
  refine noHexagon_of_pentagon_labels G ht f ?_
  intro x y
  by_cases hx : G.Adj v x
  · by_cases hy : G.Adj v y
    · rw [iff_false_intro (htri v x y hx hy)]
      by_cases hx₀ : G.Adj x x₀ <;> by_cases hy₀ : G.Adj y x₀ <;>
        simp [f, cycle5Adj, hx, hy, hx₀, hy₀]
    · exact hcross x y hx hy
  · by_cases hy : G.Adj v y
    · rw [G.adj_comm x y, hsym (f x) (f y)]
      exact hcross y x hy hx
    · rw [hAd x y hx hy]
      by_cases hxx : x ∈ X <;> by_cases hyx : y ∈ X
      · simp [f, cycle5Adj, hx, hy, hxx, hyx, hxny x hxx, hxny y hyx]
      · by_cases hyy : y ∈ Y <;> simp [f, cycle5Adj, hx, hy, hxx, hyx, hyy, hxny x hxx]
      · by_cases hxy : x ∈ Y <;> simp [f, cycle5Adj, hx, hy, hxx, hyx, hxy, hxny y hyx]
      · by_cases hxy : x ∈ Y <;> by_cases hyy : y ∈ Y <;>
          simp [f, cycle5Adj, hx, hy, hxx, hyx, hxy, hyy]

/-- An adjacency word describes a complete bipartite graph and isolated vertices. -/
def completeBipartiteWord (t word : ℕ) : Prop :=
  ∃ A B : ℕ, (∃ i : Fin t, A.testBit i.val = true) ∧
    (∀ i : Fin t, A.testBit i.val = true → B.testBit i.val = false) ∧
    ∀ i j : Fin t, Erdos23Enumeration.adj word i.val j.val =
      ((A.testBit i.val && B.testBit j.val) || (B.testBit i.val && A.testBit j.val))

theorem noHexagon_of_bipartite_word {V : Type*} {t word : ℕ} (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (hsat : AndrasfaiStructure.Saturated G) (v : V)
    (e : Fin t ↪ V) (outside : ∀ x, x ≠ v → ¬G.Adj v x → ∃ i, e i = x)
    (onlyOutside : ∀ i, e i ≠ v ∧ ¬G.Adj v (e i))
    (adjacency : ∀ i j, G.Adj (e i) (e j) ↔
        Erdos23Enumeration.adj word i.val j.val = true)
    (hc : completeBipartiteWord t word) : AndrasfaiStructure.NoHexagon G := by
  classical
  obtain ⟨A, B, ⟨i₀, hA⟩, hdis, hcore⟩ := hc
  let X : Set V := {x | ∃ i, e i = x ∧ A.testBit i.val = true}
  let Y : Set V := {y | ∃ j, e j = y ∧ B.testBit j.val = true}
  have hX (i : Fin t) : e i ∈ X ↔ A.testBit i.val = true := by
    constructor
    · rintro ⟨j, hj, hjA⟩
      exact e.injective hj ▸ hjA
    · exact fun hi => ⟨i, rfl, hi⟩
  have hY (i : Fin t) : e i ∈ Y ↔ B.testBit i.val = true := by
    constructor
    · rintro ⟨j, hj, hjB⟩
      exact e.injective hj ▸ hjB
    · exact fun hi => ⟨i, rfl, hi⟩
  apply noHexagon_of_complete_bipartite_residual G ht hsat v X Y ⟨_, (hX i₀).2 hA⟩
  · rintro x ⟨i, rfl, _⟩
    exact onlyOutside i
  · rintro y ⟨j, rfl, _⟩
    exact onlyOutside j
  · rw [Set.disjoint_left]
    rintro x ⟨i, rfl, hi⟩ hy
    exact Bool.false_ne_true ((hdis i hi).symm.trans ((hY i).1 hy))
  · intro x y hx hy hvx hvy
    obtain ⟨i, rfl⟩ := outside x hx hvx
    obtain ⟨j, rfl⟩ := outside y hy hvy
    simp only [hX, hY, ← Bool.and_eq_true, ← Bool.or_eq_true]
    rw [← hcore i j, ← adjacency i j]

end Erdos23Catalogue
