import Erdos23Dense
import Erdos23ThreeArithmetic
import Mathlib.Tactic.FinCases

/-!
Neighborhood profiles around a degree-three vertex of a maximal triangle-free graph.

The neighbors of the chosen vertex are the three roots. Every other vertex sees a
nonempty subset of the roots. Two profiles sharing a root have no edges between
them. If two profiles are complementary, maximality makes the corresponding pair
of classes complete. The only unconstrained pairs are between distinct singleton
profiles.

Three cuts isolate a singleton profile from the other two. The arithmetic
certificate first excludes every double profile. When no double profile exists,
the three cuts give bounds on how much can be gained by switching vertices from
an independent class. These bounds force more common-neighbor products than
triangle-freeness permits.
-/

open Finset SimpleGraph N5Reduction Erdos23Dense
open scoped Classical

namespace Erdos23ThreeProfiles

/-- The three roots, three singleton profiles, three double profiles, and the triple profile. -/
abbrev Tag := Fin 10
abbrev I := Fin 3

private def root (i : I) : Tag := ⟨i.val, by omega⟩
private def single (i : I) : Tag := ⟨3 + i.val, by omega⟩
private def double (i : I) : Tag := ⟨6 + i.val, by omega⟩
private def triple : Tag := 9

private def sees (t : Tag) (i : I) : Bool :=
  if t.val < 3 then false
  else if t.val < 6 then decide (t.val = 3 + i.val)
  else if t.val < 9 then decide (t.val ≠ 6 + i.val)
  else true

private theorem root_inj : Function.Injective root := fun _ _ h =>
  Fin.ext (congrArg (fun t : Tag => t.val) h)

private theorem profile_exists (f : I → Bool) (h : ∃ i, f i = true) :
    ∃ t : Tag, 3 ≤ t.val ∧ ∀ i, sees t i = f i := by
  have hcheck : ∀ b c d : Bool, b = true ∨ c = true ∨ d = true →
      ∃ t : Tag, 3 ≤ t.val ∧ sees t 0 = b ∧ sees t 1 = c ∧ sees t 2 = d := by
    decide +kernel
  have hor : f 0 = true ∨ f 1 = true ∨ f 2 = true := by
    obtain ⟨i,hi⟩ := h
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  obtain ⟨t,ht,t0,t1,t2⟩ := hcheck (f 0) (f 1) (f 2) hor
  exact ⟨t,ht,fun i => by fin_cases i <;> assumption⟩

private structure Profiles (G : SimpleGraph V) where
  r : I → V
  rinj : Function.Injective r
  noRootEdge : ∀ i j, ¬G.Adj (r i) (r j)
  label : V → Tag
  root_iff : ∀ x i, label x = root i ↔ x = r i
  sees_iff : ∀ x, 3 ≤ (label x).val → ∀ i, sees (label x) i = true ↔ G.Adj x (r i)

private theorem profiles_of_vertex (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hsat : ∀ x y, x ≠ y → ¬G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (v : V) (hv : G.degree v = 3) :
    ∃ p : Profiles G, p.label v = triple := by
  classical
  have hn : (G.neighborFinset v).card = 3 := (G.card_neighborFinset_eq_degree v).trans hv
  obtain ⟨a,b,c,hab,hac,hbc,hs⟩ := card_eq_three.mp hn
  let r : I → V := ![a,b,c]
  have rinj : Function.Injective r := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [r,hab.symm,hac.symm,hbc.symm]
  have hr (i : I) : G.Adj v (r i) := by
    apply (G.mem_neighborFinset v (r i)).mp
    rw [hs]
    fin_cases i <;> simp [r]
  have hrr (i j : I) : ¬ G.Adj (r i) (r j) := fun h =>
    ht {v,r i,r j} (is3Clique_triple_iff.mpr ⟨hr i,hr j,h⟩)
  have hlabel (x : V) : ∃ t : Tag,
      (∀ i, t = root i ↔ x = r i) ∧
      (3 ≤ t.val → ∀ i, sees t i = true ↔ G.Adj x (r i)) := by
    by_cases h : ∃ j, x = r j
    · obtain ⟨j,rfl⟩ := h
      refine ⟨root j, fun i => ?_, ?_⟩
      · exact root_inj.eq_iff.trans rinj.eq_iff.symm
      · intro hj
        change 3 ≤ j.val at hj
        omega
    · have hx : ∃ i, G.Adj x (r i) := by
        by_cases hxv : x = v
        · exact ⟨0,hxv.symm ▸ hr 0⟩
        have hxnv : ¬G.Adj v x := by
          intro hh
          have hh' := (G.mem_neighborFinset v x).mpr hh
          rw [hs] at hh'
          simp only [mem_insert, mem_singleton] at hh'
          rcases hh' with hh' | hh' | hh'
          · exact h ⟨0,hh'⟩
          · exact h ⟨1,hh'⟩
          · exact h ⟨2,hh'⟩
        obtain ⟨z,hvz,hxz⟩ := hsat v x (Ne.symm hxv) hxnv
        have hz := (G.mem_neighborFinset v z).mpr hvz
        rw [hs] at hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨0,hxz⟩
        · exact ⟨1,hxz⟩
        · exact ⟨2,hxz⟩
      obtain ⟨t,ht,hsees⟩ := profile_exists (fun i => decide (G.Adj x (r i))) (by
        obtain ⟨i,hi⟩ := hx
        exact ⟨i, decide_eq_true hi⟩)
      refine ⟨t,fun i => ?_,fun _ i => by rw [hsees i,decide_eq_true_eq]⟩
      have ht' : t ≠ root i := by
        intro he
        rw [he] at ht
        change 3 ≤ i.val at ht
        omega
      exact iff_of_false ht' (fun he => h ⟨i,he⟩)
  choose l h using hlabel
  refine ⟨⟨r,rinj,hrr,l,fun x => (h x).1,fun x => (h x).2⟩, ?_⟩
  have hh (t : Tag) : t.val < 3 → ∃ i, t = root i := by
    have H : ∀ t : Tag, t.val < 3 → ∃ i, t = root i := by decide +kernel
    exact H t
  have hv' : 3 ≤ (l v).val := by
    by_contra! hlt
    obtain ⟨i,hi⟩ := hh (l v) hlt
    have hk : v = r i := ((h v).1 i).mp hi
    exact G.loopless.irrefl v (hk.symm ▸ hr i)
  have hz : ∀ t : Tag, (∀ i, sees t i = true) → t = triple := by decide +kernel
  apply hz
  intro i
  exact ((h v).2 hv' i).mpr (hr i)

private def bucket {G : SimpleGraph V} (p : Profiles G) (t : Tag) : Finset V :=
  univ.filter (fun x => p.label x = t)

private theorem root_bucket {G : SimpleGraph V} (p : Profiles G) (i : I) :
    bucket p (root i) = {p.r i} := by
  ext x
  simp [bucket, p.root_iff]

private theorem noAdj_shared {G : SimpleGraph V} (ht : G.CliqueFree 3)
    (p : Profiles G) {x y : V} (hx : 3 ≤ (p.label x).val) (hy : 3 ≤ (p.label y).val)
    (i : I) (hsx : sees (p.label x) i = true) (hsy : sees (p.label y) i = true) :
    ¬ G.Adj x y := by
  intro h
  exact ht {x,y,p.r i} (is3Clique_triple_iff.mpr
    ⟨h,(p.sees_iff x hx i).mp hsx,(p.sees_iff y hy i).mp hsy⟩)

private theorem adj_complementary {G : SimpleGraph V} (ht : G.CliqueFree 3)
    (hsat : ∀ x y, x ≠ y → ¬G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (p : Profiles G) {x y : V} (i : I)
    (hx : p.label x = single i) (hy : p.label y = double i) :
    G.Adj x y := by
  have hx' : 3 ≤ (p.label x).val := by rw [hx]; change 3 ≤ 3 + i.val; omega
  have hy' : 3 ≤ (p.label y).val := by rw [hy]; change 3 ≤ 6 + i.val; omega
  have hs : ∀ i j : I, sees (single i) j = true ↔ i = j := by decide +kernel
  have hd : ∀ i j : I, sees (double i) j = true ↔ i ≠ j := by decide +kernel
  have hne : x ≠ y := by
    intro h
    rw [h,hy] at hx
    have he : 6 + i.val = 3 + i.val := congrArg Fin.val hx
    omega
  by_contra h
  obtain ⟨z,hxz,hyz⟩ := hsat x y hne h
  by_cases hz : 3 ≤ (p.label z).val
  · have htlabel : ∀ t : Tag, 3 ≤ t.val → ∃ j : I, sees t j = true := by decide +kernel
    obtain ⟨j,hj⟩ := htlabel (p.label z) hz
    by_cases hej : i = j
    · exact noAdj_shared ht p hx' hz j (by rw [hx]; exact (hs i j).mpr hej) hj hxz
    · exact noAdj_shared ht p hy' hz j (by rw [hy]; exact (hd i j).mpr hej) hj hyz
  · have htlabel : ∀ t : Tag, ¬3 ≤ t.val → ∃ j : I, t = root j := by decide +kernel
    obtain ⟨j,hj⟩ := htlabel (p.label z) hz
    have hj' := (p.root_iff z j).mp hj
    have hxj := (p.sees_iff x hx' j).mpr (hj' ▸ hxz)
    have hyj := (p.sees_iff y hy' j).mpr (hj' ▸ hyz)
    rw [hx] at hxj
    rw [hy] at hyj
    exact (hd i j).mp hyj ((hs i j).mp hxj)

private theorem sum_tagged {G : SimpleGraph V} (p : Profiles G) (f : V → ℕ) :
    (∑ t, ∑ x ∈ bucket p t, f x) = ∑ x, f x := by
  exact Finset.sum_fiberwise univ p.label f

private theorem double_sum_tagged {G : SimpleGraph V} (p : Profiles G) (f : V → V → ℕ) :
    (∑ a, ∑ b, ∑ x ∈ bucket p a, ∑ y ∈ bucket p b, f x y) = ∑ x, ∑ y, f x y := by
  apply Eq.trans _ (sum_tagged p _)
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  exact sum_tagged p _

private def size {G : SimpleGraph V} (p : Profiles G) (t : Tag) : ℕ := (bucket p t).card

private theorem size_roots {G : SimpleGraph V} (p : Profiles G) (i : I) :
    size p (root i) = 1 := by simp [size,root_bucket]

private theorem total_sizes {G : SimpleGraph V} (p : Profiles G) : (∑ t, size p t) = 25 := by
  simpa [size] using sum_tagged p (fun _ => 1)

private def freePair (a b : Tag) : Option I :=
  if (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) then some 0
  else if (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) then some 1
  else if (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) then some 2
  else none

private def fixedPair (a b : Tag) : Bool :=
  if ha : a.val < 3 then sees b ⟨a.val,ha⟩
  else if hb : b.val < 3 then sees a ⟨b.val,hb⟩
  else decide ((a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨
    (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 8) ∨
    (a.val = 8 ∧ b.val = 5))

private theorem fixed_yes : ∀ a b : Tag, fixedPair a b = true →
    (∃ i, a = root i ∧ 3 ≤ b.val ∧ sees b i = true) ∨
    (∃ i, b = root i ∧ 3 ≤ a.val ∧ sees a i = true) ∨
    (∃ i, a = single i ∧ b = double i) ∨ (∃ i, b = single i ∧ a = double i) := by
  decide +kernel

private theorem fixed_no : ∀ a b : Tag, freePair a b = none → fixedPair a b = false →
    (∃ i j, a = root i ∧ b = root j) ∨
    (∃ i, a = root i ∧ 3 ≤ b.val ∧ sees b i = false) ∨
    (∃ i, b = root i ∧ 3 ≤ a.val ∧ sees a i = false) ∨
    (3 ≤ a.val ∧ 3 ≤ b.val ∧ ∃ i, sees a i = true ∧ sees b i = true) := by
  decide +kernel

private theorem fixed_edge {G : SimpleGraph V} (ht : G.CliqueFree 3)
    (hsat : ∀ x y, x ≠ y → ¬G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (p : Profiles G) (x y : V) (hf : fixedPair (p.label x) (p.label y) = true) :
    G.Adj x y := by
  rcases fixed_yes _ _ hf with ⟨i,hi,hy,hs⟩ | ⟨i,hi,hx,hs⟩ |
    ⟨i,hx,hy⟩ | ⟨i,hy,hx⟩
  · rw [(p.root_iff x i).mp hi]
    exact ((p.sees_iff y hy i).mp hs).symm
  · rw [(p.root_iff y i).mp hi]
    exact (p.sees_iff x hx i).mp hs
  · exact adj_complementary ht hsat p i hx hy
  · exact (adj_complementary ht hsat p i hy hx).symm

private theorem forbidden_edge {G : SimpleGraph V} (ht : G.CliqueFree 3)
    (p : Profiles G) (x y : V) (hu : freePair (p.label x) (p.label y) = none)
    (hf : fixedPair (p.label x) (p.label y) = false) :
    ¬ G.Adj x y := by
  rcases fixed_no _ _ hu hf with ⟨i,j,hi,hj⟩ | ⟨i,hi,hy,hs⟩ |
    ⟨i,hi,hx,hs⟩ | ⟨hx,hy,i,hsx,hsy⟩
  · rw [(p.root_iff x i).mp hi, (p.root_iff y j).mp hj]
    exact p.noRootEdge i j
  · rw [(p.root_iff x i).mp hi]
    intro h
    have hp := (p.sees_iff y hy i).mpr h.symm
    rw [hs] at hp
    contradiction
  · rw [(p.root_iff y i).mp hi]
    intro h
    have hp := (p.sees_iff x hx i).mpr h
    rw [hs] at hp
    contradiction
  · exact noAdj_shared ht p hx hy i hsx hsy

private noncomputable def cross (G : SimpleGraph V) (U W : Finset V) : ℕ :=
  ∑ x ∈ U, degreeOn G W x

private theorem cross_comm (G : SimpleGraph V) (U W : Finset V) :
    cross G U W = cross G W U := by
  unfold cross degreeOn
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp [w,G.adj_comm x y]

private noncomputable def freeCount {G : SimpleGraph V} (p : Profiles G) (i : I) : ℕ :=
  if i = 0 then cross G (bucket p 4) (bucket p 5)
  else if i = 1 then cross G (bucket p 3) (bucket p 5)
  else cross G (bucket p 3) (bucket p 4)

private noncomputable def weightedPair (n : Tag → ℕ) (e : I → ℕ) (a b : Tag) : ℕ :=
  match freePair a b with
  | some i => e i
  | none => if fixedPair a b then n a * n b else 0

private theorem free_eq : ∀ (a b : Tag) (i : I), freePair a b = some i →
    (i = 0 ∧ ((a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4))) ∨
    (i = 1 ∧ ((a = 3 ∧ b = 5) ∨ (a = 5 ∧ b = 3))) ∨
    (i = 2 ∧ ((a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3))) := by
  decide +kernel

private theorem tagged_cross {G : SimpleGraph V} (ht : G.CliqueFree 3)
    (hsat : ∀ x y, x ≠ y → ¬G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (p : Profiles G) (a b : Tag) :
    cross G (bucket p a) (bucket p b) = weightedPair (size p) (freeCount p) a b := by
  classical
  unfold weightedPair
  cases hf : freePair a b with
  | some i =>
    simp only
    rcases free_eq a b i hf with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ |
      ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    all_goals first | rfl | rw [cross_comm]; rfl
  | none =>
    cases he : fixedPair a b
    · have hz : ∀ x ∈ bucket p a, ∀ y ∈ bucket p b, w G x y = 0 := by
        intro x hx y hy
        have hx' := (mem_filter.mp hx).2
        have hy' := (mem_filter.mp hy).2
        have hn := forbidden_edge ht p x y (by rw [hx',hy',hf]) (by rw [hx',hy',he])
        simp [w,hn]
      change (∑ x ∈ bucket p a, ∑ y ∈ bucket p b, w G x y) = 0
      exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => hz x hx y hy
    · have hz : ∀ x ∈ bucket p a, ∀ y ∈ bucket p b, w G x y = 1 := by
        intro x hx y hy
        have hx' := (mem_filter.mp hx).2
        have hy' := (mem_filter.mp hy).2
        have hn := fixed_edge ht hsat p x y (by rw [hx',hy',he])
        simp [w,hn]
      change (∑ x ∈ bucket p a, ∑ y ∈ bucket p b, w G x y) = size p a * size p b
      have h := sum_congr (s₁ := bucket p a) rfl fun x hx =>
        sum_congr (s₁ := bucket p b) rfl fun y hy => hz x hx y hy
      simpa [size] using h

private def template (i : I) (t : Tag) : Fin 2 :=
  if t.val < 3 then if t.val = i.val then 1 else 0
  else if t.val < 6 then if t.val = 3 + i.val then 0 else 1
  else if t.val < 9 then if t.val = 6 + i.val then 1 else 0
  else 1

private theorem sum_tag (f : Tag → ℕ) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private theorem sum_i (f : I → ℕ) :
    (∑ i, f i) = f 0 + (f 1 + f 2) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem model_mass (n : Tag → ℕ) (e : I → ℕ)
    (h₀ : n 0 = 1) (h₁ : n 1 = 1) (h₂ : n 2 = 1) :
    (∑ a, ∑ b, weightedPair n e a b) =
      2 * (e 0 + e 1 + e 2 + n 3 + n 4 + n 5 + 2 * (n 6 + n 7 + n 8) + 3 * n 9 +
        n 3 * n 6 + n 4 * n 7 + n 5 * n 8) := by
  norm_num [sum_tag, sum_i, weightedPair, freePair, fixedPair, sees, h₀,h₁,h₂]
  norm_num [Fin.ext_iff]
  ring

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem model_root (n : Tag → ℕ) (e : I → ℕ) (i : I) (hi : n (root i) = 1) :
    (∑ b, weightedPair n e (root i) b) =
      n (single i) + n triple + ∑ j, if j = i then 0 else n (double j) := by
  fin_cases i <;>
    norm_num [sum_tag, sum_i, weightedPair, freePair, fixedPair, sees, root, single, double,
      triple] at hi ⊢ <;>
    rw [hi] <;> norm_num [Fin.ext_iff] <;> ring_nf
  · change n 3 + n 7 + n 8 + n 9 = n 9 + n 3 + n 7 + n 8
    omega
  · change n 4 + n 6 + n 8 + n 9 = n 9 + n 4 + n 6 + n 8
    omega
  · change n 5 + n 6 + n 7 + n 9 = n 9 + n 5 + n 6 + n 7
    omega

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem model_loss (n : Tag → ℕ) (e : I → ℕ) (i : I)
    (h₀ : n 0 = 1) (h₁ : n 1 = 1) (h₂ : n 2 = 1) :
    (∑ a : Tag, ∑ b : Tag, if template i a = template i b then weightedPair n e a b else 0) =
      2 * (e i + n triple + ∑ j, if j = i then 0 else n (double j)) := by
  fin_cases i <;>
    norm_num [sum_tag, sum_i, weightedPair, freePair, fixedPair, sees, root, single, double,
      triple,template,h₀,h₁,h₂] <;> norm_num [Fin.ext_iff] <;> ring_nf
  · change n 9 * 2 + n 8 * 2 + n 7 * 2 + e 0 * 2 = n 9 * 2 + e 0 * 2 + n 7 * 2 + n 8 * 2
    omega
  · change n 8 * 2 + n 9 * 2 + n 6 * 2 + e 1 * 2 = n 9 * 2 + e 1 * 2 + n 6 * 2 + n 8 * 2
    omega
  · change n 7 * 2 + n 6 * 2 + n 9 * 2 + e 2 * 2 = n 9 * 2 + e 2 * 2 + n 6 * 2 + n 7 * 2
    omega

private theorem profile_mass {G : SimpleGraph V} (ht : G.CliqueFree 3)
    (hsat : ∀ x y, x ≠ y → ¬G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (p : Profiles G) :
    G.edgeFinset.card =
      freeCount p 0 + freeCount p 1 + freeCount p 2 + size p 3 + size p 4 + size p 5 +
        2 * (size p 6 + size p 7 + size p 8) + 3 * size p 9 +
        size p 3 * size p 6 + size p 4 * size p 7 + size p 5 * size p 8 := by
  have H := double_sum_tagged p (w G)
  change (∑ a, ∑ b, cross G (bucket p a) (bucket p b)) = mass G univ at H
  simp_rw [tagged_cross ht hsat p] at H
  rw [mass_univ, model_mass (size p) (freeCount p) (size_roots p 0)
    (size_roots p 1) (size_roots p 2)] at H
  omega

private theorem profile_root {G : SimpleGraph V} (ht : G.CliqueFree 3)
    (hsat : ∀ x y, x ≠ y → ¬G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (p : Profiles G) (i : I) :
    G.degree (p.r i) = size p (single i) + size p triple +
      ∑ j, if j = i then 0 else size p (double j) := by
  have h (t : Tag) :
      degreeOn G (bucket p t) (p.r i) = weightedPair (size p) (freeCount p) (root i) t := by
    rw [← tagged_cross ht hsat p, root_bucket, cross, sum_singleton]
  have H := sum_tagged p (w G (p.r i))
  change (∑ t, degreeOn G (bucket p t) (p.r i)) = degreeOn G univ (p.r i) at H
  rw [degreeOn_eq_degree] at H
  rw [← H]
  simp_rw [h]
  exact model_root _ _ i (size_roots p i)

private theorem profile_loss {G : SimpleGraph V} (ht : G.CliqueFree 3)
    (hsat : ∀ x y, x ≠ y → ¬G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (p : Profiles G) (i : I) :
    loss G (fun x => template i (p.label x)) univ =
      2 * (freeCount p i + size p triple + ∑ j, if j = i then 0 else size p (double j)) := by
  let c := fun x : V => template i (p.label x)
  have H := double_sum_tagged p (mono G c)
  change (∑ a, ∑ b, ∑ x ∈ bucket p a, ∑ y ∈ bucket p b, mono G c x y) = loss G c univ at H
  have he (a b : Tag) :
      (∑ x ∈ bucket p a, ∑ y ∈ bucket p b, mono G c x y) =
        if template i a = template i b then cross G (bucket p a) (bucket p b) else 0 := by
    have hh : (∑ x ∈ bucket p a, ∑ y ∈ bucket p b, mono G c x y) =
        ∑ x ∈ bucket p a, ∑ y ∈ bucket p b,
          if template i a = template i b then w G x y else 0 :=
      sum_congr rfl (fun x hx =>
      sum_congr (s₁ := bucket p b) rfl (fun y hy => by
        simp [mono,c,(mem_filter.mp hx).2,(mem_filter.mp hy).2]))
    rw [hh]
    split_ifs <;> simp [cross,degreeOn]
  rw [← H]
  simp_rw [he, tagged_cross ht hsat p]
  exact model_loss _ _ i (size_roots p 0) (size_roots p 1) (size_roots p 2)

private theorem cross_le (G : SimpleGraph V) (U W : Finset V) :
    cross G U W ≤ U.card * W.card := by
  unfold cross degreeOn
  calc
    _ ≤ ∑ _x ∈ U, ∑ _y ∈ W, 1 := sum_le_sum fun x _ => sum_le_sum fun y _ => by
      by_cases h : G.Adj x y <;> simp [w,h]
    _ = _ := by simp

private theorem tripartite_cross (G : SimpleGraph V) (ht : G.CliqueFree 3) (A B C : Finset V) :
    A.card * cross G B C + B.card * cross G A C + C.card * cross G A B ≤
      2 * A.card * B.card * C.card := by
  have hs (x y z : V) : w G y z + w G x z + w G x y ≤ 2 := by
    by_cases hxy : G.Adj x y <;> by_cases hxz : G.Adj x z <;> by_cases hyz : G.Adj y z <;>
      simp [w,hxy,hxz,hyz]
    exact ht {x,y,z} (is3Clique_triple_iff.mpr ⟨hxy,hxz,hyz⟩)
  have h := sum_le_sum (s := A) <| fun x _ => sum_le_sum (s := B) <| fun y _ =>
    sum_le_sum (s := C) <| fun z _ => hs x y z
  have hA : (∑ _x ∈ A, ∑ y ∈ B, ∑ z ∈ C, w G y z) = A.card * cross G B C := by
    simp [cross,degreeOn]
  have hB : (∑ x ∈ A, ∑ _y ∈ B, ∑ z ∈ C, w G x z) = B.card * cross G A C := by
    rw [sum_comm]
    simp [cross,degreeOn]
  have hC : (∑ x ∈ A, ∑ y ∈ B, ∑ _z ∈ C, w G x y) = C.card * cross G A B := by
    simp [cross,degreeOn,mul_sum]
  simp only [sum_add_distrib] at h
  rw [hA,hB,hC] at h
  simp only [sum_const,smul_eq_mul] at h
  have hh : A.card * (B.card * (C.card * 2)) = 2 * A.card * B.card * C.card := by ring
  rwa [hh] at h

private def S {G : SimpleGraph V} (p : Profiles G) (i j k : I) : Finset V :=
  bucket p (single i) ∪ {p.r j, p.r k}

private theorem mem_side {G : SimpleGraph V} (p : Profiles G) (i j k : I) (x : V) :
    x ∈ S p i j k ↔ p.label x = single i ∨ p.label x = root j ∨ p.label x = root k := by
  simp [S,bucket,p.root_iff,or_assoc,or_comm]

private theorem empty_double {G : SimpleGraph V} (p : Profiles G)
    (hb : ∀ i, size p (double i) = 0) (i : I) : bucket p (double i) = ∅ :=
  card_eq_zero.mp (hb i)

private theorem absent_double {G : SimpleGraph V} (p : Profiles G)
    (hb : ∀ i, size p (double i) = 0) (x : V) (i : I) : p.label x ≠ double i := by
  intro h
  have hh : x ∈ bucket p (double i) := mem_filter.mpr ⟨mem_univ x,h⟩
  rw [empty_double p hb i] at hh
  exact notMem_empty x hh

private theorem template_side {G : SimpleGraph V} (p : Profiles G)
    (hb : ∀ i, size p (double i) = 0) {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (fun x => template i (p.label x)) = side (S p i j k) := by
  have H : ∀ (a b c : I), a ≠ b → a ≠ c → b ≠ c → ∀ t : Tag,
      (∀ u : I, t ≠ double u) →
      template a t = if t = single a ∨ t = root b ∨ t = root c then 0 else 1 := by
    decide +kernel
  funext x
  rw [H i j k hij hik hjk (p.label x) (absent_double p hb x)]
  simp [side,mem_side]

private theorem side_independent {G : SimpleGraph V} (ht : G.CliqueFree 3) (p : Profiles G)
    {i j k : I} (hij : i ≠ j) (hik : i ≠ k) :
    ∀ x ∈ S p i j k, ∀ y ∈ S p i j k, ¬ G.Adj x y := by
  have H : ∀ (a b c : I), a ≠ b → a ≠ c → ∀ u v : Tag,
      (u = single a ∨ u = root b ∨ u = root c) →
      (v = single a ∨ v = root b ∨ v = root c) →
      freePair u v = none ∧ fixedPair u v = false := by decide +kernel
  intro x hx y hy
  have hh := H i j k hij hik (p.label x) (p.label y) ((mem_side p i j k x).mp hx)
    ((mem_side p i j k y).mp hy)
  exact forbidden_edge ht p x y hh.1 hh.2

private theorem single_independent {G : SimpleGraph V} (ht : G.CliqueFree 3)
    (p : Profiles G) (i : I) :
    ∀ x ∈ bucket p (single i), ∀ y ∈ bucket p (single i), ¬ G.Adj x y := by
  have H : ∀ i : I, freePair (single i) (single i) = none ∧
      fixedPair (single i) (single i) = false := by decide +kernel
  intro x hx y hy
  exact forbidden_edge ht p x y (by rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2]; exact (H i).1)
    (by rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2]; exact (H i).2)

private theorem side_disjoint {G : SimpleGraph V} (p : Profiles G)
    {i j k : I} (hij : i ≠ j) : Disjoint (S p i j k) (bucket p (single j)) := by
  have H : ∀ a b c : I, a ≠ b → ¬(single b = single a ∨ single b = root b ∨ single b = root c) :=
    by decide +kernel
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hh := (mem_side p i j k x).mp hx
  rw [(mem_filter.mp hy).2] at hh
  exact H i j k hij hh

private theorem side_degree {G : SimpleGraph V} (p : Profiles G)
    {i j k : I} (hjk : j ≠ k) {x : V} (hx : x ∈ bucket p (single j)) :
    degreeOn G (S p i j k) x = degreeOn G (bucket p (single i)) x + 1 := by
  have htag := (mem_filter.mp hx).2
  have H : ∀ j k : I, sees (single j) k = true ↔ j = k := by decide +kernel
  have hx' : 3 ≤ (p.label x).val := by rw [htag]; change 3 ≤ 3+j.val; omega
  have hj : G.Adj x (p.r j) := (p.sees_iff x hx' j).mp (by rw [htag]; exact (H j j).mpr rfl)
  have hk : ¬G.Adj x (p.r k) := fun h => hjk ((H j k).mp (htag ▸ (p.sees_iff x hx' k).mpr h))
  have hd : Disjoint (bucket p (single i)) {p.r j, p.r k} := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    have htag' := (mem_filter.mp hy).2
    have H' : ∀ i j : I, single i ≠ root j := by decide +kernel
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with h | h
    · exact H' i j (htag'.symm.trans ((p.root_iff y j).mpr h))
    · exact H' i k (htag'.symm.trans ((p.root_iff y k).mpr h))
  have hd' : p.r j ∉ ({p.r k} : Finset V) := by simpa using fun h => hjk (p.rinj h)
  unfold S degreeOn
  rw [sum_union hd, sum_insert hd', sum_singleton]
  simp [w,hj,hk]

private theorem single_degree {G : SimpleGraph V} (ht : G.CliqueFree 3) (p : Profiles G)
    (hb : ∀ i, size p (double i) = 0)
    {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x : V} (hx : x ∈ bucket p (single j)) :
    G.degree x = degreeOn G (bucket p (single i)) x + degreeOn G (bucket p (single k)) x + 1 := by
  have htag := (mem_filter.mp hx).2
  have H : ∀ a b c : I, a ≠ b → a ≠ c → b ≠ c → ∀ t : Tag,
      t ≠ root b → t ≠ single a → t ≠ single c → t ≠ double b →
      freePair (single b) t = none ∧ fixedPair (single b) t = false := by decide +kernel
  have hrow (t : Tag) : degreeOn G (bucket p t) x =
    (if t = single i then degreeOn G (bucket p (single i)) x else 0) +
    (if t = single k then degreeOn G (bucket p (single k)) x else 0) +
    (if t = root j then 1 else 0) := by
    have hd : ∀ a b : I, a ≠ b → single a ≠ single b := by decide +kernel
    have hsr : ∀ a b : I, single a ≠ root b := by decide +kernel
    rcases em (t = single i) with rfl | hti
    · simp [hd i k hik,hsr]
    rcases em (t = single k) with rfl | htk
    · simp [hd k i hik.symm,hsr]
    rcases em (t = root j) with rfl | htr
    · have hr : G.Adj x (p.r j) := (p.sees_iff x (by rw [htag]; change 3 ≤ 3 + j.val; omega) j).mp
        (by rw [htag]; exact (show ∀ i : I, sees (single i) i = true by decide +kernel) j)
      unfold degreeOn
      rw [root_bucket, sum_singleton]
      simp [w,hr,(hsr i j).symm,(hsr k j).symm]
    rcases em (t = double j) with rfl | htd
    · simp [empty_double p hb,degreeOn,hti,htk,htr]
    have hh := H i j k hij hik hjk t htr hti htk htd
    simp only [hti,htk,htr,if_false,add_zero]
    apply sum_eq_zero
    intro y hy
    have hty := (mem_filter.mp hy).2
    have hn := forbidden_edge ht p x y (by rw [htag,hty]; exact hh.1)
      (by rw [htag,hty]; exact hh.2)
    simp [w,hn]
  have H' := sum_tagged p (w G x)
  change (∑ t, degreeOn G (bucket p t) x) = degreeOn G univ x at H'
  rw [degreeOn_eq_degree] at H'
  rw [← H']
  rw [sum_congr (s₁ := (univ : Finset Tag)) rfl (fun t _ => hrow t)]
  simp [sum_add_distrib]

private noncomputable def gain {G : SimpleGraph V} (p : Profiles G) (i k : I) (x : V) : ℕ :=
  degreeOn G (bucket p (single k)) x - (degreeOn G (bucket p (single i)) x + 1)

private theorem gain_bound {G : SimpleGraph V} (ht : G.CliqueFree 3)
    (hsat : ∀ x y, x ≠ y → ¬G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (p : Profiles G) (hb : ∀ i, size p (double i) = 0)
    (hbad : ∀ c, 50 < loss G c univ)
    {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∑ x ∈ bucket p (single j), gain p i k x) ≤ freeCount p i + size p triple - 26 := by
  let A := S p i j k
  let B := bucket p (single j)
  let W := B.filter (fun x => 0 < gain p i k x)
  have hsub : W ⊆ B := filter_subset ..
  have hA := side_independent ht p hij hik
  have hW : ∀ x ∈ W, ∀ y ∈ W, ¬G.Adj x y :=
    fun x hx y hy => single_independent ht p j x (hsub hx) y (hsub hy)
  have hdis := (side_disjoint p (k := k) hij).mono_right hsub
  have H := cut_switch_independent G A W hA hW hdis
  have HA := cut_switch_independent G A ∅ hA (by simp) (by simp)
  simp only [union_empty, sum_empty, mul_zero, add_zero] at HA
  have Hℓ := profile_loss ht hsat p i
  rw [template_side p hb hij hik hjk] at Hℓ
  simp [hb] at Hℓ
  have per (x : V) (hx : x ∈ W) : G.degree x = 2 * degreeOn G A x + gain p i k x := by
    rw [single_degree ht p hb hij hik hjk (hsub hx), side_degree p hjk (hsub hx)]
    have hg := (mem_filter.mp hx).2
    change 0 < degreeOn G (bucket p (single k)) x -
      (degreeOn G (bucket p (single i)) x + 1) at hg
    unfold gain
    omega
  have sum_per := sum_congr rfl per
  rw [sum_add_distrib, ← mul_sum] at sum_per
  rw [sum_per] at H
  have hg : (∑ x ∈ W, gain p i k x) = ∑ x ∈ B, gain p i k x := by
    unfold W
    rw [sum_filter]
    exact sum_congr rfl fun x _ => by
      by_cases h : 0 < gain p i k x
      · simp [h]
      · have he : gain p i k x = 0 := by omega
        simp [he]
  change (∑ x ∈ W, gain p i k x) = (∑ x ∈ bucket p (single j), gain p i k x) at hg
  rw [hg] at H
  have hav := hbad (side (A ∪ W))
  change loss G (side A) univ = 2 * (freeCount p i + size p triple) at Hℓ
  omega

private theorem degreeOn_le {G : SimpleGraph V} (A : Finset V) (x : V) :
    degreeOn G A x ≤ G.degree x := by
  rw [← degreeOn_eq_degree G x]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ A) fun _ _ _ => Nat.zero_le _

private noncomputable def products (G : SimpleGraph V) (A B C : Finset V) : ℕ :=
  ∑ x ∈ A, degreeOn G B x * degreeOn G C x

private theorem products_comm (G : SimpleGraph V) (A B C : Finset V) :
    products G A B C = products G A C B := by
  unfold products
  exact sum_congr rfl fun x _ => mul_comm _ _

private theorem products_lower {G : SimpleGraph V} (hd : ∀ x, G.degree x ≤ 11)
    (A B C : Finset V) (s t : ℕ) (hs : s ≤ 5) (ht : t ≤ 5)
    (hg₁ : (∑ x ∈ A, (degreeOn G B x - (degreeOn G C x + 1))) ≤ s)
    (hg₂ : (∑ x ∈ A, (degreeOn G C x - (degreeOn G B x + 1))) ≤ t) :
    4 * (cross G A B + cross G A C) ≤ products G A B C + 16 * A.card + 2 * (s + t) := by
  have hp (x : V) (hx : x ∈ A) :
      4 * (degreeOn G B x + degreeOn G C x) ≤
        degreeOn G B x * degreeOn G C x + 16 +
          2 * ((degreeOn G B x - (degreeOn G C x + 1)) +
            (degreeOn G C x - (degreeOn G B x + 1))) := by
    have h1 := (single_le_sum (s := A) (f := fun x => degreeOn G B x - (degreeOn G C x + 1))
      (fun _ _ => Nat.zero_le _) hx).trans hg₁
    have h2 := (single_le_sum (s := A) (f := fun x => degreeOn G C x - (degreeOn G B x + 1))
      (fun _ _ => Nat.zero_le _) hx).trans hg₂
    have hb := (degreeOn_le B x).trans (hd x)
    have hc := (degreeOn_le C x).trans (hd x)
    exact Erdos23ThreeArithmetic.product_tangent _ _ hb hc (by omega) (by omega)
  have H := sum_le_sum hp
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at H
  rw [← mul_sum, ← mul_sum] at H
  simp only [sum_add_distrib] at H
  unfold cross products
  omega

private theorem products_upper (G : SimpleGraph V) (ht : G.CliqueFree 3) (A B C : Finset V) :
    products G B A C + products G C A B ≤ A.card * cross G B C := by
  have hp (x y : V) :
      w G x y * degreeOn G A x + w G x y * degreeOn G A y ≤ A.card * w G x y := by
    by_cases h : G.Adj x y
    · simpa [w,h] using degreeOn_sum_of_adj_le_card G ht A h
    · simp [w,h]
  have H := sum_le_sum (s := B) fun x _ => sum_le_sum (s := C) fun y _ => hp x y
  simp only [sum_add_distrib] at H
  have hB : (∑ x ∈ B, ∑ y ∈ C, w G x y * degreeOn G A x) = products G B A C := by
    unfold products degreeOn
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    exact sum_congr rfl fun y _ => mul_comm _ _
  have hC : (∑ x ∈ B, ∑ y ∈ C, w G x y * degreeOn G A y) = products G C A B := by
    rw [sum_comm]
    unfold products degreeOn
    apply sum_congr rfl
    intro y _
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by simp [w,G.adj_comm x y,mul_comm]
  rw [hB,hC] at H
  simpa [cross,degreeOn,mul_sum] using H

/-- With at most 100 edges, a maximal triangle-free graph of maximum degree at most eleven has the
required cut whenever it has a vertex of degree three. -/
theorem cut_of_degree_three (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hsat : ∀ x y, x ≠ y → ¬G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hm : G.edgeFinset.card ≤ 100) (hd : ∀ x, G.degree x ≤ 11)
    (v : V) (hv : G.degree v = 3) : ∃ c, loss G c univ ≤ 50 := by
  classical
  by_contra! hbad
  obtain ⟨p,hv'⟩ := profiles_of_vertex G ht hsat v hv
  let A₀ := bucket p 3
  let A₁ := bucket p 4
  let A₂ := bucket p 5
  let a₀ := size p 3
  let a₁ := size p 4
  let a₂ := size p 5
  let b₀ := size p 6
  let b₁ := size p 7
  let b₂ := size p 8
  let z := size p 9
  let e₀ := freeCount p 0
  let e₁ := freeCount p 1
  let e₂ := freeCount p 2
  have hz : 1 ≤ z := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv'⟩⟩
  have hcount : a₀+a₁+a₂+b₀+b₁+b₂+z = 22 := by
    have h := total_sizes p
    rw [sum_tag] at h
    rw [show size p 0 = 1 from size_roots p 0, show size p 1 = 1 from size_roots p 1,
      show size p 2 = 1 from size_roots p 2] at h
    change 1+(1+(1+(a₀+(a₁+(a₂+(b₀+(b₁+(b₂+z))))))))=25 at h
    omega
  have hmass : e₀+e₁+e₂+a₀+a₁+a₂+2*(b₀+b₁+b₂)+3*z+a₀*b₀+a₁*b₁+a₂*b₂ ≤ 100 :=
    (le_of_eq (profile_mass ht hsat p).symm).trans hm
  have hr₀ : a₀+z+b₁+b₂ ≤ 11 := by
    have H := profile_root ht hsat p 0
    rw [sum_i] at H
    change G.degree (p.r 0) = a₀+z+(0+(b₁+b₂)) at H
    have := hd (p.r 0)
    omega
  have hr₁ : a₁+z+b₀+b₂ ≤ 11 := by
    have H := profile_root ht hsat p 1
    rw [sum_i] at H
    change G.degree (p.r 1) = a₁+z+(b₀+(0+b₂)) at H
    have := hd (p.r 1)
    omega
  have hr₂ : a₂+z+b₀+b₁ ≤ 11 := by
    have H := profile_root ht hsat p 2
    rw [sum_i] at H
    change G.degree (p.r 2) = a₂+z+(b₀+(b₁+0)) at H
    have := hd (p.r 2)
    omega
  have hc (i : I) : 26 ≤ freeCount p i + size p triple +
      ∑ j, if j = i then 0 else size p (double j) := by
    have H := profile_loss ht hsat p i
    have HH := hbad (fun x => template i (p.label x))
    omega
  have hc₀ : 26 ≤ e₀+z+b₁+b₂ := by
    have H := hc 0
    rw [sum_i] at H
    change 26 ≤ e₀+z+(0+(b₁+b₂)) at H
    omega
  have hc₁ : 26 ≤ e₁+z+b₀+b₂ := by
    have H := hc 1
    rw [sum_i] at H
    change 26 ≤ e₁+z+(b₀+(0+b₂)) at H
    omega
  have hc₂ : 26 ≤ e₂+z+b₀+b₁ := by
    have H := hc 2
    rw [sum_i] at H
    change 26 ≤ e₂+z+(b₀+(b₁+0)) at H
    omega
  have hb := Erdos23ThreeArithmetic.no_double_profiles a₀ a₁ a₂ b₀ b₁ b₂ z e₀ e₁ e₂ hz
    hcount hr₀ hr₁ hr₂ hmass (cross_le G A₁ A₂) (cross_le G A₀ A₂) (cross_le G A₀ A₁)
    hc₀ hc₁ hc₂ (tripartite_cross G ht A₀ A₁ A₂)
  have hb₀ : b₀ = 0 := by omega
  have hb₁ : b₁ = 0 := by omega
  have hb₂ : b₂ = 0 := by omega
  have hb' (i : I) : size p (double i) = 0 := by
    fin_cases i
    · exact hb₀
    · exact hb₁
    · exact hb₂
  rw [hb₀,hb₁,hb₂] at hmass
  simp only [Nat.mul_zero, add_zero] at hmass
  have hA : a₀+a₁+a₂+z = 22 := by omega
  have hE : e₀+e₁+e₂+2*z ≤ 78 := by omega
  have hz5 : z ≤ 5 := by omega
  have he (i : I) : freeCount p i ≤ 26 := by
    fin_cases i
    · change e₀ ≤ 26; omega
    · change e₁ ≤ 26; omega
    · change e₂ ≤ 26; omega
  have hpro {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :=
    products_lower hd (bucket p (single i)) (bucket p (single j)) (bucket p (single k))
      (freeCount p k + z - 26) (freeCount p j + z - 26)
      (by have := he k; omega) (by have := he j; omega)
      (gain_bound ht hsat p hb' hbad hik.symm hjk.symm hij)
      (gain_bound ht hsat p hb' hbad hij.symm hjk hik)
  have P₀ := hpro (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  change 4*(e₂+e₁) ≤ products G A₀ A₁ A₂+16*a₀+2*((e₂+z-26)+(e₁+z-26)) at P₀
  have P₁ := hpro (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
  rw [cross_comm G (bucket p (single 1)) (bucket p (single 0))] at P₁
  change 4*(e₂+e₀) ≤ products G A₁ A₀ A₂+16*a₁+2*((e₂+z-26)+(e₀+z-26)) at P₁
  have P₂ := hpro (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
  rw [cross_comm G (bucket p (single 2)) (bucket p (single 0)),
    cross_comm G (bucket p (single 2)) (bucket p (single 1))] at P₂
  change 4*(e₁+e₀) ≤ products G A₂ A₀ A₁+16*a₂+2*((e₁+z-26)+(e₀+z-26)) at P₂
  have U₀ := products_upper G ht A₀ A₁ A₂
  change products G A₁ A₀ A₂+products G A₂ A₀ A₁ ≤ a₀*e₀ at U₀
  have U₁ := products_upper G ht A₁ A₀ A₂
  rw [products_comm G A₂ A₁ A₀] at U₁
  change products G A₀ A₁ A₂+products G A₂ A₀ A₁ ≤ a₁*e₁ at U₁
  have U₂ := products_upper G ht A₂ A₀ A₁
  rw [products_comm G A₀ A₂ A₁,products_comm G A₁ A₂ A₀] at U₂
  change products G A₀ A₁ A₂+products G A₁ A₀ A₂ ≤ a₂*e₂ at U₂
  exact Erdos23ThreeArithmetic.no_single_profiles a₀ a₁ a₂ z e₀ e₁ e₂ hz hA hE
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end Erdos23ThreeProfiles

