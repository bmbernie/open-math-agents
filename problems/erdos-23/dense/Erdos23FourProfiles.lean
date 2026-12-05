import Erdos23Dense
import Mathlib.Tactic.FinCases

/-! Six cuts around a degree-four vertex with few singleton neighborhood profiles. -/

open Finset SimpleGraph N5Reduction Erdos23Dense
open scoped Classical

namespace Erdos23FourProfiles

private abbrev Root := Fin 4
private abbrev Mask := Fin 16
private abbrev Tag := Sum Root Mask

private def sees (m : Mask) (i : Root) : Bool := m.val.testBit i.val

private def rank (m : Mask) : ℕ := (univ.filter (fun i : Root => sees m i = true)).card

private def rootColor (s : Fin 3) (i : Root) : Bool :=
  decide (i.val ≠ 0 ∧ i.val ≠ s.val + 1)

private def zeroRoots (s : Fin 3) (m : Mask) : ℕ :=
  (univ.filter (fun i : Root => sees m i = true ∧ rootColor s i = false)).card

private def color (s : Fin 3) (o : Bool) : Tag → Bool
  | .inl i => rootColor s i
  | .inr m =>
    if rank m = 4 then o
    else if 2 * zeroRoots s m = rank m then if sees m 0 then o else !o
    else decide (rank m < 2 * zeroRoots s m)

private def score (a b : Tag) : ℕ :=
  ∑ s : Fin 3, ((if color s false a = color s false b then 1 else 0) +
    (if color s true a = color s true b then 1 else 0))

private def compatible : Tag → Tag → Prop
  | .inl _, .inl _ => False
  | .inl i, .inr m => sees m i = true
  | .inr m, .inl i => sees m i = true
  | .inr m, .inr n => 0 < rank m ∧ 0 < rank n ∧ ∀ i : Root, ¬(sees m i = true ∧ sees n i = true)

private instance (a b : Tag) : Decidable (compatible a b) := by
  cases a <;> cases b <;> unfold compatible <;> infer_instance

private def role : Tag → Tag → ℕ
  | .inl _, _ => 0
  | .inr m, .inl _ => if rank m = 4 then 3 else if 2 ≤ rank m then 2 else 0
  | .inr m, .inr _ => if rank m = 1 then 2 else 0

set_option maxRecDepth 1000 in
private theorem score_bound (a b : Tag) (h : compatible a b) :
    score a b ≤ role a b + role b a := by
  cases a with
  | inl i =>
    cases b with
    | inl j => exact False.elim h
    | inr n =>
      have hh : ∀ i : Root, ∀ n : Mask, compatible (.inl i) (.inr n) →
          score (.inl i) (.inr n) ≤ role (.inl i) (.inr n) + role (.inr n) (.inl i) := by
        decide +kernel
      exact hh i n h
  | inr m =>
    cases b with
    | inl i =>
      have hh : ∀ i : Root, ∀ m : Mask, compatible (.inr m) (.inl i) →
          score (.inr m) (.inl i) ≤ role (.inr m) (.inl i) + role (.inl i) (.inr m) := by
        decide +kernel
      exact hh i m h
    | inr n =>
      have hh : ∀ m n : Mask, compatible (.inr m) (.inr n) →
          score (.inr m) (.inr n) ≤ role (.inr m) (.inr n) + role (.inr n) (.inr m) := by
        decide +kernel
      exact hh m n h

private theorem mask_exists (f : Root → Bool) : ∃ m, ∀ i, sees m i = f i := by
  have hh : ∀ f : Root → Bool, ∃ m : Mask, ∀ i, sees m i = f i := by decide +kernel
  exact hh f

private theorem labels {G : SimpleGraph V} (r : Root ↪ V) :
    ∃ l : V → Tag, (∀ x i, l x = .inl i ↔ x = r i) ∧
      (∀ x m, l x = .inr m → ∀ i, sees m i = true ↔ G.Adj x (r i)) := by
  classical
  have H (x : V) : ∃ t : Tag, (∀ i, t = .inl i ↔ x = r i) ∧
      (∀ m, t = .inr m → ∀ i, sees m i = true ↔ G.Adj x (r i)) := by
    by_cases h : ∃ i, x = r i
    · obtain ⟨j,rfl⟩ := h
      refine ⟨.inl j,fun i => ?_,by simp⟩
      simp [r.injective.eq_iff]
    · obtain ⟨m,hm⟩ := mask_exists fun i => decide (G.Adj x (r i))
      refine ⟨.inr m,fun i => ?_,fun m' ht i => ?_⟩
      · exact iff_of_false (by simp) (fun hx => h ⟨i,hx⟩)
      · cases ht
        rw [hm i,decide_eq_true_eq]
  choose l h using H
  exact ⟨l,fun x => (h x).1,fun x => (h x).2⟩

private noncomputable def rootSum (G : SimpleGraph V) (r : Root ↪ V) (x : V) : ℕ :=
  ∑ i : Root, w G x (r i)

private theorem sum_over_roots (r : Root ↪ V) (f : V → ℕ) :
    (∑ y ∈ univ.map r, f y) = ∑ i, f (r i) := sum_map univ r f

private theorem rootSum_le (G : SimpleGraph V) (r : Root ↪ V) (x : V) :
    rootSum G r x ≤ 4 := by
  calc
    rootSum G r x ≤ ∑ _i : Root, 1 := sum_le_sum fun i _ => by by_cases h : G.Adj x (r i) <;> simp [w,h]
    _ = 4 := by simp

private theorem row_budget {G : SimpleGraph V} (r : Root ↪ V) (l : V → Tag)
    (hl : ∀ x i, l x = .inl i ↔ x = r i)
    (hm : ∀ x m, l x = .inr m → ∀ i, sees m i = true ↔ G.Adj x (r i))
    (x : V) :
    (∑ y, role (l x) (l y) * w G x y) ≤ 2 * rootSum G r x +
      (if rootSum G r x = 1 then 2 * (G.degree x - 2) else 0) + (if rootSum G r x = 4 then 4 else 0) := by
  classical
  let U : Finset V := univ.map r
  have hU (y : V) : y ∈ U ↔ ∃ i : Root, y = r i := by
    simp [U, eq_comm]
  cases hx : l x with
  | inl i =>
    simp only [role, zero_mul, sum_const_zero]
    omega
  | inr m =>
    have he : rootSum G r x = rank m := by
      unfold rootSum rank
      simp [w, ← hm x m hx]
    have hc (y : V) : (∃ j, l y = .inl j) ↔ y ∈ U := by
      simp only [hU,hl]
    have hrank : rank m ≤ 4 := by rw [← he]; exact rootSum_le G r x
    let k := rank m
    have hterm (y : V) :
        role (.inr m) (l y) =
          if y ∈ U then (if k = 4 then 3 else if 2 ≤ k then 2 else 0)
          else if k = 1 then 2 else 0 := by
      cases hy : l y with
      | inl j =>
        rw [if_pos ((hc y).mp ⟨j,hy⟩)]
        rfl
      | inr n =>
        rw [if_neg (fun hyU => by rw [← hc y] at hyU; simp [hy] at hyU)]
        rfl
    have HU : (∑ y ∈ U, w G x y) = rootSum G r x := sum_over_roots r (w G x)
    have HC : (∑ y ∈ univ \ U, w G x y) + rootSum G r x = G.degree x := by
      rw [← HU, ← sum_union (sdiff_disjoint)]
      rw [sdiff_union_of_subset (subset_univ U)]
      exact degreeOn_eq_degree G x
    have Hrow :
        (∑ y, role (.inr m) (l y) * w G x y) =
          (if k = 4 then 3 else if 2 ≤ k then 2 else 0) * rootSum G r x +
          (if k = 1 then 2 else 0) * (∑ y ∈ univ \ U, w G x y) := by
      conv_lhs => rw [← sdiff_union_of_subset (subset_univ U), sum_union sdiff_disjoint]
      have h1 : (∑ y ∈ U, role (.inr m) (l y) * w G x y) =
          (if k = 4 then 3 else if 2 ≤ k then 2 else 0) * rootSum G r x := by
        rw [← HU, mul_sum]
        exact sum_congr rfl fun y hy => by rw [hterm,if_pos hy]
      have h2 : (∑ y ∈ univ \ U, role (.inr m) (l y) * w G x y) =
          (if k = 1 then 2 else 0) * (∑ y ∈ univ \ U, w G x y) := by
        rw [mul_sum]
        exact sum_congr rfl fun y hy => by rw [hterm,if_neg (mem_sdiff.mp hy).2]
      rw [h1,h2,add_comm]
    rw [Hrow,he]
    change (if k = 4 then 3 else if 2 ≤ k then 2 else 0) * k +
      (if k = 1 then 2 else 0) * (∑ y ∈ univ \ U, w G x y) ≤
      2 * k + (if k = 1 then 2 * (G.degree x - 2) else 0) + (if k = 4 then 4 else 0)
    have hk : k ≤ 4 := hrank
    rw [he] at HC
    change (∑ y ∈ univ \ U, w G x y) + k = G.degree x at HC
    interval_cases k
    all_goals norm_num at HC ⊢
    all_goals omega

private def boolToFin (b : Bool) : Fin 2 := if b then 1 else 0

private theorem boolToFin_inj : Function.Injective boolToFin := by decide +kernel

private def col (l : V → Tag) (s : Fin 3) (o : Bool) : Col :=
  fun x => boolToFin (color s o (l x))

private theorem sum_over_rootSum (G : SimpleGraph V) (r : Root ↪ V) :
    (∑ x, rootSum G r x) = ∑ i, G.degree (r i) := by
  unfold rootSum
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have h : (∑ x, w G x (r i)) = ∑ x, w G (r i) x :=
    sum_congr rfl fun x _ => by simp [w,G.adj_comm x (r i)]
  rw [h]
  exact degreeOn_eq_degree G (r i)

private theorem four_root_loss_bound (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (r : Root ↪ V) (hir : ∀ i j, ¬G.Adj (r i) (r j))
    (hcov : ∀ x, (∀ i, x ≠ r i) → ∃ i, G.Adj x (r i))
    (hbad : ∀ c, 50 < loss G c univ) :
    77 ≤ (∑ x, rootSum G r x) +
      2 * (univ.filter (fun x => rootSum G r x = 4)).card +
      ∑ x ∈ univ.filter (fun x => rootSum G r x = 1), (G.degree x - 2) := by
  classical
  obtain ⟨l,hl,hm⟩ := labels (G := G) r
  let U : Finset V := univ.map r
  let z := (univ.filter fun x => rootSum G r x = 4).card
  let D := ∑ x, rootSum G r x
  have hU (x : V) : x ∈ U ↔ ∃ i : Root, x = r i := by simp [U,eq_comm]
  have hok (x : V) (hx : x ∉ U) : 0 < rootSum G r x := by
    obtain ⟨i,hi⟩ := hcov x (fun j h => hx ((hU x).mpr ⟨j,h⟩))
    have h1 : w G x (r i) ≤ rootSum G r x :=
      single_le_sum (s := univ) (f := fun j => w G x (r j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    simp [w,hi] at h1
    omega
  have hre (x : V) (m : Mask) (h : l x = .inr m) : rootSum G r x = rank m := by
    unfold rootSum rank
    simp [w,← hm x m h]
  have hcomp (x y : V) (h : G.Adj x y) : compatible (l x) (l y) := by
    cases hx : l x with
    | inl i =>
      have hxi := (hl x i).mp hx
      cases hy : l y with
      | inl j =>
        have hyj := (hl y j).mp hy
        exact hir i j (hxi ▸ hyj ▸ h)
      | inr n => exact (hm y n hy i).mpr (hxi ▸ h.symm)
    | inr m =>
      cases hy : l y with
      | inl j => exact (hm x m hx j).mpr (((hl y j).mp hy) ▸ h)
      | inr n =>
        have hxo : x ∉ U := fun hU' => by
          obtain ⟨i,hi⟩ := (hU x).mp hU'
          have H := (hl x i).mpr hi
          rw [hx] at H
          cases H
        have hyo : y ∉ U := fun hU' => by
          obtain ⟨i,hi⟩ := (hU y).mp hU'
          have H := (hl y i).mpr hi
          rw [hy] at H
          cases H
        refine ⟨hre x m hx ▸ hok x hxo, hre y n hy ▸ hok y hyo, ?_⟩
        intro i hi
        exact ht {x,y,r i} (is3Clique_triple_iff.mpr
          ⟨h,(hm x m hx i).mp hi.1,(hm y n hy i).mp hi.2⟩)
  let f (s : Fin 3) (x y : V) := mono G (col l s false) x y + mono G (col l s true) x y
  let g (x y : V) := role (l x) (l y) * w G x y
  have hlocal (x y : V) : (∑ s, f s x y) ≤ g x y + g y x := by
    by_cases h : G.Adj x y
    · simpa [f,g,score,mono,col,boolToFin_inj.eq_iff,w,h,h.symm] using
        score_bound (l x) (l y) (hcomp x y h)
    · have h' : ¬G.Adj y x := fun hh => h hh.symm
      simp [f,g,mono,w,h,h']
  have H := sum_le_sum (s := (univ : Finset V)) fun x _ =>
    sum_le_sum (s := (univ : Finset V)) fun y _ => hlocal x y
  have HL : (∑ x, ∑ y, ∑ s, f s x y) =
      ∑ s, (loss G (col l s false) univ + loss G (col l s true) univ) := by
    simp_rw [show ∀ x : V, (∑ y, ∑ s, f s x y) = ∑ s, ∑ y, f s x y from fun _ => sum_comm]
    rw [sum_comm]
    simp [f,loss,total,sum_add_distrib]
  have HR : (∑ x, ∑ y, (g x y + g y x)) = 2 * ∑ x, ∑ y, g x y := by
    simp only [sum_add_distrib]
    have Hswap : (∑ x : V, ∑ y : V, g y x) = ∑ y : V, ∑ x : V, g y x := sum_comm
    rw [Hswap]
    omega
  rw [HL,HR] at H
  have Hrows := sum_le_sum (s := (univ : Finset V)) fun x _ => row_budget r l hl hm x
  change (∑ x, ∑ y, g x y) ≤ _ at Hrows
  have h1 (x : V) : (if rootSum G r x = 1 then 2 * (G.degree x - 2) else 0) =
      2 * (if rootSum G r x = 1 then G.degree x - 2 else 0) := by split_ifs <;> simp
  have h4 (x : V) : (if rootSum G r x = 4 then 4 else 0) =
      4 * (if rootSum G r x = 4 then 1 else 0) := by split_ifs <;> simp
  simp only [h1,h4,sum_add_distrib,← mul_sum,sum_boole,← sum_filter] at Hrows
  change (∑ x, ∑ y, g x y) ≤ 2 * D +
    2 * (∑ x ∈ univ.filter (fun x => rootSum G r x = 1), (G.degree x - 2)) + 4 * z at Hrows
  have hp (s : Fin 3) : 102 ≤ loss G (col l s false) univ + loss G (col l s true) univ := by
    have h₀ := hbad (col l s false)
    have h₁ := hbad (col l s true)
    omega
  have Hlower := sum_le_sum (s := (univ : Finset (Fin 3))) (fun s _ => hp s)
  simp only [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at Hlower
  change 77 ≤ D + 2*z + ∑ x ∈ univ.filter (fun x => rootSum G r x = 1), (G.degree x - 2)
  omega

private theorem four_roots (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hsat : ∀ x y, x ≠ y → ¬G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (v : V) (hv : G.degree v = 4) :
    ∃ r : Root ↪ V, univ.map r = G.neighborFinset v ∧ (∀ i j, ¬G.Adj (r i) (r j)) ∧
      ∀ x, (∀ i, x ≠ r i) → ∃ i, G.Adj x (r i) := by
  classical
  let U := G.neighborFinset v
  have hu : Fintype.card ↥U = 4 := by
    rw [Fintype.card_coe]
    exact (G.card_neighborFinset_eq_degree v).trans hv
  let e : Root ≃ ↥U := (Fintype.equivFinOfCardEq hu).symm
  let r : Root ↪ V := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hr (i : Root) : r i ∈ U := (e i).property
  have H (x : V) : x ∈ U ↔ ∃ i : Root, x = r i := by
    constructor
    · intro hx
      refine ⟨e.symm ⟨x,hx⟩, ?_⟩
      change x = ((e (e.symm ⟨x,hx⟩) : U) : V)
      rw [e.apply_symm_apply]
    · rintro ⟨i,rfl⟩
      exact hr i
  have hU : univ.map r = U := by ext x; simp [H x,eq_comm]
  have hnr (i : Root) : G.Adj v (r i) := (G.mem_neighborFinset v (r i)).mp (hr i)
  refine ⟨r,hU,(fun i j h =>
    ht {v,r i,r j} (is3Clique_triple_iff.mpr ⟨hnr i,hnr j,h⟩)),?_⟩
  · intro x hx
    by_cases he : x = v
    · exact ⟨0,he.symm ▸ hnr 0⟩
    have hn : ¬G.Adj v x := fun h =>
      hx _ ((H x).mp ((G.mem_neighborFinset v x).mpr h)).choose_spec
    obtain ⟨y,hvy,hxy⟩ := hsat v x (Ne.symm he) hn
    obtain ⟨i,hi⟩ := (H y).mp ((G.mem_neighborFinset v y).mpr hvy)
    exact ⟨i,hi ▸ hxy⟩
private noncomputable def rootNeighbors (G : SimpleGraph V) (r : Root ↪ V) (x : V) : Finset Root :=
  univ.filter (fun j => G.Adj x (r j))

private theorem card_rootNeighbors (G : SimpleGraph V) (r : Root ↪ V) (x : V) :
    (rootNeighbors G r x).card = rootSum G r x := by simp [rootNeighbors,rootSum,w]

private theorem rootSum_mem (G : SimpleGraph V) (r : Root ↪ V) (x : V) (i : Root) :
    i ∈ rootNeighbors G r x ↔ G.Adj x (r i) := by simp [rootNeighbors]

private theorem root_profile_counts (G : SimpleGraph V) (r : Root ↪ V)
    (hir : ∀ i j, ¬G.Adj (r i) (r j))
    (hcov : ∀ x, (∀ i, x ≠ r i) → ∃ i, G.Adj x (r i)) :
    let a := (univ.filter (fun x => rootSum G r x = 1)).card
    let b := (univ.filter (fun x => rootSum G r x = 2)).card
    let c := (univ.filter (fun x => rootSum G r x = 3)).card
    let z := (univ.filter (fun x => rootSum G r x = 4)).card
    (∑ x, rootSum G r x) + a = 42 + c + 2*z ∧ a+b+c+z=21 := by
  classical
  let U : Finset V := univ.map r
  have hU (x : V) : x ∈ U ↔ ∃ i : Root, x = r i := by simp [U,eq_comm]
  have hu : U.card = 4 := by simp [U]
  have hik (x : V) (hx : x ∈ U) : rootSum G r x = 0 := by
    obtain ⟨i,rfl⟩ := (hU x).mp hx
    simp [rootSum,w,hir]
  have hok (x : V) (hx : x ∉ U) : 0 < rootSum G r x := by
    obtain ⟨i,hi⟩ := hcov x (fun j h => hx ((hU x).mpr ⟨j,h⟩))
    rw [← card_rootNeighbors]
    exact card_pos.mpr ⟨i,(rootSum_mem G r x i).mpr hi⟩
  have hp (x : V) :
      rootSum G r x + (if rootSum G r x = 1 then 1 else 0) =
        2 * (if x ∉ U then 1 else 0) + (if rootSum G r x = 3 then 1 else 0) +
          2 * (if rootSum G r x = 4 then 1 else 0) := by
    by_cases hx : x ∈ U
    · simp [hx,hik x hx]
    · have hlo := hok x hx
      have hi := rootSum_le G r x
      simp only [hx,not_false_eq_true,if_true]
      split_ifs <;> omega
  have hq (x : V) :
      (if rootSum G r x = 1 then 1 else 0) + (if rootSum G r x = 2 then 1 else 0) +
        (if rootSum G r x = 3 then 1 else 0) + (if rootSum G r x = 4 then 1 else 0) =
          if x ∉ U then 1 else 0 := by
    by_cases hx : x ∈ U
    · simp [hx,hik x hx]
    · have hlo := hok x hx
      have hi := rootSum_le G r x
      simp only [hx,not_false_eq_true,if_true]
      split_ifs <;> omega
  have hP := sum_congr (s₁ := (univ : Finset V)) rfl (fun x _ => hp x)
  have hQ := sum_congr (s₁ := (univ : Finset V)) rfl (fun x _ => hq x)
  have hfilter : univ.filter (fun x => x ∉ U) = univ \ U := by ext x; simp
  simp only [sum_add_distrib, ← mul_sum, sum_boole, hfilter,
    card_sdiff_of_subset (subset_univ U), hu, card_univ, Fintype.card_fin] at hP hQ
  exact ⟨hP,hQ⟩

/-- In a maximal triangle-free graph of maximum degree at most nine, at least eight vertices
have exactly one common neighbor with a vertex of degree four. -/
theorem eight_singleton_profiles (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hsat : ∀ x y, x ≠ y → ¬G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (cap : ∀ x, G.degree x ≤ 9) (v : V) (hv : G.degree v = 4) :
    8 ≤ (univ.filter (fun x => degreeOn G (G.neighborFinset v) x = 1)).card := by
  obtain ⟨r, hU, hir, hcov⟩ := four_roots G ht hsat v hv
  have he (x : V) : rootSum G r x = degreeOn G (G.neighborFinset v) x := by
    rw [← hU]
    exact (sum_over_roots r (w G x)).symm
  have hv4 : rootSum G r v = 4 := by
    rw [he]
    have allNeighbors : (G.neighborFinset v).filter (G.Adj v) = G.neighborFinset v := by
      ext x
      simp
    calc
      degreeOn G (G.neighborFinset v) v = (G.neighborFinset v).card := by
        simpa [degreeOn, w] using congrArg card allNeighbors
      _ = 4 := (G.card_neighborFinset_eq_degree v).trans hv
  have hasFour : 0 < (univ.filter (fun x => rootSum G r x = 4)).card :=
    card_pos.mpr ⟨v, by simp [hv4]⟩
  have count : (∑ x, rootSum G r x) ≤ 36 := by
    rw [sum_over_rootSum]
    calc
      (∑ i, G.degree (r i)) ≤ ∑ _i : Root, 9 := sum_le_sum fun i _ => cap (r i)
      _ = 36 := by decide
  obtain ⟨eq, _⟩ := root_profile_counts G r hir hcov
  simp_rw [← he]
  omega

private theorem cut_of_four_roots (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (r : Root ↪ V) (hir : ∀ i j, ¬G.Adj (r i) (r j))
    (hcov : ∀ x, (∀ i, x ≠ r i) → ∃ i, G.Adj x (r i))
    (hd : ∀ x, G.degree x ≤ 11)
    (hfew : (univ.filter fun x => rootSum G r x = 1).card ≤ 3) :
    ∃ c, loss G c univ ≤ 50 := by
  classical
  by_contra! hbad
  let A := univ.filter (fun x => rootSum G r x = 1)
  let z := (univ.filter (fun x => rootSum G r x = 4)).card
  let D := ∑ x, rootSum G r x
  have hb := four_root_loss_bound G ht r hir hcov hbad
  change 77 ≤ D + 2*z + ∑ x ∈ A, (G.degree x - 2) at hb
  obtain ⟨hc,_⟩ := root_profile_counts G r hir hcov
  change D + A.card = 42 + _ + 2*z at hc
  have hD : D ≤ 44 := by
    unfold D
    rw [sum_over_rootSum]
    simpa using (sum_le_sum (s := (univ : Finset Root)) (fun i _ => hd (r i)))
  have hW : (∑ x ∈ A, (G.degree x - 2)) ≤ 9*A.card := by
    have H := sum_le_sum (s := A) (f := fun x => G.degree x-2) (g := fun _ => 9)
      (fun x _ => by have := hd x; omega)
    simpa [Nat.mul_comm] using H
  change A.card ≤ 3 at hfew
  omega

/-- A vertex of degree four yields the required cut if at most three vertices see exactly one
of its neighbors. -/
theorem cut_of_degree_four_few_singletons (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hsat : ∀ x y, x ≠ y → ¬G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hd : ∀ x, G.degree x ≤ 11) (v : V) (hv : G.degree v = 4)
    (hfew : (univ.filter (fun x => degreeOn G (G.neighborFinset v) x = 1)).card ≤ 3) :
    ∃ c, loss G c univ ≤ 50 := by
  obtain ⟨r,hU,hir,hcov⟩ := four_roots G ht hsat v hv
  have he (x : V) : rootSum G r x = degreeOn G (G.neighborFinset v) x := by
    rw [← hU]
    exact (sum_over_roots r (w G x)).symm
  exact cut_of_four_roots G ht r hir hcov hd (by simpa only [he] using hfew)

private theorem sum_root_degree_le_one (G : SimpleGraph V) (r : Root ↪ V)
    (hd : ∀ x, G.degree x ≤ 11) (i : Root) :
    (∑ j, G.degree (r j)) ≤ 33 + G.degree (r i) := by
  classical
  have he := sum_erase_add (univ : Finset Root) (fun j => G.degree (r j)) (mem_univ i)
  have hb := sum_le_sum (s := (univ : Finset Root).erase i)
    (f := fun j => G.degree (r j)) (g := fun _ => 11) (fun j _ => hd (r j))
  simp [card_erase_of_mem (mem_univ i)] at hb
  omega

private theorem sum_root_degree_le_pair (G : SimpleGraph V) (r : Root ↪ V)
    (hd : ∀ x, G.degree x ≤ 11) {i j : Root} (hij : i ≠ j) :
    (∑ k, G.degree (r k)) ≤ 22 + G.degree (r i) + G.degree (r j) := by
  classical
  have he := sum_erase_add (univ : Finset Root) (fun j => G.degree (r j)) (mem_univ i)
  have hj : j ∈ (univ : Finset Root).erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have hf := sum_erase_add ((univ : Finset Root).erase i) (fun j => G.degree (r j)) hj
  have hb := sum_le_sum (s := ((univ : Finset Root).erase i).erase j)
    (f := fun j => G.degree (r j)) (g := fun _ => 11) (fun k _ => hd (r k))
  simp [card_erase_of_mem hj,card_erase_of_mem (mem_univ i)] at hb
  omega

private theorem root_neighbors_disjoint (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (r : Root ↪ V) {x y : V} (h : G.Adj x y) :
    Disjoint (rootNeighbors G r x) (rootNeighbors G r y) := by
  apply Finset.disjoint_left.mpr
  intro j hx hy
  exact ht {x,y,r j} (is3Clique_triple_iff.mpr
    ⟨h,(rootSum_mem G r x j).mp hx,(rootSum_mem G r y j).mp hy⟩)

private theorem singleton_double_complete (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hsat : ∀ x y, x ≠ y → ¬G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (r : Root ↪ V) (hcov : ∀ x, (∀ i, x ≠ r i) → ∃ i, G.Adj x (r i))
    (i : Root) (hone : ∀ x, rootSum G r x = 1 → G.Adj x (r i))
    {x y : V} (hx : rootSum G r x = 1) (hy : rootSum G r y = 2) (hyi : ¬G.Adj y (r i)) :
    G.Adj x y := by
  classical
  let X := rootNeighbors G r x
  let Y := rootNeighbors G r y
  have hXi : i ∈ X := (rootSum_mem G r x i).mpr (hone x hx)
  have hYni : i ∉ Y := fun h => hyi ((rootSum_mem G r y i).mp h)
  have hXc : X.card = 1 := (card_rootNeighbors G r x).trans hx
  have hYc : Y.card = 2 := (card_rootNeighbors G r y).trans hy
  have hX : X = {i} := by
    obtain ⟨j,hj⟩ := card_eq_one.mp hXc
    have hi : i = j := by simpa [hj] using hXi
    rw [hj,hi]
  have hXY : Disjoint X Y := by rwa [hX,disjoint_singleton_left]
  have hne : x ≠ y := fun e => by rw [e,hy] at hx; omega
  by_contra hno
  obtain ⟨z,hxz,hyz⟩ := hsat x y hne hno
  have hznot (j : Root) : z ≠ r j := by
    intro hz
    have hXj : j ∈ X := (rootSum_mem G r x j).mpr (hz ▸ hxz)
    have hYj : j ∈ Y := (rootSum_mem G r y j).mpr (hz ▸ hyz)
    exact Finset.disjoint_left.mp hXY hXj hYj
  let Z := rootNeighbors G r z
  have hZ : Disjoint Z (X ∪ Y) := Finset.disjoint_union_right.mpr
    ⟨(root_neighbors_disjoint G ht r hxz).symm,(root_neighbors_disjoint G ht r hyz).symm⟩
  have hC := card_le_univ (s := Z ∪ (X ∪ Y))
  rw [card_union_of_disjoint hZ,card_union_of_disjoint hXY,hXc,hYc] at hC
  have hZc : 0 < Z.card := by
    obtain ⟨j,hj⟩ := hcov z hznot
    exact card_pos.mpr ⟨j,(rootSum_mem G r z j).mpr hj⟩
  have hz1 : rootSum G r z = 1 := by
    rw [← card_rootNeighbors]
    change Z.card = 1
    simp at hC
    omega
  have hZi : i ∈ Z := (rootSum_mem G r z i).mpr (hone z hz1)
  exact Finset.disjoint_left.mp (root_neighbors_disjoint G ht r hxz) hXi hZi

private theorem cut_of_four_roots_exact_singletons (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hsat : ∀ x y, x ≠ y → ¬G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (r : Root ↪ V) (hir : ∀ i j, ¬G.Adj (r i) (r j))
    (hcov : ∀ x, (∀ i, x ≠ r i) → ∃ i, G.Adj x (r i))
    (hd : ∀ x, G.degree x ≤ 11)
    (hed : ∀ x y, G.Adj x y → G.degree x + G.degree y ≤ 19)
    (hfour : (univ.filter fun x => rootSum G r x = 1).card = 4)
    (hquad : ∃ x, rootSum G r x = 4) :
    ∃ c, loss G c univ ≤ 50 := by
  classical
  by_contra! hbad
  let A := univ.filter (fun x => rootSum G r x = 1)
  let B := univ.filter (fun x => rootSum G r x = 2)
  let C := univ.filter (fun x => rootSum G r x = 3)
  let Z := univ.filter (fun x => rootSum G r x = 4)
  let D := ∑ x, rootSum G r x
  let W := ∑ x ∈ A, (G.degree x - 2)
  have hA : A.card = 4 := hfour
  have hz : 1 ≤ Z.card := by
    obtain ⟨x,hx⟩ := hquad
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ x,hx⟩⟩
  have hD : D ≤ 44 := by
    unfold D
    rw [sum_over_rootSum]
    simpa using (sum_le_sum (s := (univ : Finset Root)) (fun i _ => hd (r i)))
  have hb := four_root_loss_bound G ht r hir hcov hbad
  change 77 ≤ D + 2*Z.card + W at hb
  obtain ⟨hc,hcount⟩ := root_profile_counts G r hir hcov
  change D + A.card = 42 + C.card + 2*Z.card at hc
  change A.card + B.card + C.card + Z.card = 21 at hcount
  have hD₀ : 40 ≤ D := by omega
  have z₃ : Z.card ≤ 3 := by omega
  have droot (i : Root) : D ≤ 33 + G.degree (r i) :=
    (sum_over_rootSum G r).le.trans (sum_root_degree_le_one G r hd i)
  have dpair {i j : Root} (hij : i ≠ j) : D ≤ 22 + G.degree (r i) + G.degree (r j) :=
    (sum_over_rootSum G r).le.trans (sum_root_degree_le_pair G r hd hij)
  have Aroot (x : V) (hx : x ∈ A) : ∃ j : Root, G.Adj x (r j) := by
    have hx' : 0 < (rootNeighbors G r x).card := by
      rw [card_rootNeighbors,(mem_filter.mp hx).2]
      decide
    obtain ⟨j,hj⟩ := card_pos.mp hx'
    exact ⟨j,(rootSum_mem G r x j).mp hj⟩
  have wu : W ≤ 4 * (50-D) := by
    have h_i (x : V) (hx : x ∈ A) : G.degree x - 2 ≤ 50-D := by
      obtain ⟨j,hj⟩ := Aroot x hx
      have := hed x (r j) hj
      have := droot j
      omega
    have H := sum_le_sum (s := A) h_i
    simp [hA] at H
    exact H
  have hD₁ : D ≤ 42 := by
    by_contra! hh
    have hcases : D=43 ∨ D=44 := by omega
    rcases hcases with h | h <;> rw [h] at wu <;> omega
  have hz' : Z.card = if D = 42 then 2 else 1 := by
    by_cases h : D = 42
    · rw [if_pos h]
      rw [h] at wu
      omega
    · rw [if_neg h]
      omega
  let lo := if D = 42 then 9 else 8
  have hlo : ∃ i : Root, G.degree (r i) ≤ lo := by
    by_contra! h
    have h_i (x : V) (hx : x ∈ A) : G.degree x - 2 ≤ 16-lo := by
      obtain ⟨j,hj⟩ := Aroot x hx
      have := hed x (r j) hj
      have := h j
      omega
    have H := sum_le_sum (s := A) h_i
    simp [hA] at H
    change W ≤ 4*(16-lo) at H
    by_cases hh : D=42 <;> simp [lo,hh] at H hz' <;> omega
  obtain ⟨i,hi⟩ := hlo
  let wCap := if D = 42 then 8 else 9
  have hwCap (x : V) (hx : x ∈ A) : G.degree x - 2 ≤ wCap := by
    have hh : G.degree x ≤ 11 := hd x
    by_cases h : D = 42
    · obtain ⟨j,hj⟩ := Aroot x hx
      have := hed x (r j) hj
      have := droot j
      simp [wCap,h]
      omega
    · simp [wCap,h]
      omega
  have hall (x : V) (hx : x ∈ A) : G.Adj x (r i) := by
    obtain ⟨j,hj⟩ := Aroot x hx
    by_contra hnot
    have hji : i ≠ j := fun h => hnot (h.symm ▸ hj)
    have hdxj := hed x (r j) hj
    have hrj := dpair hji
    have hvx : G.degree x - 2 ≤ 39+lo-D := by omega
    have hsum := sum_le_sum (s := A.erase x) (f := fun y => G.degree y-2)
      (g := fun _ => wCap) (fun y hy => hwCap y (mem_erase.mp hy).2)
    simp [card_erase_of_mem hx,hA] at hsum
    have he := sum_erase_add A (fun y => G.degree y-2) hx
    change _ + (G.degree x - 2) = W at he
    have hW : W ≤ 3*wCap + (39+lo-D) := by omega
    by_cases h : D=42 <;> simp [wCap,lo,h] at hW hz' <;> omega
  let S := B.filter (fun y => G.Adj (r i) y)
  let P := B.filter (fun y => ¬G.Adj (r i) y)
  have hparts : S.card + P.card = B.card := card_filter_add_card_filter_not _
  have hZr (x : V) (hx : x ∈ Z) : G.Adj x (r i) := by
    have hset : rootNeighbors G r x = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_rootNeighbors,(mem_filter.mp hx).2]
      simp
    exact (rootSum_mem G r x i).mp (by rw [hset]; simp)
  have hAZ : Disjoint A Z := by
    apply Finset.disjoint_left.mpr
    intro x ha hz
    have h₀ := (mem_filter.mp ha).2
    have h₁ := (mem_filter.mp hz).2
    omega
  have hAS : Disjoint A S := by
    apply Finset.disjoint_left.mpr
    intro x ha hs
    have h₀ := (mem_filter.mp ha).2
    have h₁ := (mem_filter.mp (mem_filter.mp hs).1).2
    omega
  have hZS : Disjoint Z S := by
    apply Finset.disjoint_left.mpr
    intro x hz hs
    have h₀ := (mem_filter.mp hz).2
    have h₁ := (mem_filter.mp (mem_filter.mp hs).1).2
    omega
  have hseen : A.card + Z.card + S.card ≤ G.degree (r i) := by
    have hsub : (A ∪ Z) ∪ S ⊆ G.neighborFinset (r i) := by
      intro x hx
      apply (G.mem_neighborFinset (r i) x).mpr
      rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · exact (hall x hx).symm
        · exact (hZr x hx).symm
      · exact (mem_filter.mp hx).2
    have hdis : Disjoint (A ∪ Z) S := Finset.disjoint_union_left.mpr ⟨hAS,hZS⟩
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdis,card_union_of_disjoint hAZ,G.card_neighborFinset_eq_degree] at hle
    exact hle
  have hP : 12 ≤ P.card := by
    by_cases h : D=42 <;> simp [lo,h] at hi hz' <;> omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  have hsub : P ⊆ G.neighborFinset x := by
    intro y hy
    have hxy : G.Adj x y := singleton_double_complete G ht hsat r hcov i
      (fun z hz => hall z (mem_filter.mpr ⟨mem_univ _,hz⟩))
      (mem_filter.mp hx).2 (mem_filter.mp (mem_filter.mp hy).1).2
      (fun h => (mem_filter.mp hy).2 h.symm)
    exact (G.mem_neighborFinset x y).mpr hxy
  have H := card_le_card hsub
  rw [G.card_neighborFinset_eq_degree x] at H
  have := hd x
  omega

/-- A vertex of degree four yields the required cut if at most four vertices see exactly one
of its neighbors and every adjacent pair has degree sum at most nineteen. -/
theorem cut_of_degree_four_at_most_four_singletons (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hsat : ∀ x y, x ≠ y → ¬G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hd : ∀ x, G.degree x ≤ 11)
    (hed : ∀ x y, G.Adj x y → G.degree x + G.degree y ≤ 19)
    (v : V) (hv : G.degree v = 4)
    (hfew : (univ.filter (fun x => degreeOn G (G.neighborFinset v) x = 1)).card ≤ 4) :
    ∃ c, loss G c univ ≤ 50 := by
  by_cases hlo : (univ.filter (fun x => degreeOn G (G.neighborFinset v) x = 1)).card ≤ 3
  · exact cut_of_degree_four_few_singletons G ht hsat hd v hv hlo
  obtain ⟨r,hU,hir,hcov⟩ := four_roots G ht hsat v hv
  have he (x : V) : rootSum G r x = degreeOn G (G.neighborFinset v) x := by
    rw [← hU]
    exact (sum_over_roots r (w G x)).symm
  have hv4 : rootSum G r v = 4 := by
    rw [he]
    have hd : degreeOn G (G.neighborFinset v) v = G.degree v := by
      have hh : (G.neighborFinset v).filter (G.Adj v) = G.neighborFinset v := by
        ext x
        simp
      simpa [degreeOn,w] using congrArg card hh
    exact hd.trans hv
  exact cut_of_four_roots_exact_singletons G ht hsat r hir hcov hd hed
    (by rw [show (univ.filter (fun x => rootSum G r x = 1)) =
        univ.filter (fun x => degreeOn G (G.neighborFinset v) x = 1) from by simp only [he]]; omega)
    ⟨v,hv4⟩

end Erdos23FourProfiles


