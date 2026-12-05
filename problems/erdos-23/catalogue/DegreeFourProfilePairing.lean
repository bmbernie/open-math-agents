import DegreeFourSingletonCut

/-! Pair the four neighbors of a degree-four vertex to cut outside profiles. -/

namespace Erdos23Catalogue

open Finset N5Reduction PairingColors
open scoped Classical

namespace DegreeFourProfilePairing

noncomputable def profile (G : SimpleGraph V) (r : Fin 4 ↪ V) (x : V) : Finset (Fin 4) :=
  univ.filter fun j => G.Adj x (r j)

noncomputable def outside (G : SimpleGraph V) (v : V) : Finset V :=
  (insert v (G.neighborFinset v))ᶜ

private theorem profile_disjoint (G : SimpleGraph V) (tf : G.CliqueFree 3) (r : Fin 4 ↪ V)
    {x y : V} (e : G.Adj x y) : Disjoint (profile G r x) (profile G r y) := by
  rw [disjoint_left]
  intro j jx jy
  exact tf {r j, x, y} (SimpleGraph.is3Clique_triple_iff.mpr
    ⟨((mem_filter.mp jx).2).symm, ((mem_filter.mp jy).2).symm, e⟩)

private theorem profile_bound (G : SimpleGraph V) (r : Fin 4 ↪ V) (x : V) :
    (profile G r x).card ≤ 4 := by
  have h := card_le_card (subset_univ (profile G r x))
  simpa using h

private theorem color_star (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (v : V) (r : Fin 4 ↪ V) (roots : ∀ x, G.Adj v x ↔ ∃ j, r j = x)
    (paint : Fin 3 → Col) (center : ∀ i, paint i v = 0) (atRoot : ∀ i j, paint i (r j) = color i j) :
    let S := insert v (G.neighborFinset v)
    S.card = 5 ∧ mass G S = 8 ∧ (∑ i, loss G (paint i) S) = 12 := by
  let N := G.neighborFinset v
  have N_eq : N = univ.map r := by ext x; simpa [N] using roots x
  have fresh : v ∉ N := by simp [N]
  have cardN : N.card = 4 := by simp [N_eq]
  have none {a b : V} (ha : a ∈ N) (hb : b ∈ N) : ¬ G.Adj a b := by
    intro e
    exact tf {v, a, b} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset v a).mp ha, (G.mem_neighborFinset v b).mp hb, e⟩)
  have zeroMass : mass G N = 0 := by
    unfold mass total
    exact sum_eq_zero fun a ha => sum_eq_zero fun b hb => by simp [w, none ha hb]
  change (insert v N).card = 5 ∧ mass G (insert v N) = 8 ∧
    (∑ i, loss G (paint i) (insert v N)) = 12
  refine ⟨by simp [card_insert_of_notMem fresh, cardN], ?_, ?_⟩
  · have h := mass_erase G (insert v N) (mem_insert_self v N)
    rw [erase_insert fresh, zeroMass, degreeOn, sum_insert fresh] at h
    have within (x : V) (hx : x ∈ N) : w G v x = 1 := by simp [w, (G.mem_neighborFinset v x).mp hx]
    rw [sum_congr rfl within] at h
    simpa [w, cardN] using h
  · have two (i : Fin 3) : loss G (paint i) (insert v N) = 4 := by
      have h := decompose (mono G (paint i)) (fun a b => by
        simp [mono, w, G.adj_comm, eq_comm (a := paint i a)]) (fun a => by simp [mono, w])
        (insert v N) (mem_insert_self v N)
      have zeroLoss : loss G (paint i) N = 0 := by
        unfold loss total
        exact sum_eq_zero fun a ha => sum_eq_zero fun b hb => by simp [mono, w, none ha hb]
      change loss G (paint i) (insert v N) = loss G (paint i) ((insert v N).erase v) +
        2 * ∑ y ∈ (insert v N).erase v, mono G (paint i) v y at h
      rw [erase_insert fresh, zeroLoss, N_eq, sum_map] at h
      have point (j : Fin 4) : mono G (paint i) v (r j) = if color i j = 0 then 1 else 0 := by
        simp [mono, w, center, atRoot, (roots _).mpr ⟨j, rfl⟩, eq_comm]
      rw [sum_congr rfl fun j _ => point j, count_zero] at h
      simpa [N_eq] using h
    simp [two]

private theorem profile_sum_root (G : SimpleGraph V) (v : V) (r : Fin 4 ↪ V)
    (roots : ∀ x, G.Adj v x ↔ ∃ j, r j = x) (x : V) (hx : x ∈ outside G v) :
    (∑ z ∈ insert v (G.neighborFinset v), w G z x) = (profile G r x).card := by
  have N_eq : G.neighborFinset v = univ.map r := by ext z; simpa using roots z
  have visit : x ≠ v ∧ ¬ G.Adj v x := by simpa [outside] using hx
  have h := visit.2
  rw [sum_insert (by simp), show w G v x = 0 by simp [w, h], zero_add, N_eq, sum_map,
    profile, card_filter]
  apply sum_congr rfl
  intro i _
  simp [w, G.adj_comm]

private theorem profile_cut_root (G : SimpleGraph V) (v : V) (r : Fin 4 ↪ V)
    (roots : ∀ x, G.Adj v x ↔ ∃ j, r j = x) (paint : Fin 3 → Col)
    (atRoot : ∀ i j, paint i (r j) = color i j)
    (x : V) (hx : x ∈ outside G v) (label : Fin 4) (multi : Bool)
    (atOutside : ∀ i, paint i x = if multi then color i label else flip (color i label))
    (asSingle : multi = false → profile G r x = {label}) :
    (∑ i, ∑ z ∈ insert v (G.neighborFinset v), mono G (paint i) z x) =
      if multi then (profile G r x).card + (if label ∈ profile G r x then 2 else 0) else 0 := by
  have N_eq : G.neighborFinset v = univ.map r := by ext z; simpa using roots z
  have visit : x ≠ v ∧ ¬ G.Adj v x := by simpa [outside] using hx
  have h := visit.2
  have profileAdj (j : Fin 4) : G.Adj (r j) x ↔ j ∈ profile G r x := by
    simp [profile, G.adj_comm]
  have rootSum (i : Fin 3) :
      (∑ z ∈ insert v (G.neighborFinset v), mono G (paint i) z x) =
        ∑ j ∈ profile G r x, if color i j = paint i x then 1 else 0 := by
    rw [sum_insert (by simp), show mono G (paint i) v x = 0 by simp [mono, w, h],
      zero_add, N_eq, sum_map, profile, sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases hj : G.Adj (r j) x <;> simp [mono, w, G.adj_comm x (r j), hj, atRoot]
  simp_rw [rootSum]
  cases multi
  · rw [asSingle rfl]
    simp [atOutside, fun i => (flip_ne (color i label)).symm]
  · rw [sum_comm]
    have point (j : Fin 4) :
        (∑ i, if color i j = paint i x then (1 : ℕ) else 0) = if j = label then 3 else 1 := by
      by_cases eq : j = label
      · simp [atOutside, eq]
      · simpa [atOutside, eq] using paired j label eq
    simp_rw [point]
    have decomp (j : Fin 4) : (if j = label then (3 : ℕ) else 1) = 1 + if j = label then 2 else 0 := by
      split <;> rfl
    simp_rw [decomp, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, sum_ite_eq']
    simp

private noncomputable def labelCount (G : SimpleGraph V) (L : Finset V) (label : V → Fin 4)
    (x : V) (j : Fin 4) : ℕ :=
  (L.filter fun y => G.Adj x y ∧ label y = j).card

private theorem double_to_singletons (G : SimpleGraph V) (L : Finset V)
    (x : V) (label : V → Fin 4) (pref other : Fin 4) (different : pref ≠ other)
    (labels : ∀ y ∈ L, G.Adj x y → label y = pref ∨ label y = other)
    (better : labelCount G L label x other ≤ labelCount G L label x pref)
    (paint : Fin 3 → Col) (atDouble : ∀ i, paint i x = color i pref)
    (atSingleton : ∀ i y, y ∈ L → paint i y = flip (color i (label y))) :
    (∑ i, ∑ y ∈ L, mono G (paint i) x y) +
      (2 * labelCount G L label x pref - degreeOn G L x) ≤ degreeOn G L x := by
  let bonus (y : V) : ℕ := if G.Adj x y ∧ label y = pref then 1 else 0
  let debit (y : V) : ℕ := if G.Adj x y ∧ label y = other then 1 else 0
  have point (y : V) (hy : y ∈ L) :
      (∑ i, mono G (paint i) x y) + bonus y ≤ w G x y + debit y := by
    by_cases e : G.Adj x y
    · rcases labels y hy e with same | same
      · have z : (∑ i, mono G (paint i) x y) = 0 := by
          apply sum_eq_zero
          intro i _
          simp [mono, atDouble, atSingleton i y hy, same, (flip_ne (color i pref)).symm]
        simp [z, bonus, debit, e, w, same, different]
      · have t : (∑ i, mono G (paint i) x y) = 2 := by
          simpa [mono, w, e, atDouble, atSingleton _ y hy, same] using paired_flip pref other different
        simp [t, bonus, debit, e, w, same, different.symm]
    · simp [mono, w, e, bonus, debit]
  have bound := sum_le_sum (s := L) point
  rw [sum_add_distrib, sum_add_distrib,
    sum_comm (f := fun (y : V) (i : Fin 3) => mono G (paint i) x y)] at bound
  have bsum : (∑ y ∈ L, bonus y) = labelCount G L label x pref := by
    simp only [bonus, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, labelCount]
    rfl
  have dsum : (∑ y ∈ L, debit y) = labelCount G L label x other := by
    simp only [debit, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, labelCount]
    rfl
  rw [bsum, dsum] at bound
  have degree_eq : degreeOn G L x = labelCount G L label x pref + labelCount G L label x other := by
    rw [← bsum, ← dsum, ← sum_add_distrib, degreeOn]
    apply sum_congr rfl
    intro y hy
    by_cases e : G.Adj x y
    · rcases labels y hy e with same | same <;> simp [w, e, bonus, debit, same, different, different.symm]
    · simp [w, e, bonus, debit]
  change (∑ i, ∑ y ∈ L, mono G (paint i) x y) + labelCount G L label x pref ≤
    degreeOn G L x + labelCount G L label x other at bound
  omega

private noncomputable def onlyLabel (G : SimpleGraph V) (r : Fin 4 ↪ V) (x : V) : Fin 4 :=
  if h : (profile G r x).Nonempty then Classical.choose h else 0

private theorem onlyLabel_profile (G : SimpleGraph V) (r : Fin 4 ↪ V) (x : V)
    (one : (profile G r x).card = 1) : profile G r x = {onlyLabel G r x} := by
  have nonempty : (profile G r x).Nonempty := card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := card_eq_one.mp one
  have root : onlyLabel G r x ∈ profile G r x := by
    simpa only [onlyLabel, dif_pos nonempty] using Classical.choose_spec nonempty
  rw [ha, mem_singleton] at root
  rw [ha, root]

private noncomputable def preferredLabel (G : SimpleGraph V) (r : Fin 4 ↪ V)
    (L : Finset V) (x : V) : Fin 4 :=
  if h : (profile G r x)ᶜ.Nonempty then
    Classical.choose (exists_max_image (profile G r x)ᶜ (labelCount G L (onlyLabel G r) x) h)
  else 0

private theorem preferredLabel_spec (G : SimpleGraph V) (r : Fin 4 ↪ V)
    (L : Finset V) (x : V) (nonempty : (profile G r x)ᶜ.Nonempty) :
    preferredLabel G r L x ∈ (profile G r x)ᶜ ∧ ∀ j ∈ (profile G r x)ᶜ,
      labelCount G L (onlyLabel G r) x j ≤ labelCount G L (onlyLabel G r) x (preferredLabel G r L x) := by
  simpa only [preferredLabel, dif_pos nonempty] using
    Classical.choose_spec (exists_max_image (profile G r x)ᶜ (labelCount G L (onlyLabel G r) x) nonempty)

private theorem split_mass (a : V → V → ℕ) (symm : ∀ x y, a x y = a y x)
    (L M : Finset V) (disjoint : Disjoint L M) :
    total a (L ∪ M) = total a L + 2 * (∑ x ∈ M, ∑ y ∈ L, a x y) + total a M := by
  unfold total
  rw [sum_union disjoint]
  simp_rw [sum_union disjoint, sum_add_distrib]
  have cross : (∑ x ∈ L, ∑ y ∈ M, a x y) = ∑ y ∈ M, ∑ x ∈ L, a y x := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => symm x y
  rw [cross]
  ring

private theorem total_cut_sum (G : SimpleGraph V) (paint : Fin 3 → Col) (U : Finset V) :
    (∑ i, loss G (paint i) U) = ∑ x ∈ U, ∑ y ∈ U, ∑ i, mono G (paint i) x y := by
  simp only [loss, total]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]

private theorem double_complement (G : SimpleGraph V) (r : Fin 4 ↪ V) (L : Finset V)
    (x : V) (two : (profile G r x).card = 2) :
    let pref := preferredLabel G r L x
    ∃ other, pref ≠ other ∧ (profile G r x)ᶜ = {pref, other} ∧
      labelCount G L (onlyLabel G r) x other ≤ labelCount G L (onlyLabel G r) x pref := by
  have count : (profile G r x)ᶜ.card = 2 := by simp [card_compl, two]
  obtain ⟨a, b, different, pair⟩ := card_eq_two.mp count
  let pref := preferredLabel G r L x
  have pref_spec := preferredLabel_spec G r L x (card_pos.mp (by omega))
  have h : pref = a ∨ pref = b := by simpa [pref, pair] using pref_spec.1
  change ∃ other, pref ≠ other ∧ (profile G r x)ᶜ = {pref, other} ∧
    labelCount G L (onlyLabel G r) x other ≤ labelCount G L (onlyLabel G r) x pref
  rcases h with eq | eq
  · refine ⟨b, by simpa [eq] using different, by simpa [eq] using pair, ?_⟩
    exact pref_spec.2 b (by simp [pair])
  · refine ⟨a, by simpa [eq] using different.symm, by simpa [eq, Finset.pair_comm] using pair, ?_⟩
    exact pref_spec.2 a (by simp [pair])

private theorem triple_complement (G : SimpleGraph V) (r : Fin 4 ↪ V) (L : Finset V)
    (x : V) (three : (profile G r x).card = 3) :
    (profile G r x)ᶜ = {preferredLabel G r L x} := by
  have count : (profile G r x)ᶜ.card = 1 := by simp [card_compl, three]
  obtain ⟨a, ha⟩ := card_eq_one.mp count
  have pref := (preferredLabel_spec G r L x (card_pos.mp (by omega))).1
  rw [ha, mem_singleton] at pref
  rw [ha, pref]

private theorem profile_pair_bound (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (r : Fin 4 ↪ V) {x y : V} (edge : G.Adj x y) :
    (profile G r x).card + (profile G r y).card ≤ 4 := by
  have h := card_le_card (subset_univ (profile G r x ∪ profile G r y))
  simpa [card_union_of_disjoint (profile_disjoint G tf r edge)] using h

private theorem sum_profile_indicators (G : SimpleGraph V) (r : Fin 4 ↪ V) (U : Finset V)
    (positive : ∀ x ∈ U, 0 < (profile G r x).card) :
    ((U.filter fun x => (profile G r x).card = 1).card +
      (U.filter fun x => (profile G r x).card = 2).card +
      (U.filter fun x => (profile G r x).card = 3).card +
      (U.filter fun x => (profile G r x).card = 4).card) = U.card := by
  simp only [card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, card_eq_sum_ones]
  apply sum_congr rfl
  intro x hx
  have p := positive x hx
  have q := profile_bound G r x
  split_ifs <;> omega

noncomputable def profileCuts (G : SimpleGraph V) (v : V) (r : Fin 4 ↪ V)
    (L : Finset V) (i : Fin 3) (x : V) : Fin 2 :=
  if x = v then 0 else if h : ∃ j, r j = x then color i (Classical.choose h)
  else if (profile G r x).card = 1 then flip (color i (onlyLabel G r x))
  else color i (preferredLabel G r L x)

private theorem profileCuts_atRoot (G : SimpleGraph V) (v : V) (r : Fin 4 ↪ V)
    (roots : ∀ x, G.Adj v x ↔ ∃ j, r j = x) (L : Finset V) (i : Fin 3) (j : Fin 4) :
    profileCuts G v r L i (r j) = color i j := by
  have e := (roots _).mpr ⟨j, rfl⟩
  simp [profileCuts, e.ne.symm]

private theorem profileCuts_atOutside (G : SimpleGraph V) (v : V) (r : Fin 4 ↪ V)
    (roots : ∀ x, G.Adj v x ↔ ∃ j, r j = x) (L : Finset V) (i : Fin 3)
    (x : V) (hx : x ∈ outside G v) :
    profileCuts G v r L i x = if (profile G r x).card = 1 then flip (color i (onlyLabel G r x))
      else color i (preferredLabel G r L x) := by
  have ho : x ≠ v ∧ ¬ G.Adj v x := by simpa [outside] using hx
  simp [profileCuts, ho.1, mt (roots x).mpr ho.2]

/-- The gain for an exterior vertex is the imbalance between its two allowed
singleton classes for a double, or its excess singleton degree for a triple. -/
noncomputable def pairingCredit (G : SimpleGraph V) (r : Fin 4 ↪ V) (L : Finset V) (x : V) : ℕ :=
  if (profile G r x).card = 2 then
    2 * labelCount G L (onlyLabel G r) x (preferredLabel G r L x) - degreeOn G L x
  else if (profile G r x).card = 3 then degreeOn G L x - 1 else 0

/-- Pairing the four star neighbors incurs one additional unit for each
double profile and three for each quadruple profile, with any further saving
from the singleton neighbors of doubles and triples. -/
theorem cut_of_profile_budget_with_credit (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (v : V) (r : Fin 4 ↪ V) (roots : ∀ x, G.Adj v x ↔ ∃ j, r j = x)
    (saturated : ∀ x, x ≠ v → ¬ G.Adj v x → ∃ z, G.Adj v z ∧ G.Adj x z)
    (minimum : ∀ x, 4 ≤ G.degree x)
    (budget : G.edgeFinset.card +
      ((outside G v).filter fun x => (profile G r x).card = 2).card +
      3 * ((outside G v).filter fun x => (profile G r x).card = 4).card ≤ 95 +
        (∑ x ∈ (outside G v).filter (fun x => (profile G r x).card ≠ 1),
          pairingCredit G r ((outside G v).filter fun y => (profile G r y).card = 1) x)) :
    ∃ c : Col, loss G c univ ≤ 50 := by
  let S := insert v (G.neighborFinset v)
  let U := outside G v
  let L := U.filter fun x => (profile G r x).card = 1
  let M := U.filter fun x => (profile G r x).card ≠ 1
  let T := U.filter fun x => (profile G r x).card = 3
  let D := U.filter fun x => (profile G r x).card = 2
  let F := U.filter fun x => (profile G r x).card = 4
  let paint := profileCuts G v r L
  have symm (i : Fin 3) (x y : V) : mono G (paint i) x y = mono G (paint i) y x := by
    simp [mono, w, G.adj_comm, eq_comm (a := paint i x)]
  have partition : L ∪ M = U := by
    ext x
    by_cases h : (profile G r x).card = 1 <;> simp [L, M, h]
  have disjoint : Disjoint L M := by
    rw [disjoint_left]
    intro x hx hm
    exact (mem_filter.mp hm).2 (mem_filter.mp hx).2
  have positive (x : V) (hx : x ∈ U) : 0 < (profile G r x).card := by
    have outside : x ≠ v ∧ ¬ G.Adj v x := by simpa [U, DegreeFourProfilePairing.outside] using hx
    obtain ⟨z, hv, hx'⟩ := saturated x outside.1 outside.2
    obtain ⟨j, rfl⟩ := (roots z).mp hv
    exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hx'⟩⟩
  have twoPlus (x : V) (hx : x ∈ M) : 2 ≤ (profile G r x).card := by
    have h := positive x (mem_filter.mp hx).1
    have h' := (mem_filter.mp hx).2
    omega
  have ateL (i : Fin 3) (x : V) (hx : x ∈ L) :
      paint i x = flip (color i (onlyLabel G r x)) := by
    simpa [paint, (mem_filter.mp hx).2] using
      profileCuts_atOutside G v r roots L i x (mem_filter.mp hx).1
  have ateM (i : Fin 3) (x : V) (hx : x ∈ M) :
      paint i x = color i (preferredLabel G r L x) := by
    simpa [paint, (mem_filter.mp hx).2] using
      profileCuts_atOutside G v r roots L i x (mem_filter.mp hx).1
  have only (x : V) (hx : x ∈ L) : profile G r x = {onlyLabel G r x} :=
    onlyLabel_profile G r x (mem_filter.mp hx).2
  have pref (x : V) (small : (profile G r x).card < 4) :
      preferredLabel G r L x ∈ (profile G r x)ᶜ := by
    have positive : 0 < (profile G r x)ᶜ.card := by simp [card_compl]; omega
    exact (preferredLabel_spec G r L x (card_pos.mp positive)).1
  have degreeL_of_three (x : V) (hx : x ∈ U) (three : (profile G r x).card = 3) :
      1 ≤ degreeOn G L x := by
    have e (y : V) (hy : y ∈ U) (edge : G.Adj x y) : y ∈ L := by
      have summed := profile_pair_bound G tf r edge
      have py := positive y hy
      exact mem_filter.mpr ⟨hy, by omega⟩
    have coincide : degreeOn G L x = degreeOn G U x := by
      unfold degreeOn
      apply sum_subset (filter_subset _ _)
      intro y hy hn
      have no : ¬ G.Adj x y := fun edge => hn (e y hy edge)
      simp [w, no]
    have cross := profile_sum_root G v r roots x hx
    have star_deg : degreeOn G S x = 3 := by
      unfold degreeOn
      simp_rw [show ∀ z, w G x z = w G z x from fun z => by simp [w, G.adj_comm]]
      exact cross.trans three
    have full : S ∪ U = univ := union_compl S
    have apart : Disjoint S U := disjoint_compl_right
    have parts : G.degree x = degreeOn G S x + degreeOn G U x := by
      rw [← degreeOn_univ, ← full, degreeOn, sum_union apart]
      rfl
    have bound := minimum x
    rw [coincide]
    omega
  have cross (x : V) (hx : x ∈ M) :
      (∑ i, ∑ y ∈ L, mono G (paint i) x y) +
        ((if (profile G r x).card = 3 then 1 else 0) + pairingCredit G r L x) ≤
        degreeOn G L x := by
    have hsize := twoPlus x hx
    have bound := profile_bound G r x
    have h : (profile G r x).card = 2 ∨ (profile G r x).card = 3 ∨ (profile G r x).card = 4 := by omega
    rcases h with two | three | four
    · obtain ⟨other, different, pair, better⟩ := double_complement G r L x two
      have labels (y : V) (hy : y ∈ L) (e : G.Adj x y) :
          onlyLabel G r y = preferredLabel G r L x ∨ onlyLabel G r y = other := by
        have hn : onlyLabel G r y ∉ profile G r x := by
          intro bad
          exact (disjoint_left.mp (profile_disjoint G tf r e)) bad (by simp [only y hy])
        have hmem := mem_compl.mpr hn
        rwa [pair, mem_insert, mem_singleton] at hmem
      simpa [pairingCredit, two] using double_to_singletons G L x (onlyLabel G r) (preferredLabel G r L x)
        other different labels better paint (fun i => ateM i x hx) ateL
    · have zero (i : Fin 3) (y : V) (hy : y ∈ L) : mono G (paint i) x y = 0 := by
        by_cases e : G.Adj x y
        · have hn : onlyLabel G r y ∉ profile G r x := by
            intro bad
            exact (disjoint_left.mp (profile_disjoint G tf r e)) bad (by simp [only y hy])
          have hl := mem_compl.mpr hn
          rw [triple_complement G r L x three, mem_singleton] at hl
          simp [mono, ateM i x hx, ateL i y hy, hl, (flip_ne _).symm]
        · simp [mono, w, e]
      simp only [pairingCredit, three, show (3 : ℕ) ≠ 2 by decide, if_true, if_false,
        sum_eq_zero (fun i _ => sum_eq_zero fun y hy => zero i y hy), zero_add]
      have h := degreeL_of_three x (mem_filter.mp hx).1 three
      omega
    · have zero (i : Fin 3) (y : V) (hy : y ∈ L) : mono G (paint i) x y = 0 := by
        have h : ¬ G.Adj x y := fun e => by
          have bound := profile_pair_bound G tf r e
          rw [four, (mem_filter.mp hy).2] at bound
          omega
        simp [mono, w, h]
      simp [pairingCredit, four, sum_eq_zero (fun i _ => sum_eq_zero fun y hy => zero i y hy)]
  have cutL : (∑ i, loss G (paint i) L) = mass G L := by
    rw [total_cut_sum]
    unfold mass total
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    by_cases e : G.Adj x y
    · have nd : onlyLabel G r x ≠ onlyLabel G r y := by
        intro eq
        exact (disjoint_left.mp (profile_disjoint G tf r e))
          (show onlyLabel G r x ∈ profile G r x from by simp [only x hx])
          (show onlyLabel G r x ∈ profile G r y from by simp [only y hy, eq])
      simpa [mono, w, e, ateL _ x hx, ateL _ y hy, flip_injective.eq_iff] using
        paired (onlyLabel G r x) (onlyLabel G r y) nd
    · simp [mono, w, e]
  have cutM : (∑ i, loss G (paint i) M) = mass G M := by
    rw [total_cut_sum]
    unfold mass total
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    by_cases e : G.Adj x y
    · have dis := profile_disjoint G tf r e
      have hs := profile_pair_bound G tf r e
      have bx := twoPlus x hx
      have by' := twoPlus y hy
      have union : profile G r x ∪ profile G r y = univ := by
        apply eq_of_subset_of_card_le (subset_univ _)
        rw [card_univ, Fintype.card_fin, card_union_of_disjoint dis]
        omega
      have nd : preferredLabel G r L x ≠ preferredLabel G r L y := by
        intro eq
        have hx' := mem_compl.mp (pref x (by omega))
        have hy' := mem_compl.mp (pref y (by omega))
        have h : preferredLabel G r L x ∈ profile G r x ∪ profile G r y := by rw [union]; simp
        rcases mem_union.mp h with h | h
        · exact hx' h
        · exact hy' (eq ▸ h)
      simpa [mono, w, e, ateM _ x hx, ateM _ y hy] using
        paired (preferredLabel G r L x) (preferredLabel G r L y) nd
    · simp [mono, w, e]
  have exterior : (∑ i, loss G (paint i) U) + 2 * T.card +
      2 * (∑ x ∈ M, pairingCredit G r L x) ≤ mass G U := by
    have fsplit (i : Fin 3) : loss G (paint i) U =
        loss G (paint i) L + 2 * (∑ x ∈ M, ∑ y ∈ L, mono G (paint i) x y) +
          loss G (paint i) M := by
      rw [← partition]
      exact split_mass _ (symm i) L M disjoint
    have wsplit : mass G U = mass G L + 2 * (∑ x ∈ M, degreeOn G L x) + mass G M := by
      rw [← partition]
      exact split_mass _ (fun x y => by simp [w, G.adj_comm]) L M disjoint
    have h := sum_le_sum (s := M) cross
    have tEq : (M.filter fun x => (profile G r x).card = 3) = T := by
      ext x
      simp only [M, T, mem_filter]
      constructor
      · rintro ⟨⟨a, _⟩, b⟩
        exact ⟨a, b⟩
      · rintro ⟨a, b⟩
        exact ⟨⟨a, by simp [b]⟩, b⟩
    rw [sum_add_distrib, sum_add_distrib, sum_comm (s := M), ← sum_filter, sum_const,
      nsmul_eq_mul, mul_one, tEq] at h
    change (∑ i, ∑ x ∈ M, ∑ y ∈ L, mono G (paint i) x y) +
      (T.card + ∑ x ∈ M, pairingCredit G r L x) ≤
      ∑ x ∈ M, degreeOn G L x at h
    simp_rw [fsplit, sum_add_distrib, ← mul_sum, cutL, cutM, wsplit]
    omega
  have atRoot (i : Fin 3) (j : Fin 4) : paint i (r j) = color i j := profileCuts_atRoot G v r roots L i j
  have star := color_star G tf v r roots paint (fun i => by simp [paint, profileCuts]) atRoot
  change S.card = 5 ∧ mass G S = 8 ∧ (∑ i, loss G (paint i) S) = 12 at star
  have cardU : U.card = 20 := by
    rw [show U = Sᶜ from rfl, card_compl, star.1, Fintype.card_fin]
  have partitionCard : L.card + D.card + T.card + F.card = 20 := by
    exact (sum_profile_indicators G r U positive).trans cardU
  have rootBound (x : V) (hx : x ∈ U) :
      (∑ i, ∑ z ∈ S, mono G (paint i) z x) + (if (profile G r x).card = 1 then 1 else 0) ≤
        (∑ z ∈ S, w G z x) + 2 * (if (profile G r x).card = 4 then 1 else 0) := by
    have rm := profile_sum_root G v r roots x hx
    by_cases one : (profile G r x).card = 1
    · have q := profile_cut_root G v r roots paint atRoot x hx (onlyLabel G r x) false
        (fun i => by simpa using ateL i x (mem_filter.mpr ⟨hx, one⟩))
        (fun _ => onlyLabel_profile G r x one)
      rw [q, rm, one]
      simp
    · have mx : x ∈ M := mem_filter.mpr ⟨hx, one⟩
      have q := profile_cut_root G v r roots paint atRoot x hx (preferredLabel G r L x) true
        (fun i => by simpa using ateM i x mx) (by simp)
      rw [q, rm]
      by_cases four : (profile G r x).card = 4
      · simp [four]
        split <;> omega
      · have bd := profile_bound G r x
        have absent := mem_compl.mp (pref x (by omega))
        simp [four, one, absent]
  have outerRoot := sum_le_sum (s := U) rootBound
  rw [sum_add_distrib, sum_add_distrib, sum_comm (s := U), ← sum_filter, sum_const, nsmul_eq_mul,
    mul_one, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at outerRoot
  change (∑ i, ∑ x ∈ U, ∑ z ∈ S, mono G (paint i) z x) + L.card ≤
    (∑ x ∈ U, ∑ z ∈ S, w G z x) + 2 * F.card at outerRoot
  have rootUnion : S ∪ U = univ := union_compl S
  have rootDisjoint : Disjoint S U := disjoint_compl_right
  have msplit : 2 * G.edgeFinset.card = 8 + 2 * (∑ x ∈ U, ∑ z ∈ S, w G z x) + mass G U := by
    have eq := split_mass (w G) (fun x y => by simp [w, G.adj_comm]) S U rootDisjoint
    change mass G (S ∪ U) = mass G S + 2 * (∑ x ∈ U, ∑ z ∈ S, w G x z) + mass G U at eq
    rw [rootUnion, mass_univ, star.2.1] at eq
    have flip : (∑ x ∈ U, ∑ z ∈ S, w G x z) = ∑ x ∈ U, ∑ z ∈ S, w G z x := by
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro z _
      simp [w, G.adj_comm]
    rwa [flip] at eq
  have fullLoss : (∑ i, loss G (paint i) univ) =
      12 + 2 * (∑ i, ∑ x ∈ U, ∑ z ∈ S, mono G (paint i) z x) + ∑ i, loss G (paint i) U := by
    have split (i : Fin 3) : loss G (paint i) univ =
        loss G (paint i) S + 2 * (∑ x ∈ U, ∑ z ∈ S, mono G (paint i) x z) + loss G (paint i) U := by
      rw [← rootUnion]
      exact split_mass _ (symm i) S U rootDisjoint
    have flip (i : Fin 3) : (∑ x ∈ U, ∑ z ∈ S, mono G (paint i) x z) =
        ∑ x ∈ U, ∑ z ∈ S, mono G (paint i) z x :=
      sum_congr rfl fun x _ => sum_congr rfl fun z _ => symm i x z
    simp_rw [split, flip, sum_add_distrib, ← mul_sum, star.2.2]
  change G.edgeFinset.card + D.card + 3 * F.card ≤
    95 + (∑ x ∈ M, pairingCredit G r L x) at budget
  by_contra! bad
  have each (i : Fin 3) : 52 ≤ loss G (paint i) univ := by
    have h := bad (paint i)
    obtain ⟨q, even⟩ := loss_even G (paint i) univ
    omega
  have lower := sum_le_sum (s := (univ : Finset (Fin 3))) (fun i _ => each i)
  simp at lower
  omega

/-- The pairing bound with only the minimum degree of the triples. -/
theorem cut_of_profile_budget (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (v : V) (r : Fin 4 ↪ V) (roots : ∀ x, G.Adj v x ↔ ∃ j, r j = x)
    (saturated : ∀ x, x ≠ v → ¬ G.Adj v x → ∃ z, G.Adj v z ∧ G.Adj x z)
    (minimum : ∀ x, 4 ≤ G.degree x)
    (budget : G.edgeFinset.card +
      ((outside G v).filter fun x => (profile G r x).card = 2).card +
      3 * ((outside G v).filter fun x => (profile G r x).card = 4).card ≤ 95) :
    ∃ c : Col, loss G c univ ≤ 50 := by
  apply cut_of_profile_budget_with_credit G tf v r roots saturated minimum
  exact budget.trans (Nat.le_add_right 95 _)

/-- A convenient incidence bound for the pairing argument. The sum of the
four full degrees is four more than the number of edges into the exterior. -/
theorem cut_of_degree_four_degree_mass_budget (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (v : V) (degreeFour : G.degree v = 4)
    (saturated : ∀ x, x ≠ v → ¬ G.Adj v x → ∃ z, G.Adj v z ∧ G.Adj x z)
    (minimum : ∀ x, 4 ≤ G.degree x)
    (budget : G.edgeFinset.card + (∑ x ∈ G.neighborFinset v, G.degree x) ≤ 119) :
    ∃ c : Col, loss G c univ ≤ 50 := by
  let N := G.neighborFinset v
  let S := insert v N
  let U := outside G v
  have notNeighbor : v ∉ N := by simp [N]
  have cardN : N.card = 4 := (G.card_neighborFinset_eq_degree v).trans degreeFour
  let e : N ≃ Fin 4 := Finset.equivFinOfCardEq cardN
  let r : Fin 4 ↪ V := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have roots (x : V) : G.Adj v x ↔ ∃ i, r i = x := by
    constructor
    · intro h
      refine ⟨e ⟨x, (G.mem_neighborFinset v x).mpr h⟩, ?_⟩
      simp [r]
    · rintro ⟨i, rfl⟩
      exact (G.mem_neighborFinset v _).mp (e.symm i).2
  have N_eq : N = univ.map r := by ext x; simpa [N] using roots x
  apply cut_of_profile_budget G tf v r roots saturated minimum
  have cardS : S.card = 5 := by simp [S, card_insert_of_notMem notNeighbor, cardN]
  have cardU : U.card = 20 := by
    rw [show U = Sᶜ from rfl, card_compl, cardS, Fintype.card_fin]
  have total : (∑ x ∈ N, G.degree x) = ∑ x, (profile G r x).card := by
    simp_rw [← degreeOn_univ, degreeOn]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [N_eq, sum_map, profile, card_filter]
    apply sum_congr rfl
    intro j _
    simp [w, G.adj_comm]
  have root (j : Fin 4) : G.Adj v (r j) := (roots _).mpr ⟨j, rfl⟩
  have pivot : (profile G r v).card = 4 := by simp [profile, root]
  have single (x : V) (hx : x ∈ N) : (profile G r x).card = 0 := by
    rw [profile, card_eq_zero, filter_eq_empty_iff]
    intro i _ e
    exact tf {v, x, r i} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset v x).mp hx, root i, e⟩)
  have split : (∑ x, (profile G r x).card) = 4 + ∑ x ∈ U, (profile G r x).card := by
    rw [← show S ∪ U = univ from union_compl S, sum_union disjoint_compl_right,
      show S = insert v N from rfl, sum_insert notNeighbor, pivot, sum_eq_zero single, add_zero]
  have point (x : V) (hx : x ∈ U) :
      (if (profile G r x).card = 2 then 1 else 0) +
        3 * (if (profile G r x).card = 4 then 1 else 0) + 1 ≤ (profile G r x).card := by
    have outside : x ≠ v ∧ ¬ G.Adj v x := by simpa [U, DegreeFourProfilePairing.outside] using hx
    obtain ⟨z, hv, hx'⟩ := saturated x outside.1 outside.2
    obtain ⟨j, rfl⟩ := (roots z).mp hv
    have positive : 0 < (profile G r x).card := card_pos.mpr ⟨j, by simp [profile, hx']⟩
    split_ifs <;> omega
  have sum := sum_le_sum (s := U) point
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← mul_sum, ← sum_filter] at sum
  simp only [sum_const, nsmul_eq_mul, mul_one, cardU] at sum
  change ({x ∈ U | (profile G r x).card = 2}).card +
    3 * ({x ∈ U | (profile G r x).card = 4}).card + 20 ≤
    (∑ x ∈ U, (profile G r x).card) at sum
  rw [split] at total
  change G.edgeFinset.card + (∑ x ∈ N, G.degree x) ≤ 119 at budget
  rw [total] at budget
  change G.edgeFinset.card +
    ({x ∈ U | (profile G r x).card = 2}).card +
    3 * ({x ∈ U | (profile G r x).card = 4}).card ≤ 95
  omega

end DegreeFourProfilePairing
end Erdos23Catalogue
