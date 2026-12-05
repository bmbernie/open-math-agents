import FiniteRootedCuts
import FiniteTemplateCuts
import Mathlib.Combinatorics.SimpleGraph.Clique
import DegreeFourStarReplay

/-! Cut the degree-four star when every nonneighbor has a singleton profile. -/

namespace Erdos23Catalogue

open Finset N5Reduction
open scoped Classical

private def paint (i : Fin 3) (j : Fin 4) : Fin 2 :=
  if j = 0 ∨ j.val = i.val + 1 then 0 else 1

private def opposite (j : Fin 2) : Fin 2 := if j = 0 then 1 else 0

private theorem opposite_ne (j : Fin 2) : opposite j ≠ j := by
  revert j
  decide +kernel

private theorem opposite_injective : Function.Injective opposite := by
  change ∀ a b, opposite a = opposite b → a = b
  decide +kernel

private theorem zero_count (i : Fin 3) : (∑ j : Fin 4, if paint i j = 0 then (1 : ℕ) else 0) = 2 := by
  revert i
  decide +kernel

private theorem paired_once (a b : Fin 4) (hne : a ≠ b) :
    (∑ i : Fin 3, if paint i a = paint i b then (1 : ℕ) else 0) = 1 := by
  revert a b
  decide +kernel

private theorem split_total (S : Finset V) (a : V → V → ℕ) (symm : ∀ i j, a i j = a j i) :
    total a univ = total a S + 2 * (∑ x ∈ Sᶜ, ∑ y ∈ S, a y x) + total a Sᶜ := by
  have symmInt (i j : V) : (a i j : ℤ) = a j i := by rw [symm i j]
  exact_mod_cast Erdos23Finite.sum_split S (fun i j => (a i j : ℤ)) symmInt

/-- With exactly one neighbor in a degree-four star for each nonneighbor of
its center, the three pairings prescribe the colors of every outside vertex. -/
private noncomputable def starPaint (v : V) (r : Fin 4 ↪ V)
    (profile : V → Fin 4) (i : Fin 3) (x : V) : Fin 2 :=
  if x = v then 0 else if h : ∃ j, r j = x then paint i (Classical.choose h)
  else opposite (paint i (profile x))

private theorem singleton_cut_sum (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (v : V) (r : Fin 4 ↪ V)
    (rootAdj : ∀ x, G.Adj v x ↔ ∃ i, r i = x) (profile : V → Fin 4)
    (singleton : ∀ x, x ≠ v → ¬ G.Adj v x → ∀ i, G.Adj x (r i) ↔ i = profile x) :
    (∑ i, loss G (starPaint v r profile i) univ) + 36 = 2 * G.edgeFinset.card := by
  let N := G.neighborFinset v
  let S := insert v N
  let U := Sᶜ
  have hN : N = univ.map r := by
    ext x
    simpa [N] using rootAdj x
  have outside {x : V} (hx : x ∈ U) : x ≠ v ∧ ¬ G.Adj v x := by
    simpa [U, S, N] using hx
  have centerNotIn : v ∉ N := by simp [N]
  have nSize : N.card = 4 := by simp [hN]
  have uSize : U.card = 20 := by
    rw [show U = Sᶜ by rfl, Finset.card_compl]
    simp [S, card_insert_of_notMem centerNotIn, nSize]
  have independent {x y : V} (hx : x ∈ N) (hy : y ∈ N) : ¬ G.Adj x y := by
    intro e
    exact tf {v, x, y} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset v x).mp hx, (G.mem_neighborFinset v y).mp hy, e⟩)
  let color := starPaint v r profile
  have color_center (i : Fin 3) : color i v = 0 := by simp [color, starPaint]
  have color_root (i : Fin 3) (j : Fin 4) : color i (r j) = paint i j := by
    have adj := (rootAdj (r j)).mpr ⟨j, rfl⟩
    simp [color, starPaint, adj.ne.symm]
  have color_outer (i : Fin 3) {x : V} (hx : x ∈ U) : color i x = opposite (paint i (profile x)) := by
    have ⟨hne, hn⟩ := outside hx
    simp [color, starPaint, hne, mt (rootAdj x).mpr hn]
  have cross (x : V) (hx : x ∈ U) : (∑ y ∈ S, w G y x) = 1 := by
    obtain ⟨hne, hn⟩ := outside hx
    rw [show S = insert v N by rfl, sum_insert centerNotIn, hN, sum_map]
    have identify (i : Fin 4) : w G (r i) x = if i = profile x then 1 else 0 := by
      simp [w, G.adj_comm (r i) x, singleton x hne hn i]
    simp_rw [identify]
    simp [w, hn]
  have crossCut (i : Fin 3) (x : V) (hx : x ∈ U) : (∑ y ∈ S, mono G (color i) y x) = 0 := by
    obtain ⟨hne, hn⟩ := outside hx
    rw [show S = insert v N by rfl, sum_insert centerNotIn, hN, sum_map]
    have crossPoint (j : Fin 4) : mono G (color i) (r j) x = 0 := by
      by_cases ad : G.Adj (r j) x
      · have eq := (singleton x hne hn j).mp ad.symm
        subst j
        have ne := (opposite_ne (paint i (profile x))).symm
        simp [mono, color_root, color_outer i hx, ne]
      · simp [mono, w, ad]
    simp_rw [crossPoint]
    simp [mono, w, hn]
  have sMass : mass G S = 8 := by
    have zero : mass G N = 0 := by
      unfold mass total
      exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => by simp [w, independent hx hy]
    have sumNeighbors : (∑ x ∈ N, w G v x) = 4 := by
      calc
        _ = ∑ x ∈ N, (1 : ℕ) := sum_congr rfl fun x hx => by
          simp [w, (G.mem_neighborFinset v x).mp hx]
        _ = _ := by simp [nSize]
    have degree : degreeOn G (insert v N) v = 4 := by
      rw [degreeOn, sum_insert centerNotIn, sumNeighbors]
      simp [w]
    have split := mass_erase G (insert v N) (mem_insert_self v N)
    rwa [erase_insert centerNotIn, zero, degree] at split
  have sLoss (i : Fin 3) : loss G (color i) S = 4 := by
    have symm (x y : V) : mono G (color i) x y = mono G (color i) y x := by
      simp [mono, w, G.adj_comm, eq_comm (a := color i x)]
    have diag (x : V) : mono G (color i) x x = 0 := by simp [mono, w]
    have split := decompose (mono G (color i)) symm diag (insert v N) (mem_insert_self v N)
    change loss G (color i) S = loss G (color i) ((insert v N).erase v) +
      2 * (∑ y ∈ (insert v N).erase v, mono G (color i) v y) at split
    have zero : loss G (color i) N = 0 := by
      unfold loss total
      exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => by simp [mono, w, independent hx hy]
    have two : (∑ y ∈ N, mono G (color i) v y) = 2 := by
      rw [hN, sum_map]
      have same (j : Fin 4) : mono G (color i) v (r j) = if paint i j = 0 then 1 else 0 := by
        by_cases h : paint i j = 0
        · simp [mono, w, color_center, color_root, (rootAdj (r j)).mpr ⟨j, rfl⟩, h]
        · simp [mono, color_center, color_root, h, Ne.symm h]
      simp_rw [same]
      exact zero_count i
    rwa [erase_insert centerNotIn, zero, two] at split
  have uMass : 2 * G.edgeFinset.card = 48 + mass G U := by
    have crossSum : (∑ x ∈ U, ∑ y ∈ S, w G y x) = 20 := by
      calc
        _ = ∑ x ∈ U, (1 : ℕ) := sum_congr rfl cross
        _ = _ := by simp [uSize]
    have h := split_total S (w G) (fun x y => by simp [w, G.adj_comm])
    change mass G univ = mass G S + 2 * (∑ x ∈ U, ∑ y ∈ S, w G y x) + mass G U at h
    simpa [mass_univ, sMass, crossSum] using h
  have loss_split (i : Fin 3) : loss G (color i) univ = 4 + loss G (color i) U := by
    have crossSum : (∑ x ∈ U, ∑ y ∈ S, mono G (color i) y x) = 0 :=
      sum_eq_zero fun x hx => crossCut i x hx
    have symm (x y : V) : mono G (color i) x y = mono G (color i) y x := by
      simp [mono, w, G.adj_comm, eq_comm (a := color i x)]
    have h := split_total S (mono G (color i)) symm
    change loss G (color i) univ = loss G (color i) S +
      2 * (∑ x ∈ U, ∑ y ∈ S, mono G (color i) y x) + loss G (color i) U at h
    simpa only [crossSum, sLoss, Nat.mul_zero, zero_add, add_zero] using h
  have sumLoss : (∑ i, loss G (color i) U) = mass G U := by
    simp only [loss, total, mass]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [sum_comm]
    apply sum_congr rfl
    intro y hy
    by_cases adj : G.Adj x y
    · have hne : profile x ≠ profile y := by
        intro eq
        have ax : G.Adj x (r (profile x)) := (singleton x (outside hx).1 (outside hx).2 _).mpr rfl
        have ay : G.Adj y (r (profile x)) := (singleton y (outside hy).1 (outside hy).2 _).mpr eq
        exact tf {r (profile x), x, y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ax.symm, ay.symm, adj⟩)
      simpa only [mono, w, adj, if_true, color_outer _ hx, color_outer _ hy,
        opposite_injective.eq_iff] using paired_once (profile x) (profile y) hne
    · simp [mono, w, adj]
  change (∑ i, loss G (color i) univ) + 36 = _
  simp_rw [loss_split, sum_add_distrib, sumLoss, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  omega

/-- Singleton outside profiles give a cut losing at most 25 edges at density
95, by averaging over the three pairings of the four star neighbors. -/
theorem cut_of_degree_four_singletons (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (edgeBound : G.edgeFinset.card ≤ 95) (v : V) (r : Fin 4 ↪ V)
    (rootAdj : ∀ x, G.Adj v x ↔ ∃ i, r i = x) (profile : V → Fin 4)
    (singleton : ∀ x, x ≠ v → ¬ G.Adj v x → ∀ i, G.Adj x (r i) ↔ i = profile x) :
    ∃ c : Col, loss G c univ ≤ 50 := by
  have average := singleton_cut_sum G tf v r rootAdj profile singleton
  by_contra! bad
  have each (i : Fin 3) : 52 ≤ loss G (starPaint v r profile i) univ := by
    obtain ⟨q, even⟩ := loss_even G (starPaint v r profile i) univ
    have h := bad (starPaint v r profile i)
    omega
  have all := sum_le_sum (s := (univ : Finset (Fin 3))) fun i _ => each i
  simp at all
  omega

theorem cut_of_degree_four_unique_common_neighbor (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (edgeBound : G.edgeFinset.card ≤ 95) (v : V) (degreeFour : G.degree v = 4)
    (unique : ∀ x, x ≠ v → ¬ G.Adj v x → ∃! y, G.Adj v y ∧ G.Adj x y) :
    ∃ c : Col, loss G c univ ≤ 50 := by
  let S := G.neighborFinset v
  have hs : S.card = 4 := (G.card_neighborFinset_eq_degree v).trans degreeFour
  let e : S ≃ Fin 4 := Finset.equivFinOfCardEq hs
  let r : Fin 4 ↪ V := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have roots (x : V) : G.Adj v x ↔ ∃ i, r i = x := by
    constructor
    · intro h
      refine ⟨e ⟨x, (G.mem_neighborFinset v x).mpr h⟩, ?_⟩
      simp [r]
    · rintro ⟨i, rfl⟩
      exact (G.mem_neighborFinset v _).mp (e.symm i).2
  let profile (x : V) : Fin 4 :=
    if h : ∃ i, G.Adj x (r i) then Classical.choose h else 0
  refine cut_of_degree_four_singletons G tf edgeBound v r roots profile ?_
  intro x hne hn i
  obtain ⟨y, hy, hunique⟩ := unique x hne hn
  obtain ⟨j, rfl⟩ := (roots y).mp hy.1
  have h : ∃ i, G.Adj x (r i) := ⟨j, hy.2⟩
  have adj : G.Adj x (r (profile x)) := by simpa only [profile, dif_pos h] using Classical.choose_spec h
  constructor
  · intro hi
    have eq₁ := hunique (r i) ⟨(roots (r i)).mpr ⟨i, rfl⟩, hi⟩
    have eq₂ := hunique (r (profile x)) ⟨(roots (r _)).mpr ⟨_, rfl⟩, adj⟩
    exact r.injective (eq₁.trans eq₂.symm)
  · intro hi
    rwa [hi]

/-- If there is one triple profile and every other outside profile is a
singleton, the same three pairings give a cut of loss at most 25. -/
theorem cut_of_degree_four_one_triple (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (edgeBound : G.edgeFinset.card ≤ 95) (v y : V) (r : Fin 4 ↪ V)
    (rootAdj : ∀ x, G.Adj v x ↔ ∃ i, r i = x) (profile : V → Fin 4)
    (yOut : y ≠ v ∧ ¬ G.Adj v y) (degreeY : 4 ≤ G.degree y) (missing : Fin 4)
    (triple : ∀ i, G.Adj y (r i) ↔ i ≠ missing)
    (singleton : ∀ x, x ≠ v → x ≠ y → ¬ G.Adj v x →
      ∀ i, G.Adj x (r i) ↔ i = profile x) :
    ∃ c : Col, loss G c univ ≤ 50 := by
  have root_ne (i : Fin 4) : r i ≠ y := fun e => yOut.2 ((rootAdj y).mpr ⟨i, e⟩)
  have root_center (i : Fin 4) : G.Adj v (r i) := (rootAdj _).mpr ⟨i, rfl⟩
  let H : SimpleGraph V :=
    { Adj := fun x z => if x = y then z = r missing else if z = y then x = r missing else G.Adj x z
      symm := ⟨fun {x z} h => by
        by_cases hx : x = y <;> by_cases hz : z = y <;> simpa [hx, hz, G.adj_comm] using h⟩
      loopless := ⟨fun x => by
        by_cases hx : x = y
        · simp [hx, (root_ne missing).symm]
        · simp [hx]⟩ }
  let _ : DecidableRel H.Adj := fun x z => Classical.propDecidable (H.Adj x z)
  have leaf (x : V) : H.Adj y x ↔ x = r missing := by simp [H]
  have old {x z : V} (hx : x ≠ y) (hz : z ≠ y) : H.Adj x z ↔ G.Adj x z := by
    simp [H, hx, hz]
  have tfH : H.CliqueFree 3 := by
    intro S hS
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hS.card_eq
    obtain ⟨ab, ac, bc⟩ := SimpleGraph.is3Clique_triple_iff.mp hS
    by_cases h : a = y
    · subst a
      exact hbc (((leaf b).mp ab).trans ((leaf c).mp ac).symm)
    by_cases h' : b = y
    · subst b
      exact hac (((leaf a).mp ab.symm).trans ((leaf c).mp bc).symm)
    by_cases h'' : c = y
    · subst c
      exact hab (((leaf a).mp ac.symm).trans ((leaf b).mp bc.symm).symm)
    exact tf {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(old h h').mp ab, (old h h'').mp ac, (old h' h'').mp bc⟩)
  have rootsH (x : V) : H.Adj v x ↔ ∃ i, r i = x := by
    by_cases h : x = y
    · subst x
      rw [H.adj_comm, leaf]
      exact iff_of_false (root_center missing).ne (fun ⟨i, hi⟩ => root_ne i hi)
    · rw [old yOut.1.symm h, rootAdj]
  let profileH (x : V) := if x = y then missing else profile x
  have singletonH (x : V) (hx : x ≠ v) (nonadj : ¬ H.Adj v x) (i : Fin 4) :
      H.Adj x (r i) ↔ i = profileH x := by
    by_cases h : x = y
    · subst x
      rw [leaf]
      simp [profileH, r.injective.eq_iff]
    · rw [old h (root_ne i), singleton x hx h (mt ((old yOut.1.symm h).mpr) nonadj)]
      simp [profileH, h]
  have leaf_degree : degreeOn H univ y = 1 := by
    simp only [degreeOn, w, leaf, sum_ite_eq', mem_univ, if_true]
  let Q := (univ : Finset V).erase y
  have massQ : mass H Q = mass G Q := by
    unfold mass total
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro z hz
    simp [w, old (ne_of_mem_erase hx) (ne_of_mem_erase hz)]
  have massG := mass_erase G univ (mem_univ y)
  have massH := mass_erase H univ (mem_univ y)
  change mass G univ = mass G Q + 2 * degreeOn G univ y at massG
  change mass H univ = mass H Q + 2 * degreeOn H univ y at massH
  rw [mass_univ, degreeOn_univ] at massG
  rw [mass_univ, massQ, leaf_degree] at massH
  change 2 * H.edgeFinset.card = mass G Q + 2 * 1 at massH
  have hEdges : H.edgeFinset.card ≤ 92 := by omega
  have average := singleton_cut_sum H tfH v r rootsH profileH singletonH
  obtain ⟨i, low⟩ : ∃ i, loss H (starPaint v r profileH i) univ ≤ 48 := by
    by_contra! high
    have each (i : Fin 3) : 50 ≤ loss H (starPaint v r profileH i) univ := by
      obtain ⟨q, even⟩ := loss_even H (starPaint v r profileH i) univ
      have h := high i
      omega
    have sum := sum_le_sum (s := (univ : Finset (Fin 3))) fun i _ => each i
    simp at sum
    omega
  let c := starPaint v r profileH i
  let modified (x : V) := if x = y then paint i missing else c x
  have cr (j : Fin 4) : c (r j) = paint i j := by
    simp [c, starPaint, (root_center j).ne.symm]
  have yold : c y = opposite (paint i missing) := by
    have nr : ¬ ∃ j, r j = y := fun ⟨j, h⟩ => root_ne j h
    simp [c, starPaint, yOut.1, nr, profileH]
  have ynew : modified y = paint i missing := by simp [modified]
  have mr (j : Fin 4) : modified (r j) = paint i j := by simp [modified, root_ne j, cr]
  have ymonoH (x : V) : mono H c y x = 0 := by
    by_cases e : x = r missing
    · subst x
      simp [mono, yold, cr, opposite_ne]
    · simp [mono, w, leaf, e]
  have ymonoG_external (x : V) (notRoot : ¬ ∃ j, r j = x) (outside : x ≠ y) :
      mono G modified y x = 0 := by
    by_cases e : G.Adj y x
    · have nv : x ≠ v := fun same => yOut.2 (same ▸ e.symm)
      have na : ¬ G.Adj v x := mt (rootAdj x).mp notRoot
      have ax : G.Adj x (r (profile x)) := (singleton x nv outside na _).mpr rfl
      have px : profile x = missing := by
        by_contra xy
        exact tf {r (profile x), y, x} (SimpleGraph.is3Clique_triple_iff.mpr
          ⟨((triple _).mpr xy).symm, ax.symm, e⟩)
      have cx : modified x = opposite (paint i missing) := by
        simp [modified, outside, c, starPaint, nv, notRoot, profileH, px]
      simp [mono, ynew, cx, (opposite_ne (paint i missing)).symm]
    · simp [mono, w, e]
  have ysumG : (∑ x ∈ Q, mono G modified y x) = 1 := by
    let R := univ.map r
    have included : R ⊆ Q := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := mem_map.mp hx
      exact mem_erase.mpr ⟨root_ne j, mem_univ _⟩
    rw [← sum_subset included (fun x hx hn => ymonoG_external x (by simpa [R] using hn) (ne_of_mem_erase hx))]
    unfold R
    rw [sum_map]
    have item (j : Fin 4) : mono G modified y (r j) =
        if j ≠ missing ∧ paint i j = paint i missing then 1 else 0 := by
      by_cases hj : j = missing <;> simp [mono, w, triple, ynew, mr, hj, eq_comm]
    simp_rw [item]
    have once : ∀ (i : Fin 3) (j : Fin 4),
        (∑ l : Fin 4, if l ≠ j ∧ paint i l = paint i j then (1 : ℕ) else 0) = 1 := by decide +kernel
    exact once i missing
  have lossQ : loss G modified Q = loss H c Q := by
    unfold loss total
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro z hz
    simp [mono, w, old (ne_of_mem_erase hx) (ne_of_mem_erase hz), modified,
      ne_of_mem_erase hx, ne_of_mem_erase hz]
  have loss_split (F : SimpleGraph V) (d : Col) :
      loss F d univ = loss F d Q + 2 * ∑ x ∈ Q, mono F d y x := by
    exact decompose (mono F d) (fun a b => by simp [mono, w, F.adj_comm, eq_comm (a := d a)])
      (fun x => by simp [mono, w]) univ (mem_univ y)
  have hH := loss_split H c
  have hG := loss_split G modified
  simp only [ymonoH, sum_const_zero, mul_zero, add_zero] at hH
  rw [lossQ, ysumG, ← hH] at hG
  exact ⟨modified, by change loss H c univ ≤ 48 at low; omega⟩

theorem cut_of_degree_four_unique_triple_common_neighbors (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (edgeBound : G.edgeFinset.card ≤ 95) (v y : V) (degreeFour : G.degree v = 4)
    (yOut : y ≠ v ∧ ¬ G.Adj v y) (degreeY : 4 ≤ G.degree y)
    (triple : (G.neighborFinset v ∩ G.neighborFinset y).card = 3)
    (unique : ∀ x, x ≠ v → x ≠ y → ¬ G.Adj v x → ∃! z, G.Adj v z ∧ G.Adj x z) :
    ∃ c : Col, loss G c univ ≤ 50 := by
  let S := G.neighborFinset v
  have hs : S.card = 4 := (G.card_neighborFinset_eq_degree v).trans degreeFour
  let e : S ≃ Fin 4 := Finset.equivFinOfCardEq hs
  let r : Fin 4 ↪ V := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have roots (x : V) : G.Adj v x ↔ ∃ i, r i = x := by
    constructor
    · intro h
      refine ⟨e ⟨x, (G.mem_neighborFinset v x).mpr h⟩, ?_⟩
      simp [r]
    · rintro ⟨i, rfl⟩
      exact (G.mem_neighborFinset v _).mp (e.symm i).2
  let T := univ.filter fun i : Fin 4 => G.Adj y (r i)
  have hT : T.card = 3 := by
    have image : T.map r = G.neighborFinset v ∩ G.neighborFinset y := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
        exact mem_inter.mpr
          ⟨(G.mem_neighborFinset v _).mpr ((roots _).mpr ⟨i, rfl⟩),
            (G.mem_neighborFinset y _).mpr (mem_filter.mp hi).2⟩
      · intro hx
        obtain ⟨i, rfl⟩ := (roots x).mp ((G.mem_neighborFinset v _).mp (mem_inter.mp hx).1)
        exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, (G.mem_neighborFinset y _).mp
          (mem_inter.mp hx).2⟩, rfl⟩
    rw [← card_map r, image, triple]
  have absent : Tᶜ.card = 1 := by simp [card_compl, hT]
  obtain ⟨missing, hmissing⟩ := card_eq_one.mp absent
  have allBut (i : Fin 4) : G.Adj y (r i) ↔ i ≠ missing := by
    have mem : i ∈ T ↔ G.Adj y (r i) := by simp [T]
    rw [← mem, ← notMem_compl, hmissing, mem_singleton]
  let profile (x : V) : Fin 4 := if h : ∃ i, G.Adj x (r i) then Classical.choose h else 0
  refine cut_of_degree_four_one_triple G tf edgeBound v y r roots profile yOut degreeY missing allBut ?_
  intro x hn hy ha i
  obtain ⟨z, hz, hunique⟩ := unique x hn hy ha
  obtain ⟨j, rfl⟩ := (roots z).mp hz.1
  have h : ∃ i, G.Adj x (r i) := ⟨j, hz.2⟩
  have adjacent : G.Adj x (r (profile x)) := by
    simpa only [profile, dif_pos h] using Classical.choose_spec h
  constructor
  · intro hi
    have eq₁ := hunique (r i) ⟨(roots _).mpr ⟨i, rfl⟩, hi⟩
    have eq₂ := hunique (r (profile x)) ⟨(roots _).mpr ⟨_, rfl⟩, adjacent⟩
    exact r.injective (eq₁.trans eq₂.symm)
  · rintro rfl
    exact adjacent

private noncomputable def exceptionPaint (v y : V) (r : Fin 4 ↪ V) (profile : V → Fin 4)
    (preferred : Fin 4) (i : Fin 3) (x : V) : Fin 2 :=
  if x = y then paint i preferred else starPaint v r profile i x

/-- Relate the three cuts around a single exceptional profile to the cuts in
which that vertex has just one edge to the star. -/
private theorem sum_exceptionCuts (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (v y : V) (r : Fin 4 ↪ V) (roots : ∀ x, G.Adj v x ↔ ∃ i, r i = x)
    (yOut : y ≠ v ∧ ¬ G.Adj v y) (profile : V → Fin 4) (preferred : Fin 4)
    (singleton : ∀ x, x ≠ v → x ≠ y → ¬ G.Adj v x →
      ∀ i, G.Adj x (r i) ↔ i = profile x) :
    (∑ i, loss G (exceptionPaint v y r profile preferred i) univ) + 34 + 2 * G.degree y =
      2 * G.edgeFinset.card +
        2 * ∑ i, ∑ x ∈ (univ : Finset V).erase y, mono G (exceptionPaint v y r profile preferred i) y x := by
  have root_ne (i : Fin 4) : r i ≠ y := fun e => yOut.2 ((roots y).mpr ⟨i, e⟩)
  have root_center (i : Fin 4) : G.Adj v (r i) := (roots _).mpr ⟨i, rfl⟩
  let H : SimpleGraph V :=
    { Adj := fun x z => if x = y then z = r preferred else if z = y then x = r preferred else G.Adj x z
      symm := ⟨fun {x z} h => by
        by_cases hx : x = y <;> by_cases hz : z = y <;> simpa [hx, hz, G.adj_comm] using h⟩
      loopless := ⟨fun x => by
        by_cases hx : x = y
        · simp [hx, (root_ne preferred).symm]
        · simp [hx]⟩ }
  let _ : DecidableRel H.Adj := fun x z => Classical.propDecidable (H.Adj x z)
  have leaf (x : V) : H.Adj y x ↔ x = r preferred := by simp [H]
  have old {x z : V} (hx : x ≠ y) (hz : z ≠ y) : H.Adj x z ↔ G.Adj x z := by simp [H, hx, hz]
  have tfH : H.CliqueFree 3 := by
    intro S hS
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hS.card_eq
    obtain ⟨ab, ac, bc⟩ := SimpleGraph.is3Clique_triple_iff.mp hS
    by_cases h : a = y
    · subst a
      exact hbc (((leaf b).mp ab).trans ((leaf c).mp ac).symm)
    by_cases h' : b = y
    · subst b
      exact hac (((leaf a).mp ab.symm).trans ((leaf c).mp bc).symm)
    by_cases h'' : c = y
    · subst c
      exact hab (((leaf a).mp ac.symm).trans ((leaf b).mp bc.symm).symm)
    exact tf {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(old h h').mp ab, (old h h'').mp ac, (old h' h'').mp bc⟩)
  have rootsH (x : V) : H.Adj v x ↔ ∃ i, r i = x := by
    by_cases h : x = y
    · subst x
      rw [H.adj_comm, leaf]
      exact iff_of_false (root_center preferred).ne (fun ⟨i, hi⟩ => root_ne i hi)
    · rw [old yOut.1.symm h, roots]
  let pH (x : V) := if x = y then preferred else profile x
  have singletonH (x : V) (hx : x ≠ v) (nonadj : ¬ H.Adj v x) (i : Fin 4) :
      H.Adj x (r i) ↔ i = pH x := by
    by_cases h : x = y
    · subst x
      rw [leaf]
      simp [pH, r.injective.eq_iff]
    · rw [old h (root_ne i), singleton x hx h (mt ((old yOut.1.symm h).mpr) nonadj)]
      simp [pH, h]
  have leaf_degree : degreeOn H univ y = 1 := by
    simp only [degreeOn, w, leaf, sum_ite_eq', mem_univ, if_true]
  let Q := (univ : Finset V).erase y
  have massQ : mass H Q = mass G Q := by
    unfold mass total
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro z hz
    simp [w, old (ne_of_mem_erase hx) (ne_of_mem_erase hz)]
  have massG := mass_erase G univ (mem_univ y)
  have massH := mass_erase H univ (mem_univ y)
  change mass G univ = mass G Q + 2 * degreeOn G univ y at massG
  change mass H univ = mass H Q + 2 * degreeOn H univ y at massH
  rw [mass_univ, degreeOn_univ] at massG
  rw [mass_univ, massQ, leaf_degree] at massH
  change 2 * H.edgeFinset.card = mass G Q + 2 * 1 at massH
  have avg := singleton_cut_sum H tfH v r rootsH pH singletonH
  let base := starPaint v r pH
  let changed := exceptionPaint v y r profile preferred
  have paintRoot (i : Fin 3) (j : Fin 4) : base i (r j) = paint i j := by
    simp [base, starPaint, (root_center j).ne.symm]
  have paintLeaf (i : Fin 3) : base i y = opposite (paint i preferred) := by
    have notRoot : ¬ ∃ j, r j = y := fun ⟨j, h⟩ => root_ne j h
    simp [base, starPaint, yOut.1, notRoot, pH]
  have stable (i : Fin 3) (x : V) (hx : x ≠ y) : base i x = changed i x := by
    simp [base, changed, starPaint, exceptionPaint, pH, hx]
  have monoH (i : Fin 3) (x : V) : mono H (base i) y x = 0 := by
    by_cases hx : x = r preferred
    · subst x
      simp [mono, paintLeaf, paintRoot, opposite_ne]
    · simp [mono, w, leaf, hx]
  have lossQ (i : Fin 3) : loss G (changed i) Q = loss H (base i) Q := by
    unfold loss total
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro z hz
    simp [mono, w, old (ne_of_mem_erase hx) (ne_of_mem_erase hz),
      stable i x (ne_of_mem_erase hx), stable i z (ne_of_mem_erase hz)]
  have split (F : SimpleGraph V) (d : Col) : loss F d univ =
      loss F d Q + 2 * ∑ x ∈ Q, mono F d y x := by
    exact decompose (mono F d) (fun a b => by simp [mono, w, F.adj_comm, eq_comm (a := d a)])
      (fun x => by simp [mono, w]) univ (mem_univ y)
  have exact_loss (i : Fin 3) : loss G (changed i) univ =
      loss H (base i) univ + 2 * ∑ x ∈ Q, mono G (changed i) y x := by
    have h := split H (base i)
    simp only [monoH, sum_const_zero, mul_zero, add_zero] at h
    rw [split G (changed i), lossQ, ← h]
  simp only [← show changed = exceptionPaint v y r profile preferred from rfl]
  simp_rw [exact_loss, sum_add_distrib, ← mul_sum]
  simp only [Q]
  change (∑ i, loss H (base i) univ) + 36 = _ at avg
  omega

private theorem opposite_paired_twice (a b : Fin 4) (hne : a ≠ b) :
    (∑ i, if paint i a = opposite (paint i b) then (1 : ℕ) else 0) = 2 := by
  revert a b
  decide +kernel

namespace PairingColors

def color : Fin 3 → Fin 4 → Fin 2 := paint
def flip : Fin 2 → Fin 2 := opposite

theorem flip_ne (c : Fin 2) : flip c ≠ c := opposite_ne c
theorem flip_injective : Function.Injective flip := opposite_injective

theorem count_zero (i : Fin 3) : (∑ j : Fin 4, if color i j = 0 then (1 : ℕ) else 0) = 2 := zero_count i

theorem paired (a b : Fin 4) (different : a ≠ b) :
    (∑ i, if color i a = color i b then (1 : ℕ) else 0) = 1 := paired_once a b different

theorem paired_flip (a b : Fin 4) (different : a ≠ b) :
    (∑ i, if color i a = flip (color i b) then (1 : ℕ) else 0) = 2 := opposite_paired_twice a b different

end PairingColors

/-- A single double outside profile permits a cut of loss at most 25 all
the way through density 94. -/
theorem cut_of_degree_four_one_double (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (edgeBound : G.edgeFinset.card ≤ 94) (v y : V) (r : Fin 4 ↪ V)
    (roots : ∀ x, G.Adj v x ↔ ∃ i, r i = x) (yOut : y ≠ v ∧ ¬ G.Adj v y)
    (profile : V → Fin 4) (double : (univ.filter fun i => G.Adj y (r i)).card = 2)
    (singleton : ∀ x, x ≠ v → x ≠ y → ¬ G.Adj v x →
      ∀ i, G.Adj x (r i) ↔ i = profile x) :
    ∃ c : Col, loss G c univ ≤ 50 := by
  let Q := (univ : Finset V).erase y
  let R := univ.map r
  let T := univ.filter fun i : Fin 4 => G.Adj y (r i)
  let count (j : Fin 4) := (Q.filter fun x => G.Adj y x ∧ x ∉ R ∧ profile x = j).card
  have Tcard : T.card = 2 := double
  have complement : Tᶜ.card = 2 := by simp [card_compl, Tcard]
  obtain ⟨a, b, hab, hex⟩ := card_eq_two.mp complement
  obtain ⟨pref, other, pref_ne, hcomp, better⟩ :
      ∃ a b, a ≠ b ∧ Tᶜ = {a, b} ∧ count b ≤ count a := by
    by_cases h : count b ≤ count a
    · exact ⟨a, b, hab, hex, h⟩
    · exact ⟨b, a, hab.symm, by simpa [Finset.pair_comm] using hex, by omega⟩
  have absent : pref ∉ T := by
    have h : pref ∈ Tᶜ := by rw [hcomp]; simp
    exact mem_compl.mp h
  let c := exceptionPaint v y r profile pref
  have yPaint (i : Fin 3) : c i y = paint i pref := by simp [c, exceptionPaint]
  have inR (x : V) : x ∈ R ↔ G.Adj v x := by
    rw [roots]
    simp [R]
  have root_paint (i : Fin 3) (j : Fin 4) : c i (r j) = paint i j := by
    have h := (roots (r j)).mpr ⟨j, rfl⟩
    have ne : r j ≠ y := fun eq => yOut.2 (eq ▸ h)
    simp [c, exceptionPaint, starPaint, ne, h.ne.symm]
  have label_compl (x : V) (hx : x ∈ Q) (nonroot : x ∉ R) (edge : G.Adj y x) :
      profile x ∈ Tᶜ := by
    have nv : x ≠ v := fun eq => yOut.2 (eq ▸ edge.symm)
    have ax := (singleton x nv (ne_of_mem_erase hx) (mt (inR x).mpr nonroot) (profile x)).mpr rfl
    apply mem_compl.mpr
    intro same
    exact tf {r (profile x), y, x} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨((mem_filter.mp same).2).symm, ax.symm, edge⟩)
  let bonus (x : V) : ℕ := if G.Adj y x ∧ x ∉ R ∧ profile x = pref then 1 else 0
  let debit (x : V) : ℕ := if G.Adj y x ∧ x ∉ R ∧ profile x = other then 1 else 0
  have point (x : V) (hx : x ∈ Q) :
      (∑ i, mono G (c i) y x) + bonus x ≤ w G y x + debit x := by
    by_cases edge : G.Adj y x
    · by_cases hr : x ∈ R
      · obtain ⟨j, _, rfl⟩ := mem_map.mp hr
        have nd : j ≠ pref := fun same => absent (mem_filter.mpr ⟨mem_univ _, same ▸ edge⟩)
        have eq : (∑ i, mono G (c i) y (r j)) = 1 := by
          simpa [mono, yPaint, root_paint, w, edge] using paired_once pref j nd.symm
        simp [eq, bonus, debit, hr, w, edge]
      · have nv : x ≠ v := fun eq => yOut.2 (eq ▸ edge.symm)
        have notRoot : ¬ ∃ j, r j = x := mt (roots x).mpr (mt (inR x).mpr hr)
        have paint_x (i : Fin 3) : c i x = opposite (paint i (profile x)) := by
          simp [c, exceptionPaint, ne_of_mem_erase hx, starPaint, nv, notRoot]
        have hp : profile x = pref ∨ profile x = other := by
          have cc := label_compl x hx hr edge
          rwa [hcomp, mem_insert, mem_singleton] at cc
        rcases hp with hp | hp
        · have sum : (∑ i, mono G (c i) y x) = 0 := by
            apply sum_eq_zero
            intro i _
            simp [mono, yPaint, paint_x, hp, (opposite_ne (paint i pref)).symm]
          simp [sum, bonus, debit, edge, hr, w, hp, pref_ne]
        · have sum : (∑ i, mono G (c i) y x) = 2 := by
            simpa [mono, yPaint, paint_x, hp, w, edge] using opposite_paired_twice pref other pref_ne
          simp [sum, bonus, debit, edge, hr, w, hp, pref_ne.symm]
    · simp [mono, w, edge, bonus, debit]
  have bound := sum_le_sum (s := Q) point
  rw [sum_add_distrib, sum_add_distrib,
    sum_comm (f := fun (x : V) (i : Fin 3) => mono G (c i) y x)] at bound
  have totalDegree : (∑ x ∈ Q, w G y x) = G.degree y := by
    have h := sum_erase_add (univ : Finset V) (w G y) (mem_univ y)
    rw [show w G y y = 0 by simp [w], add_zero] at h
    exact h.trans (degreeOn_univ G y)
  have sumBonus : (∑ x ∈ Q, bonus x) = count pref := by
    simp only [bonus, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, count]
    rfl
  have sumDebit : (∑ x ∈ Q, debit x) = count other := by
    simp only [debit, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, count]
    rfl
  rw [totalDegree, sumBonus, sumDebit] at bound
  have avg := sum_exceptionCuts G tf v y r roots yOut profile pref singleton
  change (∑ i, loss G (c i) univ) + 34 + 2 * G.degree y =
    2 * G.edgeFinset.card + 2 * ∑ i, ∑ x ∈ Q, mono G (c i) y x at avg
  by_contra! bad
  have each (i : Fin 3) : 52 ≤ loss G (c i) univ := by
    have hh := bad (c i)
    obtain ⟨k, hk⟩ := loss_even G (c i) univ
    omega
  have all := sum_le_sum (s := (univ : Finset (Fin 3))) fun i _ => each i
  simp at all
  omega

/-- Through 94 edges, a saturated degree-four star with at most 21
edges from the four neighbors to the twenty outside vertices can be cut with
loss at most 25. The sum of the four full degrees includes four center edges. -/
theorem cut_of_degree_four_cross_at_most_21 (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (edgeBound : G.edgeFinset.card ≤ 94) (v : V) (degreeFour : G.degree v = 4)
    (saturated : ∀ x, x ≠ v → ¬ G.Adj v x → ∃ z, G.Adj v z ∧ G.Adj x z)
    (cross : (∑ x ∈ G.neighborFinset v, G.degree x) ≤ 25) :
    ∃ c : Col, loss G c univ ≤ 50 := by
  let A : Erdos23Enumeration.AdjMatrix 25 := fun x y => decide (G.Adj x y)
  have ds (x : V) : Erdos23Enumeration.degree A x = G.degree x := by
    rw [← degreeOn_univ G x]
    simp [Erdos23Enumeration.degree, A, degreeOn, w]
  have symm : Erdos23Enumeration.Symmetric A := fun x y => by simp [A, G.adj_comm]
  have loopless : Erdos23Enumeration.Loopless A := fun x => by simp [A]
  have tri : Erdos23Enumeration.TriangleFree A := by
    intro x y z hxy hyz
    have hxy' : G.Adj x y := of_decide_eq_true hxy
    have hyz' : G.Adj y z := of_decide_eq_true hyz
    simp only [A, decide_eq_false_iff_not]
    intro hxz
    exact tf {x, y, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy', hxz, hyz'⟩)
  have eligible : DegreeFourStarCoverage.Eligible A v := by
    refine ⟨(ds v).trans degreeFour, ?_⟩
    intro x hx h
    obtain ⟨z, hv, hz⟩ := saturated x hx (by simpa [A] using h)
    exact ⟨z, decide_eq_true hv, decide_eq_true hz⟩
  have massBound : DegreeFourStarCoverage.starDegreeMass A v ≤ 25 := by
    have neigh : univ.filter (fun x => A v x = true) = G.neighborFinset v := by
      ext x
      simp [A]
    simpa only [DegreeFourStarCoverage.starDegreeMass, neigh, ds] using cross
  have mass := DegreeFourStarCoverage.starDegreeMass_eq symm loopless tri eligible
  have small : DegreeFourStarCoverage.starExcess A v ≤ 1 := by omega
  let S := G.neighborFinset v
  have hs : S.card = 4 := (G.card_neighborFinset_eq_degree v).trans degreeFour
  let e : S ≃ Fin 4 := Finset.equivFinOfCardEq hs
  let r : Fin 4 ↪ V := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have roots (x : V) : G.Adj v x ↔ ∃ i, r i = x := by
    constructor
    · intro h
      refine ⟨e ⟨x, (G.mem_neighborFinset v x).mpr h⟩, ?_⟩
      simp [r]
    · rintro ⟨i, rfl⟩
      exact (G.mem_neighborFinset v _).mp (e.symm i).2
  have allRoots : S = univ.map r := by ext x; simpa [S] using roots x
  have size (x : V) : DegreeFourStarCoverage.starProfileSize A v x =
      (univ.filter fun i => G.Adj x (r i)).card := by
    have eq : univ.filter (fun y => A v y = true) = S := by ext y; simp [S, A]
    unfold DegreeFourStarCoverage.starProfileSize
    rw [eq, allRoots, filter_map, card_map]
    congr 1
    ext y
    simp [A]
  let label (x : V) : Fin 4 := if h : ∃ i, G.Adj x (r i) then Classical.choose h else 0
  have one (x : V) (cardinality : DegreeFourStarCoverage.starProfileSize A v x = 1)
      (i : Fin 4) : G.Adj x (r i) ↔ i = label x := by
    rw [size] at cardinality
    have hEx : ∃ j, G.Adj x (r j) := by
      obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (univ.filter fun i => G.Adj x (r i)).card by omega)
      exact ⟨j, (mem_filter.mp hj).2⟩
    have matchLabel : G.Adj x (r (label x)) := by
      simpa only [label, dif_pos hEx] using Classical.choose_spec hEx
    obtain ⟨j, eq⟩ := card_eq_one.mp cardinality
    have hLabel : label x = j := by
      have h : label x ∈ (univ.filter fun j => G.Adj x (r j)) :=
        mem_filter.mpr ⟨mem_univ _, matchLabel⟩
      rwa [eq, mem_singleton] at h
    have hi : i ∈ (univ.filter fun j => G.Adj x (r j)) ↔ G.Adj x (r i) := by simp
    rw [← hi, eq, mem_singleton, hLabel]
  rcases DegreeFourStarCoverage.oneExcessCases eligible small with pure | ⟨y, hv, hy, count, other⟩
  · apply cut_of_degree_four_singletons G tf (by omega) v r roots label
    intro x hx ha k
    exact one x (pure x hx (by simpa [A] using ha)) k
  · apply cut_of_degree_four_one_double G tf edgeBound v y r roots ⟨hv, by simpa [A] using hy⟩ label
    · rwa [← size y]
    · intro x hx hxy ha k
      exact one x (other x hx hxy (by simpa [A] using ha)) k

end Erdos23Catalogue
