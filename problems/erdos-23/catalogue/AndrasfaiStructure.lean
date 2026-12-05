import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
Local structural lemmas for Andrásfai templates in hexagon-free graphs.
The templates and attachment argument follow Łuczak, Polcyn and Reiher,
Strong Brandt–Thomassé Theorems, Section 3.
-/

open SimpleGraph

namespace Erdos23Catalogue.AndrasfaiStructure

/-- The template indexed by `k` has degree `k+1` and `3*k+2` vertices. -/
abbrev Index (k : ℕ) := Fin (3 * k + 2)

private abbrev n (k : ℕ) := 3 * k + 2

private abbrev d (k : ℕ) := k + 1

private def cyc {k : ℕ} (i : ℕ) : Index k := Fin.ofNat _ i

private theorem order_relation (k : ℕ) : n k + 1 = 3 * d k := by
  change 3 * k + 2 + 1 = 3 * (k + 1)
  omega

/-- The cyclic Andrásfai adjacency relation. -/
def Adj {k : ℕ} (i j : Index k) : Prop :=
  d k ≤ (j - i).val ∧ (j - i).val < 2 * d k

/-- A labeled induced copy of an Andrásfai template. -/
structure Copy {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  vertex : Index k → V
  injective : Function.Injective vertex
  adj_iff : ∀ i j, G.Adj (vertex i) (vertex j) ↔ Adj i j

/-- Absence of an induced six-cycle. The hypothesis gives the six cross edges
and the three missing opposite edges. Triangle-freeness excludes the other chords. -/
def NoHexagon {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b : Fin 3 → V, (∀ i j, i ≠ j → G.Adj (a i) (b j)) →
    (∀ i, a i ≠ b i ∧ ¬ G.Adj (a i) (b i)) → False

/-- Every missing edge between distinct vertices has a common neighbor. -/
def Saturated {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z

/-- The relative neighborhood of `q` agrees with the neighborhood of template index `i`. -/
def Copy.Twin {V : Type*} {G : SimpleGraph V} {k : ℕ} (H : Copy G k)
    (q : V) (i : Index k) : Prop :=
  ∀ j, G.Adj q (H.vertex j) ↔ Adj i j

private theorem cyc_add {k : ℕ} (i j : ℕ) :
    (cyc (i + j) : Index k) = cyc i + cyc j := by
  apply Fin.ext
  simp [cyc, Fin.val_add, Nat.add_mod]

private theorem cyc_val {k : ℕ} (i : Index k) : cyc i.val = i := by
  apply Fin.ext
  simp [cyc]

private theorem val_cyc {k i : ℕ} (hi : i < n k) : (cyc i : Index k).val = i := by
  simp [cyc, Nat.mod_eq_of_lt hi]

private theorem adj_add_right {k : ℕ} (i j r : Index k) :
    Adj (i + r) (j + r) ↔ Adj i j := by
  have h : j + r - (i + r) = j - i := by abel
  simp [Adj, h]

private theorem val_sub_of_le {k : ℕ} {i j : Index k} (h : i.val ≤ j.val) :
    (j - i).val = j.val - i.val := by
  have hi := i.isLt
  have hj := j.isLt
  change i.val < n k at hi
  change j.val < n k at hj
  rw [Fin.val_sub]
  change (n k - i.val + j.val) % n k = j.val - i.val
  rw [show n k - i.val + j.val = (j.val - i.val) + n k by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem val_sub_of_lt {k : ℕ} {i j : Index k} (h : i.val < j.val) :
    (i - j).val = n k - (j.val - i.val) := by
  have hi := i.isLt
  have hj := j.isLt
  change i.val < n k at hi
  change j.val < n k at hj
  rw [Fin.val_sub]
  change (n k - j.val + i.val) % n k = n k - (j.val - i.val)
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem adj_symm {k : ℕ} {i j : Index k} (h : Adj i j) : Adj j i := by
  have hsize := order_relation k
  have hd : 0 < d k := Nat.succ_pos k
  unfold Adj at h ⊢
  by_cases hij : i.val < j.val
  · rw [val_sub_of_le hij.le] at h
    rw [val_sub_of_lt hij]
    omega
  · by_cases hji : j.val < i.val
    · rw [val_sub_of_lt hji] at h
      rw [val_sub_of_le hji.le]
      omega
    · have he : i = j := Fin.ext (by omega)
      subst j
      rw [sub_self, Fin.val_zero] at h
      omega

private theorem adj_forward_cyc {k a b : ℕ} (ha : a < n k) (hb : b < n k) (hab : a ≤ b) :
    Adj (cyc a : Index k) (cyc b) ↔ d k ≤ b - a ∧ b - a < 2 * d k := by
  have ha' := val_cyc (k := k) ha
  have hb' := val_cyc (k := k) hb
  have hab' : (cyc a : Index k).val ≤ (cyc b : Index k).val := by simpa [ha', hb'] using hab
  simp [Adj, val_sub_of_le hab', ha', hb']

private theorem adj_iff_linear {k : ℕ} (i j : Index k) :
    Adj i j ↔ d k ≤ max i.val j.val - min i.val j.val ∧
      max i.val j.val - min i.val j.val < 2 * d k := by
  by_cases hij : i.val ≤ j.val
  · rw [Adj, val_sub_of_le hij, max_eq_right hij, min_eq_left hij]
  · have hji : j.val ≤ i.val := by omega
    rw [show Adj i j ↔ Adj j i from ⟨adj_symm, adj_symm⟩]
    rw [Adj, val_sub_of_le hji, max_eq_left hji, min_eq_right hji]

private theorem noHex_cycle {V : Type*} {G : SimpleGraph V} (h : NoHexagon G)
    {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h₀₁ : G.Adj v₀ v₁) (h₁₂ : G.Adj v₁ v₂) (h₂₃ : G.Adj v₂ v₃)
    (h₃₄ : G.Adj v₃ v₄) (h₄₅ : G.Adj v₄ v₅) (h₅₀ : G.Adj v₅ v₀)
    (h₀₃ : v₀ ≠ v₃ ∧ ¬ G.Adj v₀ v₃) (h₁₄ : v₁ ≠ v₄ ∧ ¬ G.Adj v₁ v₄)
    (h₂₅ : v₂ ≠ v₅ ∧ ¬ G.Adj v₂ v₅) : False := by
  let a : Fin 3 → V := ![v₀, v₂, v₄]
  let b : Fin 3 → V := ![v₃, v₅, v₁]
  refine h a b ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij
    · exact h₅₀.symm
    · exact h₀₁
    · exact h₂₃
    · exact h₁₂.symm
    · exact h₃₄.symm
    · exact h₄₅
  · intro i
    fin_cases i
    · exact h₀₃
    · exact h₂₅
    · exact ⟨h₁₄.1.symm, fun ha => h₁₄.2 ha.symm⟩

private theorem force_middle_neighbor {V : Type*} {G : SimpleGraph V} (h : NoHexagon G)
    {x y r a b c : V} (hxy : ¬ G.Adj x y)
    (hxr : G.Adj x r) (hyr : G.Adj y r)
    (hxa : G.Adj x a) (hab : G.Adj a b) (hbc : G.Adj b c) (hcy : G.Adj c y)
    (hxc : ¬ G.Adj x c) (hya : ¬ G.Adj y a) (hxb : ¬ G.Adj x b) : G.Adj r b := by
  by_contra hrb
  apply noHex_cycle h hxr hyr.symm hcy.symm hbc.symm hab.symm hxa.symm
  · exact ⟨fun he => hxy (he ▸ hcy), hxc⟩
  · exact ⟨fun he => hxb (he ▸ hxr), hrb⟩
  · exact ⟨fun he => hxy (he ▸ hxa), hya⟩

private theorem template_common_neighbor {k : ℕ} (i j : Index k) (h : ¬ Adj i j) :
    ∃ z, Adj i z ∧ Adj j z := by
  have hsize := order_relation k
  have hd : 0 < d k := Nat.succ_pos k
  let s := (j - i).val
  have hn := (j - i).isLt
  change s < n k at hn
  change ¬(d k ≤ s ∧ s < 2 * d k) at h
  by_cases hs : s < d k
  · refine ⟨cyc (d k + s) + i, ?_, ?_⟩
    · have hval : (cyc (d k + s) : Index k).val = d k + s := val_cyc (by omega)
      change d k ≤ ((cyc (d k + s) + i) - i).val ∧
        ((cyc (d k + s) + i) - i).val < 2 * d k
      rw [add_sub_cancel_right, hval]
      omega
    · have hdiff : cyc (d k + s) + i - j = (cyc (d k) : Index k) := by
        rw [cyc_add, show cyc s = j - i from cyc_val (j - i)]
        abel
      have hval : (cyc (d k) : Index k).val = d k := val_cyc (by omega)
      simp [Adj, hdiff, hval]
  · have hs' : 2 * d k ≤ s := by omega
    refine ⟨cyc (d k) + i, ?_, ?_⟩
    · have hval : (cyc (d k) : Index k).val = d k := val_cyc (by omega)
      simp [Adj, hval]
    · have hdiff : cyc (d k) + i - j = (cyc (n k + d k - s) : Index k) := by
        have hz : (cyc (n k) : Index k) = 0 := Fin.ext (by simp [cyc])
        have ht : n k + d k - s + s = n k + d k := by omega
        have heq : (cyc (n k + d k - s) : Index k) + cyc s =
            cyc (n k) + cyc (d k) := by rw [← cyc_add, ht, cyc_add]
        rw [hz, zero_add, show cyc s = j - i from cyc_val (j - i)] at heq
        have hh := congrArg (· - (j - i)) heq
        rw [add_sub_cancel_right] at hh
        rw [hh]
        abel
      have hval : (cyc (n k + d k - s) : Index k).val = n k + d k - s := val_cyc (by omega)
      rw [Adj, hdiff, hval]
      omega

private theorem triangle_contra {V : Type*} {G : SimpleGraph V}
    (hfree : G.CliqueFree 3) {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) : False :=
  G.isIndepSet_neighborSet_of_triangleFree hfree y hxy.symm hyz hzx.ne.symm hzx.symm

private theorem hexagon_third_index : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k := by
  decide +kernel

/-- A triangle-free graph with a hexagon has an induced copy in cyclic order. -/
theorem exists_induced_hexagon {V : Type*} (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hhex : ¬NoHexagon G) :
    ∃ e : Fin 6 ↪ V, ∀ i j, G.Adj (e i) (e j) ↔ i + 1 = j ∨ j + 1 = i := by
  classical
  unfold NoHexagon at hhex
  push Not at hhex
  obtain ⟨a, b, hab, hopp, _⟩ := hhex
  have hcross (i j : Fin 3) : G.Adj (a i) (b j) ↔ i ≠ j := by
    refine ⟨fun h he => (hopp j).2 (he ▸ h), hab i j⟩
  have hreverse (i j : Fin 3) : G.Adj (b i) (a j) ↔ i ≠ j := by
    rw [G.adj_comm, hcross, ne_comm]
  have haa (i j : Fin 3) : a i = a j ↔ i = j := by
    refine ⟨fun h => ?_, fun h => congrArg a h⟩
    by_contra hn
    exact (hopp j).2 (h ▸ hab i j hn)
  have hbb (i j : Fin 3) : b i = b j ↔ i = j := by
    refine ⟨fun h => ?_, fun h => congrArg b h⟩
    by_contra hn
    exact (hopp j).2 (h ▸ hab j i (Ne.symm hn))
  have hne (i j : Fin 3) : a i ≠ b j := by
    by_cases hij : i = j
    · subst j
      exact (hopp i).1
    · exact (hab i j hij).ne
  have hnon (i j : Fin 3) : b i ≠ a j := (hne j i).symm
  have hA (i j : Fin 3) : ¬G.Adj (a i) (a j) := by
    intro h
    obtain ⟨k, hik, hjk⟩ := hexagon_third_index i j
    exact triangle_contra ht h (hab j k hjk) (hab i k hik).symm
  have hB (i j : Fin 3) : ¬G.Adj (b i) (b j) := by
    intro h
    obtain ⟨k, hik, hjk⟩ := hexagon_third_index i j
    exact triangle_contra ht h (hab k j hjk.symm).symm (hab k i hik.symm)
  let p : Fin 6 → V := ![a 0, b 2, a 1, b 0, a 2, b 1]
  have hp : Function.Injective p := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [p, haa, hbb, hne, hnon] at h ⊢
  refine ⟨⟨p, hp⟩, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [p, hcross, hreverse, hA, hB]

private def Copy.rotate {V : Type*} {G : SimpleGraph V} {k : ℕ} (H : Copy G k)
    (r : Index k) : Copy G k where
  vertex i := H.vertex (i + r)
  injective := fun _ _ h => add_right_cancel (H.injective h)
  adj_iff i j := (H.adj_iff (i + r) (j + r)).trans (adj_add_right i j r)

private theorem Copy.twin_of_short_neighbors_at {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) (hk : 1 ≤ k) (ht : G.CliqueFree 3) (hh : NoHexagon G)
    (q : V) (h₀ : G.Adj q (H.vertex (cyc 0))) (h₂ : G.Adj q (H.vertex (cyc (2 * d k)))) :
    H.Twin q (cyc (d k)) := by
  have hsize := order_relation k
  have hd : 2 ≤ d k := Nat.succ_le_succ hk
  have hrequired : ∀ j : Index k, Adj (cyc (d k)) j → G.Adj q (H.vertex j) := by
    intro j hj
    let m := j.val
    let p := m - d k
    let s := m - 2 * d k + 1
    have hm : m < n k := j.isLt
    have hvd : (cyc (d k) : Index k).val = d k := val_cyc (by omega)
    have hmcases : m = 0 ∨ 2 * d k ≤ m := by
      unfold Adj at hj
      by_cases hlt : m < d k
      · have hjlt : j.val < (cyc (d k) : Index k).val := by rw [hvd]; exact hlt
        rw [val_sub_of_lt hjlt, hvd] at hj
        change d k ≤ n k - (d k - m) ∧ n k - (d k - m) < 2 * d k at hj
        omega
      · have hjle : (cyc (d k) : Index k).val ≤ j.val := by rw [hvd]; omega
        rw [val_sub_of_le hjle, hvd] at hj
        change d k ≤ m - d k ∧ m - d k < 2 * d k at hj
        omega
    by_cases hm₀ : m = 0
    · have heq : cyc 0 = j := Fin.ext (by simpa [cyc, m] using hm₀.symm)
      simpa only [heq] using h₀
    by_cases hm₂ : m = 2 * d k
    · have heq : cyc (2 * d k) = j := Fin.ext (by rw [val_cyc (by omega)]; exact hm₂.symm)
      simpa only [heq] using h₂
    have hlarge : 2 * d k < m := by omega
    have hp : p < n k := by dsimp [p]; omega
    have hs : s < n k := by dsimp [s]; omega
    have h2d : 2 * d k < n k := by omega
    have hp_lo : d k < p := by dsimp [p]; omega
    have hp_hi : p + 1 < 2 * d k := by dsimp [p]; omega
    have hs_lo : 2 ≤ s := by dsimp [s]; omega
    have hs_hi : s < d k := by dsimp [s]; omega
    have h0p : G.Adj (H.vertex (cyc 0)) (H.vertex (cyc p)) := by
      apply (H.adj_iff _ _).2
      rw [adj_forward_cyc (by omega) hp (by omega)]
      omega
    have hpm : G.Adj (H.vertex (cyc p)) (H.vertex j) := by
      rw [← cyc_val j]
      apply (H.adj_iff _ _).2
      have hpm : p ≤ m := by dsimp [p]; omega
      rw [adj_forward_cyc hp hm hpm]
      dsimp [p]
      omega
    have hms : G.Adj (H.vertex j) (H.vertex (cyc s)) := by
      suffices h : G.Adj (H.vertex (cyc s)) (H.vertex j) from h.symm
      rw [← cyc_val j]
      apply (H.adj_iff _ _).2
      rw [adj_forward_cyc hs hm (by omega)]
      dsimp [s]
      omega
    have hs2 : G.Adj (H.vertex (cyc s)) (H.vertex (cyc (2 * d k))) := by
      apply (H.adj_iff _ _).2
      rw [adj_forward_cyc hs h2d (by omega)]
      omega
    have h0s : H.vertex (cyc 0) ≠ H.vertex (cyc s) ∧
        ¬ G.Adj (H.vertex (cyc 0)) (H.vertex (cyc s)) := by
      constructor
      · intro he
        have hvals := congrArg Fin.val (H.injective he)
        rw [val_cyc (by omega : 0 < n k), val_cyc hs] at hvals
        omega
      · rw [H.adj_iff, adj_forward_cyc (by omega) hs (by omega)]
        omega
    have hp2 : H.vertex (cyc p) ≠ H.vertex (cyc (2 * d k)) ∧
        ¬ G.Adj (H.vertex (cyc p)) (H.vertex (cyc (2 * d k))) := by
      constructor
      · intro he
        have hvals := congrArg Fin.val (H.injective he)
        rw [val_cyc hp, val_cyc h2d] at hvals
        omega
      · rw [H.adj_iff, adj_forward_cyc hp h2d (by omega)]
        omega
    by_contra hqm
    have hne : q ≠ H.vertex j := by
      intro he
      have help := h₀
      rw [he] at help
      have haa := (H.adj_iff _ _).1 help.symm
      rw [← cyc_val j, adj_forward_cyc (by omega) hm (by omega)] at haa
      omega
    exact noHex_cycle hh h₀ h0p hpm hms hs2 h₂.symm ⟨hne, hqm⟩ h0s hp2
  intro j
  refine ⟨?_, hrequired j⟩
  intro hqj
  by_contra hnot
  obtain ⟨s, hds, hjs⟩ := template_common_neighbor (cyc (d k)) j hnot
  exact triangle_contra ht hqj ((H.adj_iff _ _).2 hjs) (hrequired s hds).symm

/-- Two opposite short neighbors fix a vertex's entire relative neighborhood
in any pentagon-or-larger Andrásfai template. -/
theorem Copy.twin_of_short_neighbors {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) (hk : 1 ≤ k) (ht : G.CliqueFree 3) (hh : NoHexagon G)
    (q : V) (i : Index k)
    (hₗ : G.Adj q (H.vertex (i - cyc (d k)))) (hᵣ : G.Adj q (H.vertex (i + cyc (d k)))) :
    H.Twin q i := by
  let r := i - cyc (d k)
  have hl : cyc 0 + r = r := by simp [cyc]
  have hr : cyc (2 * d k) + r = i + cyc (d k) := by
    rw [two_mul, cyc_add]
    dsimp [r]
    abel
  have h := (H.rotate r).twin_of_short_neighbors_at hk ht hh q
    (show G.Adj q (H.vertex (cyc 0 + r)) by rwa [hl])
    (show G.Adj q (H.vertex (cyc (2 * d k) + r)) by rwa [hr])
  intro j
  have htwin := h (j - r)
  change G.Adj q (H.vertex (j - r + r)) ↔ Adj (cyc (d k)) (j - r) at htwin
  have hi : cyc (d k) + r = i := by dsimp [r]; abel
  have hshift := adj_add_right (cyc (d k)) (j - r) r
  rw [hi, sub_add_cancel] at hshift
  rw [sub_add_cancel] at htwin
  exact htwin.trans hshift.symm

private theorem Copy.adjForward {V : Type*} {G : SimpleGraph V} {k a b : ℕ}
    (H : Copy G k) (ha : a < n k) (hb : b < n k) (h : a ≤ b) :
    G.Adj (H.vertex (cyc a)) (H.vertex (cyc b)) ↔ d k ≤ b - a ∧ b - a < 2 * d k :=
  (H.adj_iff _ _).trans (adj_forward_cyc ha hb h)

private theorem Copy.twin_distinct_of_adj_at {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) {x y : V} {i j : Index k}
    (hx : H.Twin x i) (hy : H.Twin y j) (hij : Adj i j) : x ≠ y := by
  intro he
  have h := (hx i).1 (he ▸ (hy i).2 (adj_symm hij))
  unfold Adj at h
  rw [sub_self, Fin.val_zero] at h
  have hd : 0 < d k := Nat.succ_pos k
  omega

private theorem Copy.long_twins_at {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) (ht : G.CliqueFree 3) (hh : NoHexagon G) (hsat : Saturated G)
    (t : ℕ) (htlo : 1 ≤ t) (hthi : t + 2 ≤ d k) {x y : V}
    (hx : H.Twin x (cyc 0)) (hy : H.Twin y (cyc (d k + t))) :
    G.Adj x y := by
  have hsize := order_relation k
  have hd : 0 < d k := Nat.succ_pos k
  have hadj : Adj (cyc 0 : Index k) (cyc (d k + t)) := by
    rw [adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  by_contra hxy
  obtain ⟨r, hxr, hyr⟩ := hsat x y (H.twin_distinct_of_adj_at hx hy hadj) hxy
  have hxa : G.Adj x (H.vertex (cyc (2 * d k - 1))) := by
    apply (hx _).2
    rw [adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hab : G.Adj (H.vertex (cyc (2 * d k - 1))) (H.vertex (cyc (t + 1))) :=
    ((H.adjForward (a := t + 1) (b := 2 * d k - 1) (by omega) (by omega) (by omega)).2
      (by omega)).symm
  have hbc : G.Adj (H.vertex (cyc (t + 1))) (H.vertex (cyc (2 * d k + t))) :=
    (H.adjForward (by omega) (by omega) (by omega)).2 (by omega)
  have hcy : G.Adj (H.vertex (cyc (2 * d k + t))) y := by
    apply SimpleGraph.Adj.symm
    apply (hy _).2
    rw [adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hxc : ¬ G.Adj x (H.vertex (cyc (2 * d k + t))) := by
    rw [hx, adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hya : ¬ G.Adj y (H.vertex (cyc (2 * d k - 1))) := by
    rw [hy, adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hxb : ¬ G.Adj x (H.vertex (cyc (t + 1))) := by
    rw [hx, adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hrb := force_middle_neighbor hh hxy hxr hyr hxa hab hbc hcy hxc hya hxb
  have hxa' : G.Adj x (H.vertex (cyc (d k))) := by
    apply (hx _).2
    rw [adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hab' : G.Adj (H.vertex (cyc (d k))) (H.vertex (cyc (2 * d k))) :=
    (H.adjForward (by omega) (by omega) (by omega)).2 (by omega)
  have hbc' : G.Adj (H.vertex (cyc (2 * d k))) (H.vertex (cyc 1)) :=
    ((H.adjForward (a := 1) (b := 2 * d k) (by omega) (by omega) (by omega)).2 (by omega)).symm
  have hcy' : G.Adj (H.vertex (cyc 1)) y := by
    apply SimpleGraph.Adj.symm
    apply (hy _).2
    apply adj_symm
    rw [adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hxc' : ¬ G.Adj x (H.vertex (cyc 1)) := by
    rw [hx, adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hya' : ¬ G.Adj y (H.vertex (cyc (d k))) := by
    rw [hy]
    intro h
    have h' := adj_symm h
    rw [adj_forward_cyc (by omega) (by omega) (by omega)] at h'
    omega
  have hxb' : ¬ G.Adj x (H.vertex (cyc (2 * d k))) := by
    rw [hx, adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hrb' := force_middle_neighbor hh hxy hxr hyr hxa' hab' hbc' hcy' hxc' hya' hxb'
  have heb : G.Adj (H.vertex (cyc (t + 1))) (H.vertex (cyc (2 * d k))) :=
    (H.adjForward (by omega) (by omega) (by omega)).2 (by omega)
  exact triangle_contra ht hrb heb hrb'.symm

private theorem Copy.short_common_edges_at {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) (hh : NoHexagon G) {x y r : V}
    (hx : H.Twin x (cyc 0)) (hy : H.Twin y (cyc (d k)))
    (hxy : ¬ G.Adj x y) (hxr : G.Adj x r) (hyr : G.Adj y r)
    {j : ℕ} (hjlo : 1 ≤ j) (hjhi : j < d k) :
    G.Adj r (H.vertex (cyc j)) := by
  have hsize := order_relation k
  have hxa : G.Adj x (H.vertex (cyc (j + d k))) := by
    apply (hx _).2
    rw [adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hab : G.Adj (H.vertex (cyc (j + d k))) (H.vertex (cyc j)) :=
    ((H.adjForward (a := j) (b := j + d k) (by omega) (by omega) (by omega)).2 (by omega)).symm
  have hbc : G.Adj (H.vertex (cyc j)) (H.vertex (cyc (j + 2 * d k - 1))) :=
    (H.adjForward (by omega) (by omega) (by omega)).2 (by omega)
  have hcy : G.Adj (H.vertex (cyc (j + 2 * d k - 1))) y := by
    apply SimpleGraph.Adj.symm
    apply (hy _).2
    rw [adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hxc : ¬ G.Adj x (H.vertex (cyc (j + 2 * d k - 1))) := by
    rw [hx, adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hya : ¬ G.Adj y (H.vertex (cyc (j + d k))) := by
    rw [hy, adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hxb : ¬ G.Adj x (H.vertex (cyc j)) := by
    rw [hx, adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  exact force_middle_neighbor hh hxy hxr hyr hxa hab hbc hcy hxc hya hxb

private def copy_of_forward {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (ht : G.CliqueFree 3) (f : Index k → V) (hinj : Function.Injective f)
    (he : ∀ i j, Adj i j → G.Adj (f i) (f j)) : Copy G k where
  vertex := f
  injective := hinj
  adj_iff i j := ⟨fun hij => by
    by_contra hnot
    obtain ⟨z, hiz, hjz⟩ := template_common_neighbor i j hnot
    exact triangle_contra ht hij (he _ _ hjz) (he _ _ hiz).symm, he i j⟩

private abbrev Extended (k : ℕ) := Index k ⊕ Fin 3

private def placeValue (k : ℕ) : Extended k → ℕ
  | .inl i =>
    if i.val = 0 then n k + 2
    else if i.val < d k then i.val
    else if i.val < 2 * d k then i.val + 1
    else i.val + 2
  | .inr t =>
    if t.val = 0 then 0
    else if t.val = 1 then d k else 2 * d k + 1

private theorem placeValue_lt (k : ℕ) (p : Extended k) : placeValue k p < n (k + 1) := by
  have hn := order_relation k
  have hsize : n k + 3 = n (k + 1) := by
    change 3 * k + 2 + 3 = 3 * (k + 1) + 2
    omega
  have hd : 0 < d k := Nat.succ_pos k
  cases p with
  | inl i =>
      have hi : i.val < n k := i.isLt
      simp only [placeValue]
      split_ifs <;> omega
  | inr t =>
      simp only [placeValue]
      split_ifs <;> omega

private def place (k : ℕ) (p : Extended k) : Index (k + 1) :=
  ⟨placeValue k p, placeValue_lt k p⟩

private theorem place_injective (k : ℕ) : Function.Injective (place k) := by
  have hn := order_relation k
  have hd : 0 < d k := Nat.succ_pos k
  intro a b hab
  have heq : placeValue k a = placeValue k b := congrArg Fin.val hab
  cases a with
  | inl i =>
    have hi : i.val < n k := i.isLt
    cases b with
    | inl j =>
      have hj : j.val < n k := j.isLt
      simp only [placeValue] at heq
      apply congrArg Sum.inl
      apply Fin.ext
      split_ifs at heq <;> omega
    | inr u =>
      have hu := u.isLt
      simp only [placeValue] at heq
      split_ifs at heq <;> omega
  | inr t =>
    cases b with
    | inl j =>
      have hj : j.val < n k := j.isLt
      have ht := t.isLt
      simp only [placeValue] at heq
      split_ifs at heq <;> omega
    | inr u =>
      have ht := t.isLt
      have hu := u.isLt
      apply congrArg Sum.inr
      apply Fin.ext
      simp only [placeValue] at heq
      split_ifs at heq <;> omega

private noncomputable def placeEquiv (k : ℕ) : Extended k ≃ Index (k + 1) :=
  Equiv.ofBijective (place k) <|
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨place_injective k, by
      simp [Fintype.card_sum]
      omega⟩

private def extendedAdj (k : ℕ) : Extended k → Extended k → Prop
  | .inl i, .inl j => Adj i j
  | .inr t, .inl i =>
    if t.val = 0 then Adj (cyc 0) i
    else if t.val = 1 then Adj (cyc (d k)) i
    else 1 ≤ i.val ∧ i.val < d k
  | .inl i, .inr t =>
    if t.val = 0 then Adj (cyc 0) i
    else if t.val = 1 then Adj (cyc (d k)) i
    else 1 ≤ i.val ∧ i.val < d k
  | .inr t, .inr u => (t.val = 2 ∧ u.val ≠ 2) ∨ (u.val = 2 ∧ t.val ≠ 2)

set_option maxHeartbeats 10000000 in
private theorem place_adj (k : ℕ) (a b : Extended k)
    (h : Adj (place k a) (place k b)) : extendedAdj k a b := by
  have hn := order_relation k
  have hd : 0 < d k := Nat.succ_pos k
  have hd' : d (k + 1) = d k + 1 := rfl
  rw [adj_iff_linear] at h
  change d (k + 1) ≤ max (placeValue k a) (placeValue k b) -
      min (placeValue k a) (placeValue k b) ∧
      max (placeValue k a) (placeValue k b) -
      min (placeValue k a) (placeValue k b) < 2 * d (k + 1) at h
  rw [hd'] at h
  cases a with
  | inl i =>
    have hi : i.val < n k := i.isLt
    cases b with
    | inl j =>
      have hj : j.val < n k := j.isLt
      change Adj i j
      rw [adj_iff_linear]
      simp only [placeValue] at h
      split_ifs at h <;> omega
    | inr u =>
      have hzero : (cyc 0 : Index k).val = 0 := val_cyc (by omega)
      have hdegree : (cyc (d k) : Index k).val = d k := val_cyc (by omega)
      have hu := u.isLt
      simp only [placeValue, extendedAdj, adj_iff_linear, hzero, hdegree] at h ⊢
      split_ifs at h ⊢ <;> omega
  | inr t =>
    cases b with
    | inl j =>
      have hj : j.val < n k := j.isLt
      have hzero : (cyc 0 : Index k).val = 0 := val_cyc (by omega)
      have hdegree : (cyc (d k) : Index k).val = d k := val_cyc (by omega)
      have ht := t.isLt
      simp only [placeValue, extendedAdj, adj_iff_linear, hzero, hdegree] at h ⊢
      split_ifs at h ⊢ <;> omega
    | inr u =>
      have ht := t.isLt
      have hu := u.isLt
      simp only [placeValue, extendedAdj] at h ⊢
      split_ifs at h <;> omega

private theorem Copy.enlarge_of_short_twins_at {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) (ht : G.CliqueFree 3) (hh : NoHexagon G) (hsat : Saturated G)
    {x y : V} (hx : H.Twin x (cyc 0)) (hy : H.Twin y (cyc (d k))) (hxy : ¬ G.Adj x y) :
    Nonempty (Copy G (k + 1)) := by
  classical
  have hsize := order_relation k
  have hd : 0 < d k := Nat.succ_pos k
  have h0d : Adj (cyc 0 : Index k) (cyc (d k)) := by
    rw [adj_forward_cyc (by omega) (by omega) (by omega)]
    omega
  have hne := H.twin_distinct_of_adj_at hx hy h0d
  obtain ⟨r, hxr, hyr⟩ := hsat x y hne hxy
  have hn_x (i : Index k) : x ≠ H.vertex i := by
    intro he
    have hadj := (hx _).2 h0d
    rw [he] at hadj
    have hyx := (hy i).2 (adj_symm ((H.adj_iff _ _).1 hadj))
    rw [← he] at hyx
    exact hxy hyx.symm
  have hn_y (i : Index k) : y ≠ H.vertex i := by
    intro he
    have hadj := (hy _).2 (adj_symm h0d)
    rw [he] at hadj
    have hxy' := (hx i).2 (adj_symm ((H.adj_iff _ _).1 hadj))
    rw [← he] at hxy'
    exact hxy hxy'
  have hn_r (i : Index k) : r ≠ H.vertex i := by
    intro he
    have hxi : G.Adj x (H.vertex i) := by rwa [← he]
    have hyi : G.Adj y (H.vertex i) := by rwa [← he]
    exact triangle_contra ht ((H.adj_iff _ _).2 h0d)
      ((H.adj_iff _ _).2 ((hy i).1 hyi)) ((H.adj_iff _ _).2 ((hx i).1 hxi)).symm
  let v : Extended k → V := Sum.elim H.vertex ![x, y, r]
  have hv_inj : Function.Injective v := by
    intro a b he
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (H.injective he)
      | inr u =>
        fin_cases u
        · exact False.elim (hn_x i he.symm)
        · exact False.elim (hn_y i he.symm)
        · exact False.elim (hn_r i he.symm)
    | inr t =>
      cases b with
      | inl j =>
        fin_cases t
        · exact False.elim (hn_x j he)
        · exact False.elim (hn_y j he)
        · exact False.elim (hn_r j he)
      | inr u =>
        fin_cases t <;> fin_cases u <;> simp [v] at he ⊢ <;>
          exact False.elim (by first
            | exact hne he
            | exact hne he.symm
            | exact hxr.ne he
            | exact hxr.ne he.symm
            | exact hyr.ne he
            | exact hyr.ne he.symm)
  have hrv (i : Index k) (hi : 1 ≤ i.val ∧ i.val < d k) : G.Adj r (H.vertex i) := by
    simpa only [cyc_val] using H.short_common_edges_at hh hx hy hxy hxr hyr hi.1 hi.2
  have hve (a b : Extended k) (he : extendedAdj k a b) : G.Adj (v a) (v b) := by
    cases a with
    | inl i =>
      cases b with
      | inl j => exact (H.adj_iff _ _).2 he
      | inr u =>
        fin_cases u <;> norm_num [extendedAdj] at he
        · exact ((hx i).2 he).symm
        · exact ((hy i).2 he).symm
        · exact (hrv i ⟨he.1, Nat.lt_succ_of_le he.2⟩).symm
    | inr t =>
      cases b with
      | inl j =>
        fin_cases t <;> norm_num [extendedAdj] at he
        · exact (hx j).2 he
        · exact (hy j).2 he
        · exact hrv j ⟨he.1, Nat.lt_succ_of_le he.2⟩
      | inr u =>
        fin_cases t <;> fin_cases u <;> norm_num [extendedAdj] at he
        · exact hxr
        · exact hyr
        · exact hxr.symm
        · exact hyr.symm
  let e := placeEquiv k
  refine ⟨copy_of_forward ht (v ∘ e.symm) (hv_inj.comp e.symm.injective) ?_⟩
  intro i j he
  apply hve
  apply place_adj k
  change Adj (e (e.symm i)) (e (e.symm j))
  simpa only [Equiv.apply_symm_apply] using he

private theorem adj_reverse_diff {k : ℕ} {i j : Index k} (ha : Adj i j) :
    (i - j).val = n k - (j - i).val := by
  have hij : i ≠ j := by
    intro he
    subst j
    have hf := ha.1
    rw [sub_self, Fin.val_zero] at hf
    have hd : 0 < d k := Nat.succ_pos k
    omega
  by_cases hlt : i.val < j.val
  · rw [val_sub_of_le hlt.le, val_sub_of_lt hlt]
  · have hgt : j.val < i.val := by
      by_contra! hf
      exact hij (Fin.ext (by omega))
    rw [val_sub_of_le hgt.le, val_sub_of_lt hgt]
    have hi : i.val < n k := i.isLt
    omega

private theorem Copy.twin_rotate {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) (r : Index k) {x : V} {i : Index k} (hx : H.Twin x i) :
    (H.rotate r).Twin x (i - r) := by
  intro j
  change G.Adj x (H.vertex (j + r)) ↔ Adj (i - r) j
  have h := adj_add_right (i - r) j r
  rw [sub_add_cancel] at h
  exact (hx (j + r)).trans h

/-- Relative twins of adjacent template vertices must be adjacent whenever
the next larger template is absent. -/
theorem Copy.twin_edge_of_no_next {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) (ht : G.CliqueFree 3) (hh : NoHexagon G) (hsat : Saturated G)
    (hn : ¬ Nonempty (Copy G (k + 1))) {x y : V} {i j : Index k}
    (hx : H.Twin x i) (hy : H.Twin y j) (ha : Adj i j) : G.Adj x y := by
  have hsize := order_relation k
  have hd : 0 < d k := Nat.succ_pos k
  have hshort {x y : V} {i j : Index k} (hxr : H.Twin x i) (hyr : H.Twin y j)
      (hij : (j - i).val = d k) : G.Adj x y := by
    by_contra hxy
    have hx0 := H.twin_rotate i hxr
    have hyD := H.twin_rotate i hyr
    rw [sub_self] at hx0
    have h0 : (cyc 0 : Index k) = 0 := Fin.ext (by simp [cyc])
    rw [← h0] at hx0
    have hval : j - i = cyc (d k) := by rw [← hij, cyc_val]
    rw [hval] at hyD
    exact hn ((H.rotate i).enlarge_of_short_twins_at ht hh hsat hx0 hyD hxy)
  by_cases hs : (j - i).val = d k
  · exact hshort hx hy hs
  by_cases hs' : (j - i).val = 2 * d k - 1
  · have hrev := adj_reverse_diff ha
    exact (hshort hy hx (by omega)).symm
  let t := (j - i).val - d k
  have ht₁ : 1 ≤ t := by have := ha.1; dsimp [t]; omega
  have ht₂ : t + 2 ≤ d k := by have := ha.2; dsimp [t]; omega
  have hx0 := H.twin_rotate i hx
  have hy' := H.twin_rotate i hy
  have h0 : (cyc 0 : Index k) = 0 := Fin.ext (by simp [cyc])
  rw [sub_self, ← h0] at hx0
  have hval : j - i = cyc (d k + t) := by
    have hv : d k + t = (j - i).val := by have := ha.1; dsimp [t]; omega
    rw [hv, cyc_val]
  rw [hval] at hy'
  exact (H.rotate i).long_twins_at ht hh hsat t ht₁ ht₂ hx0 hy'

private theorem adj_irrefl {k : ℕ} (i : Index k) : ¬ Adj i i := by
  simp [Adj, d]

private theorem template_twinFree {k : ℕ} {i j : Index k}
    (heq : ∀ z, Adj i z ↔ Adj j z) : i = j := by
  have hsize := order_relation k
  have hd : 0 < d k := Nat.succ_pos k
  let z := i + (cyc (d k) : Index k)
  have hdi : z - i = cyc (d k) := by dsimp [z]; abel
  have hdv := val_cyc (k := k) (i := d k) (by omega)
  have hzi : Adj i z := by
    rw [Adj, hdi, hdv]
    omega
  have hz : Adj j z := (heq z).1 hzi
  have hpred (a : Index k) (hv : 0 < (z - a).val) :
      ((z - 1) - a).val = (z - a).val - 1 := by
    rw [show z - 1 - a = z - a - 1 by abel]
    apply Fin.val_sub_one_of_ne_zero
    intro hh
    rw [hh, Fin.val_zero] at hv
    omega
  have hn : ¬ Adj i (z - 1) := by
    rw [Adj, hpred i (by rw [hdi, hdv]; omega), hdi, hdv]
    omega
  have hnj := fun hj => hn ((heq (z - 1)).2 hj)
  have hval : (z - j).val = d k := by
    by_contra hne
    apply hnj
    rw [Adj, hpred j (by have := hz.1; omega)]
    have hlo := hz.1
    have hhi := hz.2
    omega
  have hv : z - j = z - i := Fin.ext (by rw [hval, hdi, hdv])
  exact (sub_right_inj.mp hv).symm

private noncomputable def Copy.replace {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) (i : Index k) (x : V) (hx : H.Twin x i)
    (hnew : ∀ j, x ≠ H.vertex j) : Copy G k where
  vertex j := if j = i then x else H.vertex j
  injective := by
    intro a b h
    by_cases ha : a = i <;> by_cases hb : b = i
    · exact ha.trans hb.symm
    · exact False.elim (hnew b (by simpa [ha, hb] using h))
    · exact False.elim (hnew a (by simpa [ha, hb] using h.symm))
    · exact H.injective (by simpa [ha, hb] using h)
  adj_iff a b := by
    by_cases ha : a = i <;> by_cases hb : b = i
    · simp [ha, hb, adj_irrefl]
    · simpa [ha, hb] using hx b
    · rw [if_neg ha, if_pos hb, G.adj_comm]
      exact (hx a).trans (by rw [hb]; exact ⟨adj_symm, adj_symm⟩)
    · simp [ha, hb, H.adj_iff]

private theorem Copy.twin_original_of_replaced {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) (ht : G.CliqueFree 3) (hh : NoHexagon G) (hsat : Saturated G)
    (hn : ¬ Nonempty (Copy G (k + 1))) {j i : Index k} (_hij : i ≠ j)
    {q x : V} (hx : H.Twin x j) (hnew : ∀ u, x ≠ H.vertex u)
    (hq : (H.replace j x hx hnew).Twin q i) : H.Twin q i := by
  let H' := H.replace j x hx hnew
  have hOldTwin : H'.Twin (H.vertex j) j := by
    intro u
    by_cases hu : u = j
    · subst u
      have hnx : ¬ G.Adj (H.vertex j) x := fun ha => adj_irrefl j ((hx j).1 ha.symm)
      simp [H', Copy.replace, hnx, adj_irrefl]
    · simpa [H', Copy.replace, hu] using H.adj_iff j u
  intro u
  by_cases hu : u = j
  · subst u
    constructor
    · intro hqj
      by_contra hnot
      obtain ⟨v, hiv, hjv⟩ := template_common_neighbor i j hnot
      have hne : v ≠ j := fun he => adj_irrefl j (he ▸ hjv)
      have hqv := (hq v).2 hiv
      change G.Adj q (H'.vertex v) at hqv
      have hEq : H'.vertex v = H.vertex v := by simp [H', Copy.replace, hne]
      rw [hEq] at hqv
      exact triangle_contra ht hqj ((H.adj_iff _ _).2 hjv) hqv.symm
    · intro hij'
      exact H'.twin_edge_of_no_next ht hh hsat hn hq hOldTwin hij'
  · simpa [Copy.replace, hu] using hq u

private theorem exists_boundary {k : ℕ} {P : Index k → Prop}
    (hyes : ∃ i, P i) (hno : ∃ i, ¬ P i) : ∃ i, P i ∧ ¬ P (i - 1) := by
  by_contra! h
  obtain ⟨i, hi⟩ := hyes
  obtain ⟨j, hj⟩ := hno
  have hall (m : ℕ) : P (i - cyc m) := by
    induction m with
    | zero => simpa [cyc] using hi
    | succ m hm =>
      have hn : i - (cyc (m + 1) : Index k) = i - cyc m - 1 := by
        rw [cyc_add]
        have h1 : (cyc 1 : Index k) = 1 := rfl
        rw [h1]
        abel
      rw [hn]
      exact h _ hm
  have hn : i - cyc (i - j).val = j := by rw [cyc_val]; abel
  exact hj (hn ▸ hall (i - j).val)

private theorem Copy.exists_twin_of_neighbor_at {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) (hk : 1 ≤ k) (ht : G.CliqueFree 3) (hh : NoHexagon G) (hsat : Saturated G)
    (hn : ¬ Nonempty (Copy G (k + 1))) (q : V)
    (hyes : G.Adj q (H.vertex (cyc (d k)))) (hno : ¬ G.Adj q (H.vertex (cyc (d k - 1)))) :
    ∃ i, H.Twin q i := by
  classical
  have hsize := order_relation k
  have hd : 2 ≤ d k := Nat.succ_le_succ hk
  let i₀ : Index k := cyc 0
  let i₁ : Index k := cyc (d k - 1)
  let i₂ : Index k := cyc (d k)
  let i₃ : Index k := cyc (2 * d k - 1)
  have v₀ : i₀.val = 0 := val_cyc (by omega)
  have v₁ : i₁.val = d k - 1 := val_cyc (by omega)
  have v₂ : i₂.val = d k := val_cyc (by omega)
  have v₃ : i₃.val = 2 * d k - 1 := val_cyc (by omega)
  have h02 : G.Adj (H.vertex i₀) (H.vertex i₂) :=
    (H.adjForward (by omega) (by omega) (by omega)).2 (by omega)
  have h03 : G.Adj (H.vertex i₀) (H.vertex i₃) :=
    (H.adjForward (by omega) (by omega) (by omega)).2 (by omega)
  have h13 : G.Adj (H.vertex i₁) (H.vertex i₃) :=
    (H.adjForward (by omega) (by omega) (by omega)).2 (by omega)
  have h01 : ¬ G.Adj (H.vertex i₀) (H.vertex i₁) := by
    rw [H.adjForward (by omega) (by omega) (by omega)]
    omega
  have h12 : ¬ G.Adj (H.vertex i₁) (H.vertex i₂) := by
    rw [H.adjForward (by omega) (by omega) (by omega)]
    omega
  have h23 : ¬ G.Adj (H.vertex i₂) (H.vertex i₃) := by
    rw [H.adjForward (by omega) (by omega) (by omega)]
    omega
  have hneq : q ≠ H.vertex i₁ := fun he => h12 (he ▸ hyes)
  have hL0 : i₀ - cyc (d k) = i₃ := by
    apply Fin.ext
    rw [val_sub_of_lt (by omega : i₀.val < (cyc (d k) : Index k).val), v₀, v₂, v₃]
    omega
  have hR0 : i₀ + cyc (d k) = i₂ := by simp [i₀, i₂, cyc]
  by_cases hq3 : G.Adj q (H.vertex i₃)
  · exact ⟨i₀, H.twin_of_short_neighbors hk ht hh q i₀ (by rwa [hL0]) (by rwa [hR0])⟩
  obtain ⟨z, hqz, h1z⟩ := hsat q (H.vertex i₁) hneq hno
  have hz0 : G.Adj z (H.vertex i₀) := by
    by_contra hneg
    apply noHex_cycle hh hqz.symm hyes h02.symm h03 h13.symm h1z
    · exact ⟨fun he => h01 (he ▸ h1z.symm), hneg⟩
    · exact ⟨fun he => h23 (he ▸ hyes.symm), hq3⟩
    · exact ⟨fun he => by
        have hv := congrArg Fin.val (H.injective he)
        omega, fun he => h12 he.symm⟩
  have hL3 : i₃ - cyc (d k) = i₁ := by
    apply Fin.ext
    rw [val_sub_of_le (by omega : (cyc (d k) : Index k).val ≤ i₃.val), v₃, v₂, v₁]
    omega
  have hR3 : i₃ + cyc (d k) = i₀ := by
    dsimp [i₃, i₀]
    rw [← cyc_add, (show 2 * d k - 1 + d k = n k by omega)]
    apply Fin.ext
    simp [cyc]
  have hzt : H.Twin z i₃ := H.twin_of_short_neighbors hk ht hh z i₃
    (by rw [hL3]; exact h1z.symm) (by rwa [hR3])
  have hnew (j : Index k) : z ≠ H.vertex j := by
    intro he
    have htt (a : Index k) : Adj i₃ a ↔ Adj j a := by
      have hab := hzt a
      rw [he, H.adj_iff] at hab
      exact hab.symm
    have hej : i₃ = j := template_twinFree htt
    rw [← hej] at he
    exact hq3 (he ▸ hqz)
  let H' := H.replace i₃ z hzt hnew
  have hq2' : G.Adj q (H'.vertex i₂) := by
    have hneq : i₂ ≠ i₃ := fun he => by have hv := congrArg Fin.val he; omega
    simpa [H', Copy.replace, hneq] using hyes
  have hq3' : G.Adj q (H'.vertex i₃) := by
    simpa [H', Copy.replace] using hqz
  have hi : i₀ ≠ i₃ := fun he => by have hv := congrArg Fin.val he; omega
  exact ⟨i₀, H.twin_original_of_replaced ht hh hsat hn hi hzt hnew
    (H'.twin_of_short_neighbors hk ht hh q i₀ (by rwa [hL0]) (by rwa [hR0]))⟩

private theorem Copy.exists_twin_of_neighbor {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) (ht : G.CliqueFree 3) (hh : NoHexagon G) (hsat : Saturated G)
    (hn : ¬ Nonempty (Copy G (k + 1))) (q : V) (hyes : ∃ i, G.Adj q (H.vertex i)) :
    ∃ i, H.Twin q i := by
  by_cases hk : 1 ≤ k
  · have hsize := order_relation k
    have hd : 2 ≤ d k := Nat.succ_le_succ hk
    have h02 : G.Adj (H.vertex (cyc 0)) (H.vertex (cyc (d k))) :=
      (H.adjForward (by omega) (by omega) (by omega)).2 (by omega)
    have hno : ∃ i, ¬ G.Adj q (H.vertex i) := by
      by_contra! hall
      exact triangle_contra ht (hall (cyc 0)) h02 (hall (cyc (d k))).symm
    obtain ⟨i, hi₁, hi₂⟩ := exists_boundary hyes hno
    let r := i - (cyc (d k) : Index k)
    have h₁ : cyc (d k) + r = i := by dsimp [r]; abel
    have h₂ : cyc (d k - 1) + r = i - 1 := by
      have hc : (cyc (d k - 1) : Index k) + 1 = cyc (d k) := by
        rw [show (1 : Index k) = cyc 1 from rfl, ← cyc_add,
          show d k - 1 + 1 = d k by omega]
      rw [← h₁, ← hc]
      abel
    obtain ⟨j, hj⟩ := (H.rotate r).exists_twin_of_neighbor_at hk ht hh hsat hn q
      (show G.Adj q (H.vertex (cyc (d k) + r)) by rwa [h₁])
      (show ¬ G.Adj q (H.vertex (cyc (d k - 1) + r)) by rwa [h₂])
    refine ⟨j + r, ?_⟩
    intro u
    have hju := hj (u - r)
    change G.Adj q (H.vertex (u - r + r)) ↔ Adj j (u - r) at hju
    have hr := adj_add_right j (u - r) r
    rw [sub_add_cancel] at hr hju
    exact hju.trans hr.symm
  · have he : k = 0 := by omega
    subst k
    have hadj : Adj (0 : Index 0) 1 := by unfold Adj; decide
    have hadj' := (H.adj_iff _ _).2 hadj
    have ha : ∀ u : Index 0, G.Adj q (H.vertex u) →
        H.Twin q (u + 1) := by
      intro u hu j
      fin_cases u <;> fin_cases j
      · exact iff_of_true hu (adj_symm hadj)
      · exact iff_of_false
          (fun ha : G.Adj q (H.vertex 1) => triangle_contra ht hu hadj' ha.symm)
          (adj_irrefl _)
      · exact iff_of_false (fun ha => triangle_contra ht ha hadj' hu.symm) (adj_irrefl _)
      · exact iff_of_true hu hadj
    obtain ⟨i, hi⟩ := hyes
    exact ⟨i + 1, ha i hi⟩

private theorem Copy.all_twins_of_no_next {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (H : Copy G k) (ht : G.CliqueFree 3) (hh : NoHexagon G) (hsat : Saturated G)
    (hn : ¬ Nonempty (Copy G (k + 1))) (q : V) : ∃ i, H.Twin q i := by
  classical
  by_cases hyes : ∃ i, G.Adj q (H.vertex i)
  · exact H.exists_twin_of_neighbor ht hh hsat hn q hyes
  have hsize := order_relation k
  have hd : 0 < d k := Nat.succ_pos k
  have h02 : G.Adj (H.vertex (cyc 0)) (H.vertex (cyc (d k))) :=
    (H.adjForward (by omega) (by omega) (by omega)).2 (by omega)
  have hneq : q ≠ H.vertex (cyc 0) := by
    intro he
    exact hyes ⟨cyc (d k), he.symm ▸ h02⟩
  obtain ⟨z, hqz, h0z⟩ := hsat q (H.vertex (cyc 0)) hneq (fun ha => hyes ⟨cyc 0, ha⟩)
  obtain ⟨j, hzt⟩ := H.exists_twin_of_neighbor ht hh hsat hn z ⟨cyc 0, h0z.symm⟩
  have hnew (i : Index k) : z ≠ H.vertex i := fun he => hyes ⟨i, he ▸ hqz⟩
  let H' := H.replace j z hzt hnew
  have hqj : G.Adj q (H'.vertex j) := by simpa [H', Copy.replace] using hqz
  obtain ⟨i, hq⟩ := H'.exists_twin_of_neighbor ht hh hsat hn q ⟨j, hqj⟩
  have hij : i ≠ j := by
    intro he
    have h := (hq j).1 hqj
    rw [he] at h
    exact adj_irrefl j h
  exact ⟨i, H.twin_original_of_replaced ht hh hsat hn hij hzt hnew hq⟩

private theorem exists_copy_zero {V : Type*} {G : SimpleGraph V} (ht : G.CliqueFree 3)
    {x y : V} (hxy : G.Adj x y) : Nonempty (Copy G 0) := by
  let f : Index 0 → V := ![x, y]
  have hAdj₀ : ¬ Adj (0 : Index 0) 0 := adj_irrefl _
  have hAdj₁ : ¬ Adj (1 : Index 0) 1 := adj_irrefl _
  refine ⟨copy_of_forward ht f ?_ ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [f] at h ⊢ <;>
      first | exact False.elim (hxy.ne h) | exact False.elim (hxy.ne h.symm)
  · intro i j h
    fin_cases i <;> fin_cases j
    · exact (hAdj₀ h).elim
    · exact hxy
    · exact hxy.symm
    · exact (hAdj₁ h).elim

/-- A maximal triangle-free graph with no induced hexagon is an Andrásfai
blow-up. This is the forward direction of Łuczak, Polcyn and Reiher,
Proposition 3.7. -/
theorem andrasfai_blowup_of_no_hexagon {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (hh : NoHexagon G) (hsat : Saturated G)
    (hne : ∃ x y : V, x ≠ y) :
    ∃ k : ℕ, ∃ f : V → Index k, Function.Surjective f ∧
      ∀ x y, G.Adj x y ↔ Adj (f x) (f y) := by
  classical
  obtain ⟨x, y, hxy⟩ := hne
  have hbase : Nonempty (Copy G 0) := by
    by_cases he : G.Adj x y
    · exact exists_copy_zero ht he
    · obtain ⟨z, hxz, _⟩ := hsat x y hxy he
      exact exists_copy_zero ht hxz
  let P := fun k : ℕ => Nonempty (Copy G k)
  let upper := Fintype.card V
  let k := Nat.findGreatest P upper
  have hk : P k := Nat.findGreatest_spec (Nat.zero_le upper) hbase
  obtain ⟨H⟩ := hk
  have hn : ¬ Nonempty (Copy G (k + 1)) := by
    rintro ⟨H'⟩
    have hcard := Fintype.card_le_of_injective _ H'.injective
    have hk_le : k + 1 ≤ upper := by
      simp [upper, Index] at hcard ⊢
      omega
    have hle : k + 1 ≤ k := Nat.le_findGreatest hk_le ⟨H'⟩
    omega
  choose f hf using H.all_twins_of_no_next ht hh hsat hn
  refine ⟨k, f, ?_, ?_⟩
  · intro i
    refine ⟨H.vertex i, template_twinFree ?_⟩
    intro j
    exact (hf (H.vertex i) j).symm.trans (H.adj_iff i j)
  · intro u v
    refine ⟨?_, H.twin_edge_of_no_next ht hh hsat hn (hf u) (hf v)⟩
    intro huv
    by_contra hnot
    obtain ⟨z, huz, hvz⟩ := template_common_neighbor (f u) (f v) hnot
    exact triangle_contra ht huv ((hf v z).2 hvz) ((hf u z).2 huz).symm

end Erdos23Catalogue.AndrasfaiStructure
