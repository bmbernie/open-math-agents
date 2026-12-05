import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
Conditional proof of the 25-vertex case of Erdős Problem 23.

The two-vertex reduction and catalogue checks are from @econman-aristotle's
Left to Solve notes #778123, #778139, #778157 and #778177.
The final theorem connects those lemmas to the exact upstream statement.
-/


/-! The two-vertex deletion part of the BCL/McKay proof for 25 vertices.
`from_sources` exposes (rather than axiomatizes) the two unformalized inputs.
Counts in `mass` and `loss` count each undirected edge twice. -/
namespace N5Reduction
open Finset SimpleGraph
open scoped Classical
abbrev V := Fin 25
abbrev Col := V → Fin 2
noncomputable def w (G : SimpleGraph V) (i j : V) : ℕ := if G.Adj i j then 1 else 0
def total (a : V → V → ℕ) (U : Finset V) := ∑ i ∈ U, ∑ j ∈ U, a i j
noncomputable def mass (G : SimpleGraph V) := total (w G)
noncomputable def mono (G : SimpleGraph V) (c : Col) (i j : V) : ℕ :=
  if c i = c j then w G i j else 0
noncomputable def loss (G : SimpleGraph V) (c : Col) := total (mono G c)

theorem decompose (a : V → V → ℕ) (sym : ∀ i j, a i j = a j i)
    (diag : ∀ i, a i i = 0) (U : Finset V) {x : V} (hx : x ∈ U) :
    total a U = total a (U.erase x) + 2 * (∑ j ∈ U.erase x, a x j) := by
  have h := Finset.insert_erase hx
  let B := U.erase x
  have hn : x ∉ B := Finset.notMem_erase x U
  change total a U = total a B + 2 * ∑ j ∈ B, a x j
  calc total a U = total a (insert x B) := congrArg (total a) h.symm
       _ = _ := by
         simp only [total, sum_insert hn, diag, zero_add, sum_add_distrib]
         conv_lhs => enter [2, 1, 2, i]; rw [sym i x]
         rw [two_mul]; ac_rfl

private theorem ws (G : SimpleGraph V) (i j : V) : w G i j = w G j i := by
  simp [w, G.adj_comm i j]
private theorem wd (G : SimpleGraph V) (i : V) : w G i i = 0 := by simp [w]
private theorem ms (G : SimpleGraph V) (c : Col) (i j : V) : mono G c i j = mono G c j i := by
  simp [mono, eq_comm (a := c i) (b := c j), ws G i j]
private theorem md (G : SimpleGraph V) (c : Col) (i : V) : mono G c i i = 0 := by simp [mono, wd]

noncomputable def degreeOn (G : SimpleGraph V) (U : Finset V) (x : V) := ∑ j ∈ U, w G x j
private theorem degree_erase (G : SimpleGraph V) (U : Finset V) {x : V} (hx : x ∈ U) :
    degreeOn G U x = ∑ j ∈ U.erase x, w G x j := by
  simpa [degreeOn, wd] using (sum_erase_add _ (fun j => w G x j) hx).symm

theorem small_vertex (G : SimpleGraph V) (U : Finset V) (b : ℕ)
    (h : mass G U < U.card * (b+1)) : ∃ x ∈ U, degreeOn G U x ≤ b := by
  by_contra! bad
  have H := sum_le_sum (s := U) (f := fun _ => b+1) (g := degreeOn G U)
    (fun x hx => bad x hx)
  simp only [sum_const, smul_eq_mul] at H
  change U.card * (b+1) ≤ mass G U at H
  omega

/-- On reinsertion, the better of the two colors costs at most floor(degree/2) edges. -/
theorem reinsert (G : SimpleGraph V) (U : Finset V) {x : V} (hx : x ∈ U) (c : Col) :
    ∃ c' : Col, loss G c' U ≤ loss G c (U.erase x) + 2 * (degreeOn G U x / 2) := by
  classical
  let B := U.erase x
  let atColor (t : Fin 2) := Function.update c x t
  let cost (t : Fin 2) := ∑ j ∈ B, if t = c j then w G x j else 0
  have costSum : cost 0 + cost 1 = degreeOn G U x := by
    rw [degree_erase G U hx]
    unfold cost
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have hj : c j = 0 ∨ c j = 1 := by omega
    rcases hj with hj | hj <;> simp [hj]
  have eqn (t : Fin 2) : loss G (atColor t) U = loss G c B + 2 * cost t := by
    rw [loss, decompose _ (ms G _) (md G _) U hx]
    have same : total (mono G (atColor t)) B = loss G c B := by
      unfold total loss
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      simp [mono, atColor, Function.update_of_ne (mem_erase.1 hi).1, Function.update_of_ne (mem_erase.1 hj).1]
    have sides : (∑ j ∈ B, mono G (atColor t) x j) = cost t := by
      apply sum_congr rfl
      intro j hj
      simp [atColor, mono, Function.update_of_ne (mem_erase.1 hj).1]
    change total (mono G (atColor t)) B + 2 * (∑ j ∈ B, mono G (atColor t) x j) = _
    rw [same, sides]
  change ∃ c', loss G c' U ≤ loss G c B + 2 * (degreeOn G U x / 2)
  by_cases h : cost 0 ≤ cost 1
  · exact ⟨atColor 0, by rw [eqn]; omega⟩
  · exact ⟨atColor 1, by rw [eqn]; omega⟩

/-- The sparse part reduced to the precise 23-vertex census statement needed. -/
theorem sparse (G : SimpleGraph V) (h : mass G univ ≤ 198)
    (cat : ∀ U : Finset V, U.card = 23 → mass G U ≤ 198 → ∃ c, loss G c U ≤ 38) :
    ∃ c, loss G c univ ≤ 50 := by
  classical
  obtain ⟨x,hx,dx⟩ := small_vertex G univ 7 (by simp; omega)
  let A := (univ : Finset V).erase x
  have hA : A.card = 24 := by simp [A, card_erase_of_mem hx]
  have mA : mass G univ = mass G A + 2 * degreeOn G univ x := by
    rw [degree_erase G _ hx]; exact decompose _ (ws G) (wd G) _ hx
  have second : ∃ y ∈ A, degreeOn G A y / 2 + degreeOn G univ x / 2 ≤ 6 := by
    by_cases small : degreeOn G univ x ≤ 3
    · obtain ⟨y,hy,dy⟩ := small_vertex G A 8 (by rw [hA]; omega)
      exact ⟨y,hy,by omega⟩
    · obtain ⟨y,hy,dy⟩ := small_vertex G A 7 (by rw [hA]; omega)
      exact ⟨y,hy,by omega⟩
  obtain ⟨y,hy,budget⟩ := second
  have mB := decompose _ (ws G) (wd G) A hy
  change mass G A = mass G (A.erase y) + _ at mB
  obtain ⟨c,hc⟩ := cat (A.erase y) (by rw [card_erase_of_mem hy,hA]) (by omega)
  obtain ⟨c₁,h₁⟩ := reinsert G A hy c
  obtain ⟨c₂,h₂⟩ := reinsert G univ hx c₁
  change loss G c₂ univ ≤ loss G c₁ A + _ at h₂
  exact ⟨c₂, by omega⟩

private noncomputable def cut (G : SimpleGraph V) (c : Col) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ c i ≠ c j
  symm := ⟨fun _ _ h => ⟨h.1.symm,Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private theorem orderedEdges (G : SimpleGraph V) : mass G univ = 2 * G.edgeFinset.card := by
  classical
  rw [G.two_mul_card_edgeFinset, Finset.card_filter, mass, total, ← Finset.sum_product']
  rfl

theorem realize (G : SimpleGraph V) (c : Col) (h : loss G c univ ≤ 50) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  classical
  let H := cut G c
  have dc : ∀ i j, w (G \ H) i j = mono G c i j := by
    intro i j
    by_cases ha : G.Adj i j <;> by_cases hb : c i = c j <;> simp [H,cut,w,mono,ha,hb]
  have he := orderedEdges (G \ H)
  simp only [mass,total,dc] at he
  change (∑ i, ∑ j, mono G c i j) ≤ 50 at h
  refine ⟨H, fun _ _ h => h.1, ⟨⟨c, fun h => h.2⟩⟩, ?_⟩
  refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 2)
  refine le_trans (le_of_eq (Eq.trans ?_ he.symm)) h
  apply congrArg (fun T : Finset (Sym2 V) => 2 * T.card)
  apply Finset.ext
  intro e
  simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_sdiff, Set.mem_sdiff]

theorem from_sources
    (dense : ∀ G : SimpleGraph V, G.CliqueFree 3 → 100 ≤ G.edgeFinset.card → ∃ c, loss G c univ ≤ 50)
    (census : ∀ G : SimpleGraph V, G.CliqueFree 3 → ∀ U : Finset V, U.card = 23 →
        mass G U ≤ 198 → ∃ c, loss G c U ≤ 38)
    (G : SimpleGraph V) (ht : G.CliqueFree 3) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  by_cases h : 100 ≤ G.edgeFinset.card
  · obtain ⟨c,hc⟩ := dense G ht h; exact realize _ _ hc
  · obtain ⟨c,hc⟩ := sparse G (by rw [orderedEdges]; omega) (census G ht); exact realize _ _ hc

end N5Reduction


/-! Concrete graph6 checks for McKay's 23-vertex extremal catalogue.
The list is not claimed to be exhaustive by this file. -/
namespace N5Reduction
open Finset SimpleGraph
open scoped Classical

def word (k : Fin 6) : Nat := match k.val with
  | 0 => 0x10202010020f41e41e20f17c3ef87af8797c3c3ff007fe007fe003ff0000
  | 1 => 0x20004140a02802f02f0179fa1ff43bf439fa1c7d780faf00faf007d78000
  | 2 => 0x208000a0302304603981cdf8cff19bf199f8cc7dcc0fb980fb9807dcc000
  | 3 => 0x20810000681601c04381e3f877f0ebf0e9f8747de20fbc40fbc407de2000
  | 4 => 0x20810100801f03e03e01f1f83ff07bf079f83c7df00fbe00fbe007df0000
  | _ => 0x34803ad970f000000000000000107fe0ffa0ff907fc3e1f07c3e07c3e03e1f000

def weightNat (k : Fin 6) (i j : Nat) : Nat :=
  let hi := max i j
  let pos := hi * (hi-1) / 2 + min i j
  if i ≠ j ∧ (word k).testBit (257 - pos) = true then 1 else 0

def weight (k : Fin 6) (i j : Fin 23) := weightNat k i.val j.val
def rowMass (k : Fin 6) : Nat := ∑ i, ∑ j, weight k i j

private def acc (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => acc f n + f n

private theorem sum_acc (n : Nat) (f : Nat → Nat) : (∑ i : Fin n, f i.val) = acc f n := by
  induction n with
  | zero => simp [acc]
  | succ n ih => rw [Fin.sum_univ_castSucc]; exact congrArg (fun t => t + f n) ih

private theorem row_acc (k : Fin 6) : rowMass k = acc (fun i => acc (weightNat k i) 23) 23 := by
  unfold rowMass weight
  simp_rw [sum_acc]
  exact sum_acc 23 (fun i => acc (weightNat k i) 23)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem catalogue_edge_counts : ∀ k : Fin 6, rowMass k = 2 * (match k.val with
    | 0 => 104 | 1 => 103 | 2 => 102 | 3 => 101 | 4 => 105 | _ => 100) := by
  intro k
  rw [row_acc]
  fin_cases k <;> rfl

/-- Transfer the count through any relabeling of a listed induced graph. -/
theorem catalogue_mass (G : SimpleGraph V) (U : Finset V) (k : Fin 6)
    (e : Fin 23 ≃ ↥U) (iso : ∀ i j, w G (e i) (e j) = weight k i j) :
    mass G U = rowMass k := by
  classical
  have inner (i : Fin 23) : (∑ j, weight k i j) = ∑ v ∈ U, w G (e i) v := by
    simp_rw [← iso]
    exact (e.sum_comp (fun v => w G (e i) v)).trans (sum_coe_sort U _)
  symm
  unfold rowMass
  simp_rw [inner]
  exact (e.sum_comp (fun v => ∑ j ∈ U, w G v j)).trans
    (sum_coe_sort U (fun i : V => ∑ j ∈ U, w G i j))

/-- Here `coverage` is the substantive external census theorem, not an axiom.
For each 23-vertex induced subgraph it asks for a 19-edge cut or a catalogue isomorphism. -/
theorem from_dense_and_catalogue
    (dense : ∀ G : SimpleGraph V, G.CliqueFree 3 → 100 ≤ G.edgeFinset.card → ∃ c, loss G c univ ≤ 50)
    (coverage : ∀ G : SimpleGraph V, G.CliqueFree 3 → ∀ U : Finset V, U.card = 23 →
      (∃ c, loss G c U ≤ 38) ∨ ∃ k : Fin 6, ∃ e : Fin 23 ≃ ↥U,
        ∀ i j, w G (e i) (e j) = weight k i j)
    (G : SimpleGraph V) (ht : G.CliqueFree 3) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  apply from_sources dense _ G ht
  intro K hK U hU hM
  rcases coverage K hK U hU with cheap | ⟨k,e,iso⟩
  · exact cheap
  · have large : ∀ k : Fin 6, 200 ≤ 2 * (match k.val with
        | 0 => 104 | 1 => 103 | 2 => 102 | 3 => 101 | 4 => 105 | _ => 100) := by decide
    rw [catalogue_mass K U k e iso, catalogue_edge_counts] at hM
    have := large k
    omega
end N5Reduction

open Finset SimpleGraph N5Reduction

open scoped Classical in
/-- The exact upstream type follows from the dense cut theorem and catalogue coverage. -/
theorem erdos23_n5_of_dense_and_catalogue
    (dense : ∀ G : SimpleGraph V, G.CliqueFree 3 → 100 ≤ G.edgeFinset.card →
      ∃ c, loss G c univ ≤ 50)
    (coverage : ∀ G : SimpleGraph V, G.CliqueFree 3 → ∀ U : Finset V, U.card = 23 →
      (∃ c, loss G c U ≤ 38) ∨ ∃ k : Fin 6, ∃ e : Fin 23 ≃ ↥U,
        ∀ i j, w G (e i) (e j) = weight k i j) :
    ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 →
      ∃ (H : SimpleGraph (Fin 25)), H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 :=
  from_dense_and_catalogue dense coverage
