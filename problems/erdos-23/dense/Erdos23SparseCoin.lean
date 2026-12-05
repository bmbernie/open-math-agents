import Erdos23Dense
import FiniteFlagRows

/-! The 25-vertex cut bound for graphs with at most 60 edges. -/

open Finset SimpleGraph N5Reduction Erdos23Dense
open scoped Classical

namespace Erdos23SparseCoin

private theorem even_loss (G : SimpleGraph V) (c : Col) : 2 ∣ loss G c univ := by
  let H : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ c x = c y
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  have hh (x y : V) : mono G c x y = w H x y := by
    by_cases ha : G.Adj x y <;> by_cases hc : c x = c y <;> simp [w, mono, H, ha, hc]
  have he : loss G c univ = mass H univ := by simp [loss, total, mass, hh]
  rw [he,mass_univ]
  exact dvd_mul_right 2 _

private def toBool (x : Fin 2) : Bool := decide (x = 1)
private def toFin (x : Bool) : Fin 2 := if x then 1 else 0
private theorem toBool_inj : Function.Injective toBool := by decide +kernel
private theorem toFin_inj : Function.Injective toFin := by decide +kernel

private theorem extend_by_coins (G : SimpleGraph V)
    (S : Finset V) (c : Col) (hc : loss G c S = 0)
    (hbudget : 2 * G.edgeFinset.card ≤ mass G S + 102) :
    ∃ d, loss G d univ ≤ 50 := by
  classical
  by_contra! hbad
  let w' (i j : V) : ℤ := w G i j
  let fixed (i : V) : Option Bool := if i ∈ S then some (toBool (c i)) else none
  have hdiag (i : V) : w' i i = 0 := by simp [w',w]
  have hcut (k : V → Bool) :
      (52 : ℤ) ≤ ∑ i, ∑ j, if k i = k j then w' i j else 0 := by
    let d : Col := fun x => toFin (k x)
    have hd (i j : V) : (d i = d j) ↔ k i = k j := toFin_inj.eq_iff
    have he : (loss G d univ : ℤ) = ∑ i, ∑ j, if k i = k j then w' i j else 0 := by
      simp only [loss, total, mono, hd, w', Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
    rw [← he]
    have := hbad d
    have := even_loss G d
    omega
  have havg := Erdos23Finite.doubledExpectedWeight_bound fixed w' hdiag 52 hcut
  let E := Erdos23Finite.doubledExpectedWeight fixed w'
  change 104 ≤ ∑ i, ∑ j, E i j at havg
  have hmono (i : V) (hi : i ∈ S) (j : V) (hj : j ∈ S) : mono G c i j = 0 := by
    change (∑ i ∈ S, ∑ j ∈ S, mono G c i j) = 0 at hc
    exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hc i hi)) j hj
  have hp (i j : V) : E i j + (if i ∈ S then if j ∈ S then w' i j else 0 else 0) = w' i j := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · have hinj : toBool (c i) = toBool (c j) ↔ c i = c j := toBool_inj.eq_iff
      have hm := hmono i hi j hj
      by_cases hh : c i = c j
      · simp [mono,hh] at hm
        simp [E, fixed, Erdos23Finite.doubledExpectedWeight, hi, hj, hh, w', hm]
      · simp [E, fixed, Erdos23Finite.doubledExpectedWeight, hi, hj, hinj, hh]
    · simp [E, fixed, Erdos23Finite.doubledExpectedWeight, hi, hj]
    · simp [E, fixed, Erdos23Finite.doubledExpectedWeight, hi, hj]
    · simp [E, fixed, Erdos23Finite.doubledExpectedWeight, hi, hj]
  have H := sum_congr (s₁ := (univ : Finset V)) rfl
    (fun i _ => sum_congr (s₁ := (univ : Finset V)) rfl (fun j _ => hp i j))
  simp only [sum_add_distrib] at H
  simp_rw [← ite_sum_zero, ← sum_filter] at H
  have hm (T : Finset V) : (∑ i ∈ T, ∑ j ∈ T, w' i j) = (mass G T : ℤ) := by
    simp [mass,total,w']
  have hfilter : (univ.filter fun i : V => i ∈ S) = S := by simp
  rw [hfilter, hm, hm, mass_univ] at H
  omega

private theorem weight_neighborhood (G : SimpleGraph V) (S : Finset V) (x : V)
    (hs : G.neighborFinset x ⊆ S) :
    (∑ j ∈ S, w G x j) = G.degree x := by
  calc
    (∑ j ∈ S, w G x j) = (S.filter (G.Adj x)).card := by
      simp only [w, Finset.sum_boole, Nat.cast_id]
    _ = (G.neighborFinset x).card := by
      congr 1
      ext j
      rw [Finset.mem_filter, G.mem_neighborFinset]
      exact and_iff_right_of_imp (fun h => hs ((G.mem_neighborFinset x j).mpr h))
    _ = G.degree x := G.card_neighborFinset_eq_degree x

private theorem union_mass_lower (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    let S := G.neighborFinset u ∪ G.neighborFinset v
    2 * (G.degree u + G.degree v) ≤ mass G S + 2 := by
  let S := G.neighborFinset u ∪ G.neighborFinset v
  have hmemU : u ∈ S := mem_union_right _ ((G.mem_neighborFinset ..).mpr h.symm)
  have hmemV : v ∈ S := mem_union_left _ ((G.mem_neighborFinset ..).mpr h)
  have hwS (x y : V) : w G x y = w G y x := by simp [w, G.adj_comm x y]
  have hwD (x : V) : w G x x = 0 := by simp [w]
  have he1 := decompose (w G) hwS hwD S hmemU
  have hmemV' : v ∈ S.erase u := mem_erase.mpr ⟨h.ne.symm,hmemV⟩
  have he2 := decompose (w G) hwS hwD (S.erase u) hmemV'
  change mass G S = mass G (S.erase u) + 2 * (∑ j ∈ S.erase u, w G u j) at he1
  change mass G (S.erase u) = mass G ((S.erase u).erase v) +
    2 * (∑ j ∈ (S.erase u).erase v, w G v j) at he2
  have hu := sum_erase_add S (fun j => w G u j) hmemU
  rw [hwD, add_zero, weight_neighborhood G S u (subset_union_left)] at hu
  have hv := sum_erase_add (S.erase u) (fun j => w G v j) hmemV'
  rw [hwD, add_zero] at hv
  have hv1 := sum_erase_add S (fun j => w G v j) hmemU
  rw [show w G v u = 1 by simp [w,h.symm], weight_neighborhood G S v (subset_union_right)] at hv1
  change 2 * (G.degree u + G.degree v) ≤ mass G S + 2
  omega

private theorem exists_edge_deg (G : SimpleGraph V) (hn : 52 ≤ G.edgeFinset.card)
    (hm : G.edgeFinset.card ≤ 60) :
    ∃ u v, G.Adj u v ∧ G.edgeFinset.card ≤ G.degree u + G.degree v + 50 := by
  classical
  by_contra! hno
  let m := G.edgeFinset.card
  let d := fun x => G.degree x
  have hterm (i j : V) : (d i + d j) * w G i j ≤ (m - 51) * w G i j := by
    by_cases hh : G.Adj i j
    · have hh' := hno i j hh
      simp [w,hh,d,m]
      omega
    · simp [w,hh]
  have hs := sum_le_sum (s := (univ : Finset V)) (fun i _ =>
    sum_le_sum (s := (univ : Finset V)) (fun j _ => hterm i j))
  have hd (i : V) : (∑ j, w G i j) = d i := degreeOn_eq_degree G i
  have hsym (i j : V) : w G i j = w G j i := by simp [w, G.adj_comm i j]
  have hleft : (∑ i, ∑ j, d i * w G i j) = ∑ i, d i ^ 2 := by
    simp_rw [← mul_sum, hd, pow_two]
  have hright : (∑ i, ∑ j, d j * w G i j) = ∑ i, d i ^ 2 := by
    rw [sum_comm]
    simpa only [hsym] using hleft
  have hmass : (∑ i, ∑ j, w G i j) = 2*m := mass_univ G
  simp only [add_mul, sum_add_distrib, hleft, hright] at hs
  simp only [← mul_sum, hmass] at hs
  have H := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := d)
  have dsum : ∑ i, d i = 2*m := by simp [d,m,G.sum_degrees_eq_twice_card_edges]
  rw [dsum] at H
  have h1 : (2*m)^2 ≤ 25 * ∑ i, d i ^ 2 := by simpa using H
  have h2 : 51 ≤ m := by exact le_trans (by decide) hn
  have h3 : m ≤ 60 := hm
  zify [h2] at hs h1 h2 h3
  have hpos : 0 < (m : ℤ) * (1275 - 21*m) := by
    apply mul_pos <;> omega
  nlinarith

/-- A triangle-free graph on 25 vertices of at most 60 edges admits a 25-edge cut. -/
theorem sparse_cut_60 (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hm : G.edgeFinset.card ≤ 60) :
    ∃ c, loss G c univ ≤ 50 := by
  by_cases hn : 52 ≤ G.edgeFinset.card
  · obtain ⟨u, v, huv, hdeg⟩ := exists_edge_deg G hn hm
    let S := G.neighborFinset u ∪ G.neighborFinset v
    obtain ⟨_, c, hc⟩ := neighbor_union_cut G ht u v huv
    change loss G c S = 0 at hc
    apply extend_by_coins G S c hc
    have hmass := union_mass_lower G huv
    change 2 * (G.degree u + G.degree v) ≤ mass G S + 2 at hmass
    omega
  · apply extend_by_coins G ∅ (fun _ => 0) (by simp [loss,total])
    omega

end Erdos23SparseCoin

