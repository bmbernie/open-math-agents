import IndependentCoreOverlap

/-! Aggregate overlap bounds from profile cuts and triangle-free rectangles. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

theorem coreOverlap_bounds (G : SimpleGraph V) (S : Finset V)
    (size : S.card ≤ 11) (tf : G.CliqueFree 3)
    (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) (cap : ∀ a, G.degree a ≤ 9)
    (bad : ∀ c, 52 ≤ loss G c univ) :
    let T := Sᶜ
    let e := (G.induce (T : Set V)).edgeFinset.card
    let h (a : V) := (coreProfile G T a).card
    let p (ab : V × V) := (commonRight G.Adj T ab).card
    let H₂ := ∑ a ∈ S, h a*(h a-1)
    let P := ∑ y ∈ T, (degreeOn G S y).choose 2
    let K := ∑ y ∈ T, degreeOn G S y * degreeOn G T y
    let Q := ∑ ab ∈ S.offDiag, p ab*(p ab-1)
    let C := ∑ ab ∈ S.offDiag, (2*p ab-h ab.2)
    (∑ ab ∈ S.offDiag, p ab) = 2*P ∧
      S.card*26+K+C ≤ S.card*e+2*P ∧
      4*H₂+12*e ≤ Q+6*T.offDiag.card := by
  classical
  let T := Sᶜ
  let e := (G.induce (T : Set V)).edgeFinset.card
  let h (a : V) := (coreProfile G T a).card
  let p (ab : V × V) := (commonRight G.Adj T ab).card
  let x := degreeOn G S
  let b := degreeOn G T
  let H₂ := ∑ a ∈ S, h a*(h a-1)
  let P := ∑ y ∈ T, (x y).choose 2
  let K := ∑ y ∈ T, x y*b y
  let Q := ∑ ab ∈ S.offDiag, p ab*(p ab-1)
  let C := ∑ ab ∈ S.offDiag, (2*p ab-h ab.2)
  have point : ∀ d : Fin 10, d.val*(d.val-1) = 2*d.val.choose 2 := by
    decide +kernel
  have sumP : (∑ ab ∈ S.offDiag, p ab) = 2*P := by
    calc
      _ = ∑ y ∈ T, ((S.filter fun a => G.Adj a y).offDiag).card :=
        sum_commonRight G.Adj S T
      _ = ∑ y ∈ T, 2*(x y).choose 2 := by
        apply sum_congr rfl
        intro y _
        have neighbors : (S.filter fun a => G.Adj a y) = coreProfile G S y := by
          ext a
          simp [coreProfile, G.adj_comm a y]
        rw [card_offDiag_mul, neighbors, coreProfile_card_eq_degreeOn]
        have balance := degreeOn_parts G S y
        change x y+b y = G.degree y at balance
        have := cap y
        exact point ⟨x y, by omega⟩
      _ = _ := (mul_sum _ _ _).symm
  have cuts := sum_le_sum (s := S) (fun a ha => coreProfile_cut_overlap G S tf ind bad ha)
  change (∑ a ∈ S, (26+(∑ y ∈ coreProfile G T a, b y)+
    (∑ b ∈ S.erase a, (2*p (a,b)-h b)))) ≤
    ∑ a ∈ S, (e+(∑ b ∈ S.erase a, p (a,b))) at cuts
  simp only [sum_add_distrib, profile_weight_sum, sum_const, nsmul_eq_mul, Nat.cast_id] at cuts
  have sumC := sum_offDiag_eq_erase S (fun ab => 2*p ab-h ab.2)
  change C = ∑ a ∈ S, ∑ b ∈ S.erase a, (2*p (a,b)-h b) at sumC
  have sumPOff := sum_offDiag_eq_erase S p
  rw [← sumC, ← sumPOff, sumP] at cuts
  change S.card*26+K+C ≤ S.card*e+2*P at cuts
  let t (yz : V × V) := (commonLeft G.Adj S yz).card
  let U := T.offDiag.filter (fun yz => ¬ G.Adj yz.1 yz.2)
  have nonadj := card_core_nonadj G T
  change U.card+2*e = T.offDiag.card at nonadj
  have lower := rectangle_lower G S T size tf
  change 4*(∑ yz ∈ T.offDiag, t yz) ≤ (∑ yz ∈ T.offDiag, t yz*(t yz-1)) + 6*U.card at lower
  have sumH₂ : (∑ yz ∈ T.offDiag, t yz) = H₂ := by
    rw [sum_commonLeft G.Adj S T]
    exact sum_congr rfl fun a _ => card_offDiag_mul (coreProfile G T a)
  have rectangles := sum_ordered_rectangles G.Adj S T
  simp only [card_offDiag_mul] at rectangles
  change Q = ∑ yz ∈ T.offDiag, t yz*(t yz-1) at rectangles
  change (∑ ab ∈ S.offDiag, p ab) = 2*P ∧
    S.card*26+K+C ≤ S.card*e+2*P ∧
    4*H₂+12*e ≤ Q+6*T.offDiag.card
  exact ⟨sumP,cuts,by omega⟩

end N5Reduction
