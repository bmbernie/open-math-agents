import IndependentCore27

/-! Rectangle counts rule out the tight 90-edge case of a 27-edge core. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

private theorem profile_overlap_row (G : SimpleGraph V) (S T : Finset V)
    {a : V} (ha : a ∈ S) :
    (∑ b ∈ S.erase a, (commonRight G.Adj T (a,b)).card) + (coreProfile G T a).card =
      ∑ y ∈ coreProfile G T a, degreeOn G S y := by
  let I := coreProfile G T a
  let p (b : V) := (commonRight G.Adj T (a,b)).card
  have count (b : V) : p b = degreeOn G I b := by
    rw [← coreProfile_card_eq_degreeOn]
    change (commonRight G.Adj T (a,b)).card = (coreProfile G I b).card
    apply congrArg Finset.card
    ext y
    simp [commonRight, I, coreProfile, and_assoc]
  have diag : p a = I.card := by
    change (commonRight G.Adj T (a,a)).card = (coreProfile G T a).card
    apply congrArg Finset.card
    ext y
    simp [commonRight, coreProfile]
  have sum : (∑ b ∈ S, p b) = ∑ y ∈ I, degreeOn G S y := by
    simp_rw [count, degreeOn]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun b _ => by simp only [w, G.adj_comm b y]
  change (S.erase a).sum p + I.card = ∑ y ∈ I, degreeOn G S y
  rw [← diag, sum_erase_add S p ha, sum]

private def smallPenalty (h : ℕ) : ℕ := if h ≤ 5 then 4*h-5 else 0

private theorem lower_tangent (h : Fin 8) : 4 ≤ h.val →
    61*h.val+(if h.val%2 = 1 then 11 else 0)
      ≤ 8*(h.val*(h.val-1))+2*smallPenalty h.val+126 := by
  revert h
  decide +kernel

private theorem point_choose_two (x : Fin 10) :
    x.val*(x.val-1) = 2*x.val.choose 2 := by
  revert x
  decide +kernel

private theorem point_rectangles (p : Fin 4) :
    p.val*(p.val-1) ≤ 2*p.val ∧
      (p.val ≤ 2 → p.val*(p.val-1)+p.val ≤ 2*p.val) := by
  revert p
  decide +kernel

theorem independentCore_27_impossible_through_90 (G : SimpleGraph V) (S : Finset V)
    (size : S.card = 11) (tf : G.CliqueFree 3)
    (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) (cap : ∀ a, G.degree a ≤ 9)
    (minimum : ∀ a, 4 ≤ G.degree a) (bad : ∀ c, 52 ≤ loss G c univ)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 27)
    (mUpper : G.edgeFinset.card ≤ 90) : False := by
  classical
  let T := Sᶜ
  let x := degreeOn G S
  let b := degreeOn G T
  let h (a : V) := (coreProfile G T a).card
  let p (ab : V × V) := (commonRight G.Adj T ab).card
  let H := ∑ a ∈ S, h a
  let H₂ := ∑ a ∈ S, h a*(h a-1)
  let P := ∑ y ∈ T, (x y).choose 2
  let K := ∑ y ∈ T, x y*b y
  let Q := ∑ ab ∈ S.offDiag, p ab*(p ab-1)
  let C := ∑ ab ∈ S.offDiag, (2*p ab-h ab.2)
  let L := ∑ a ∈ S, smallPenalty (h a)
  have mLower := independentCore_27_edge_lower G S size tf ind cap bad edges
  have m : G.edgeFinset.card = 90 := by omega
  have moment := independentCore_27_tight_moments G S size tf ind cap minimum bad edges m
  change (P ≤ 116 ∧ K = 2*P+11) ∧
    ∀ a ∈ S, 4 ≤ h a ∧ h a ≤ 7 ∧ 5*h a ≤ 5+∑ y ∈ coreProfile G T a, x y at moment
  obtain ⟨⟨pCap,kEq⟩, profiles⟩ := moment
  have hDegree : H = ∑ a ∈ S, G.degree a :=
    sum_congr rfl fun a ha => card_coreProfile_compl G S ind ha
  have Hsum : H = 63 := by
    have balance := core_edges_and_degrees G S ind
    rw [← hDegree, edges, m] at balance
    omega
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
        have bound := degreeOn_parts G S y
        change x y + b y = G.degree y at bound
        have := cap y
        exact point_choose_two ⟨x y, by omega⟩
      _ = _ := (mul_sum _ _ _).symm
  have cuts := sum_le_sum (s := S) (fun a ha => coreProfile_cut_overlap G S tf ind bad ha)
  change (∑ a ∈ S, (26+(∑ y ∈ coreProfile G T a, b y)+
    (∑ b ∈ S.erase a, (2*p (a,b)-h b)))) ≤
    ∑ a ∈ S, ((G.induce (Sᶜ : Finset V)).edgeFinset.card + (∑ b ∈ S.erase a, p (a,b))) at cuts
  simp only [sum_add_distrib, profile_weight_sum, sum_const, nsmul_eq_mul, Nat.cast_id, size, edges] at cuts
  have sumC := sum_offDiag_eq_erase S (fun ab => 2*p ab-h ab.2)
  change C = ∑ a ∈ S, ∑ b ∈ S.erase a, (2*p (a,b)-h b) at sumC
  have sumPOff := sum_offDiag_eq_erase S p
  rw [← sumC, ← sumPOff, sumP] at cuts
  change 11*26+K+C ≤ 11*27+2*P at cuts
  have Czero : C = 0 := by omega
  have maxOverlap {a b : V} (ha : a ∈ S) (hb : b ∈ S) (different : a ≠ b) :
      2*p (a,b) ≤ h b := by
    have member : (a,b) ∈ S.offDiag := mem_offDiag.mpr ⟨ha,hb,different⟩
    have point : 2*p (a,b)-h b ≤ C :=
      single_le_sum (f := fun ab => 2*p ab-h ab.2) (fun _ _ => Nat.zero_le _) member
    omega
  have symmetry (a b : V) : p (b,a) = p (a,b) := by
    change (commonRight G.Adj T (b,a)).card = (commonRight G.Adj T (a,b)).card
    apply congrArg Finset.card
    ext y
    simp [commonRight, and_comm]
  have row (a : V) (ha : a ∈ S) :
      (∑ b ∈ S.erase a, p (a,b)*(p (a,b)-1)) + smallPenalty (h a)
        ≤ 2*∑ b ∈ S.erase a, p (a,b) := by
    have localPair (b : V) (hb : b ∈ S.erase a) :
        let d := p (a,b)
        d*(d-1) ≤ 2*d ∧ (h a ≤ 5 → d*(d-1)+d ≤ 2*d) := by
      obtain ⟨different,hb⟩ := mem_erase.mp hb
      have bound := maxOverlap hb ha different
      rw [symmetry a b] at bound
      have dCap := (profiles a ha).2.1
      obtain ⟨first,second⟩ := point_rectangles ⟨p (a,b), by omega⟩
      exact ⟨first, fun h => second (show p (a,b) ≤ 2 by omega)⟩
    by_cases hsmall : h a ≤ 5
    · have agg := sum_le_sum (s := S.erase a) fun b hb => (localPair b hb).2 hsmall
      simp only [sum_add_distrib, ← mul_sum] at agg
      have count := profile_overlap_row G S T ha
      change (∑ b ∈ S.erase a, p (a,b))+h a = ∑ y ∈ coreProfile G T a, x y at count
      have lo := (profiles a ha).2.2
      rw [smallPenalty, if_pos hsmall]
      omega
    · have agg := sum_le_sum (s := S.erase a) fun b hb => (localPair b hb).1
      simp only [← mul_sum] at agg
      simpa [smallPenalty,hsmall] using agg
  have upper := sum_le_sum (s := S) row
  simp only [sum_add_distrib, ← mul_sum] at upper
  have sumQ := sum_offDiag_eq_erase S (fun ab => p ab*(p ab-1))
  change Q = ∑ a ∈ S, ∑ b ∈ S.erase a, p (a,b)*(p (a,b)-1) at sumQ
  rw [← sumQ, ← sumPOff, sumP] at upper
  change Q+L ≤ 2*(2*P) at upper
  let t (yz : V × V) := (commonLeft G.Adj S yz).card
  let U := T.offDiag.filter (fun yz => ¬ G.Adj yz.1 yz.2)
  have sizeT : T.card = 14 := by
    rw [show T = Sᶜ from rfl, card_compl, size]
    decide
  have nonadj := card_core_nonadj G T
  change U.card + 2*(G.induce (Sᶜ : Finset V)).edgeFinset.card = T.offDiag.card at nonadj
  rw [edges, offDiag_card, sizeT] at nonadj
  have lower := rectangle_lower G S T (le_of_eq size) tf
  change 4*(∑ yz ∈ T.offDiag, t yz) ≤ (∑ yz ∈ T.offDiag, t yz*(t yz-1)) + 6*U.card at lower
  have sumH₂ : (∑ yz ∈ T.offDiag, t yz) = H₂ := by
    rw [sum_commonLeft G.Adj S T]
    exact sum_congr rfl fun a _ => card_offDiag_mul (coreProfile G T a)
  have rectangles := sum_ordered_rectangles G.Adj S T
  simp only [card_offDiag_mul] at rectangles
  change Q = ∑ yz ∈ T.offDiag, t yz*(t yz-1) at rectangles
  have rectLower : 4*H₂ ≤ Q+768 := by omega
  let parity (a : V) : ℕ := if h a%2 = 1 then 11 else 0
  have someOdd : ∃ a ∈ S, h a%2 = 1 := by
    by_contra! none
    have sum := sum_congr (s₁ := S) rfl fun a ha =>
      show h a = 2*(h a/2) by have := none a ha; omega
    rw [← mul_sum] at sum
    change H = 2*∑ a ∈ S, h a/2 at sum
    omega
  have paritySum : 11 ≤ ∑ a ∈ S, parity a := by
    obtain ⟨a,ha,odd⟩ := someOdd
    have lo := single_le_sum (f := parity) (fun _ _ => Nat.zero_le _) ha
    simpa [parity, odd] using lo
  have lowerEach (a : V) (ha : a ∈ S) :
      61*h a+parity a ≤ 8*(h a*(h a-1))+2*smallPenalty (h a)+126 := by
    obtain ⟨lo,hi,_⟩ := profiles a ha
    exact lower_tangent ⟨h a, by omega⟩ lo
  have tangent := sum_le_sum (s := S) lowerEach
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, size] at tangent
  change 61*H+(∑ a ∈ S, parity a) ≤ 8*H₂+2*L+11*126 at tangent
  omega

end N5Reduction
