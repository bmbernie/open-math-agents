import Erdos23HighSix91
import WeightedSwitchMinFiveModesEnum

/-! Select a maximum-mass degree-eight pivot when some vertex has degree five. -/
namespace Erdos23SwitchSat.MinFive

open Finset SimpleGraph N5Reduction
open scoped Classical

noncomputable def degreeCounts (G : SimpleGraph V) (U : Finset V) : DegreeCounts :=
  ⟨(U.filter fun a => G.degree a=5).card,(U.filter fun a => G.degree a=6).card,
    (U.filter fun a => G.degree a=7).card,(U.filter fun a => G.degree a=8).card⟩

theorem degree_counts (G : SimpleGraph V) (U : Finset V)
    (minimum : ∀ a ∈ U, 5 ≤ G.degree a) (maximum : ∀ a ∈ U, G.degree a ≤ 8) :
    (degreeCounts G U).total = U.card ∧
      (degreeCounts G U).mass = ∑ a ∈ U, G.degree a := by
  have point (a : V) (ha : a ∈ U) :
      (if G.degree a=5 then 1 else 0)+(if G.degree a=6 then 1 else 0)+
        (if G.degree a=7 then 1 else 0)+(if G.degree a=8 then 1 else 0)=1 ∧
      5*(if G.degree a=5 then 1 else 0)+6*(if G.degree a=6 then 1 else 0)+
        7*(if G.degree a=7 then 1 else 0)+8*(if G.degree a=8 then 1 else 0)=G.degree a := by
    have := minimum a ha
    have := maximum a ha
    rcases (show G.degree a=5 ∨ G.degree a=6 ∨ G.degree a=7 ∨ G.degree a=8 by omega)
      with r | r | r | r <;> simp [r]
  have ht := sum_congr (s₁ := U) rfl (fun a ha => (point a ha).1)
  have hm := sum_congr (s₁ := U) rfl (fun a ha => (point a ha).2)
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at ht hm
  exact ⟨ht,hm⟩

private theorem crossing_sum_le (G : SimpleGraph V) (U : Finset V)
    (m : G.edgeFinset.card = 91) (bad : ∀ c, 52 ≤ loss G c univ) :
    (∑ a ∈ U, degreeOn G Uᶜ a) ≤ 65 := by
  have switched := Erdos23Dense.cut_switch G ∅ U (by simp) (by simp)
  have base := bad (Erdos23Dense.side U)
  have cut : loss G (Erdos23Dense.side U) univ + 2*(∑ a ∈ U, G.degree a) =
      2*G.edgeFinset.card + 2*mass G U := by
    simpa [degreeOn] using switched
  have parts := sum_congr (s₁ := U) rfl (fun a _ => degreeOn_parts G U a)
  rw [sum_add_distrib] at parts
  change mass G U + (∑ a ∈ U, degreeOn G Uᶜ a) = _ at parts
  omega

private theorem incident_sum_le (G : SimpleGraph V) (A B : Finset V) :
    (∑ a ∈ A, (B.filter (G.Adj a)).card) ≤ ∑ b ∈ B, G.degree b := by
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  rw [← card_filter,← G.card_neighborFinset_eq_degree]
  apply card_le_card
  intro a ha
  exact (G.mem_neighborFinset b a).mpr (mem_filter.mp ha).2.symm

private theorem deficit_mul (H d A B : ℕ) (Hcap : H ≤ 64)
    (exactSum : A+B = d*64) (massBound : A≤d*H) : (64-H)*d ≤ B := by
  have merge : (64-H)*d+H*d=64*d := by rw [← Nat.add_mul,Nat.sub_add_cancel Hcap]
  rw [Nat.mul_comm H d,Nat.mul_comm 64 d] at merge
  omega

set_option maxHeartbeats 1400000 in
theorem select_mode (G : SimpleGraph V) (m : G.edgeFinset.card = 91)
    (bad : ∀ c, 52 ≤ loss G c univ) (minimum : ∀ a, 5 ≤ G.degree a)
    (maximum : ∀ a, G.degree a ≤ 8)
    (hasFive : ∃ a, G.degree a = 5) :
    ∃ v, G.degree v = 8 ∧
      let d5 := (degreeCounts G univ).five
      1 ≤ d5 ∧ d5 ≤ 6 ∧
        ⟨∑ a ∈ G.neighborFinset v, G.degree a, degreeCounts G ((G.neighborFinset v)ᶜ.erase v)⟩
          ∈ candidateModes d5 := by
  let F (i : ℕ) := univ.filter (fun a => G.degree a=i)
  let a := (F 5).card
  let b := (F 6).card
  let c := (F 7).card
  let d := (F 8).card
  let H (v : V) := ∑ y ∈ G.neighborFinset v, G.degree y
  have apos : 1 ≤ a := by
    obtain ⟨v,hv⟩ := hasFive
    exact card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  obtain ⟨total,weighted⟩ := degree_counts G univ (fun u _ => minimum u) (fun u _ => maximum u)
  rw [G.sum_degrees_eq_twice_card_edges,m] at weighted
  change a+b+c+d=25 at total
  change 5*a+6*b+7*c+8*d=182 at weighted
  have eqC : c = 18-3*a-2*b := by omega
  have eqD : d = 7+2*a+b := by omega
  have capA : a ≤ 6 := by omega
  obtain ⟨v,hv,peak⟩ := exists_max_image (F 8) H (card_pos.mp (show 0 < d by omega))
  have dv : G.degree v=8 := (mem_filter.mp hv).2
  let n (i : ℕ) (y : V) := ((F i).filter (G.Adj y)).card
  let Q (i : ℕ) := ∑ y ∈ F 8, n i y
  have count_eq (i : ℕ) (y : V) :
      ((F i).filter (G.Adj y)) = (G.neighborFinset y).filter (fun z => G.degree z=i) := by
    ext z
    simp [F,and_comm]
  have vertexEq (y : V) (hy : y ∈ F 8) : H y+3*n 5 y+2*n 6 y+n 7 y=64 := by
    obtain ⟨h,w⟩ := degree_counts G (G.neighborFinset y) (fun z _ => minimum z) (fun z _ => maximum z)
    have dy : G.degree y=8 := (mem_filter.mp hy).2
    rw [G.card_neighborFinset_eq_degree,dy] at h
    simp only [n,count_eq] at ⊢
    change H y + 3*(degreeCounts G (G.neighborFinset y)).five +
      2*(degreeCounts G (G.neighborFinset y)).six + (degreeCounts G (G.neighborFinset y)).seven = 64
    change (degreeCounts G (G.neighborFinset y)).mass = H y at w
    simp only [DegreeCounts.total,DegreeCounts.mass] at h w
    omega
  have all := sum_congr (s₁ := F 8) rfl vertexEq
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at all
  change (∑ y ∈ F 8, H y)+3*Q 5+2*Q 6+Q 7=d*64 at all
  have upper (i : ℕ) : Q i ≤ i*(F i).card := by
    have bound := incident_sum_le G (F 8) (F i)
    have deg (z : V) (hz : z ∈ F i) : G.degree z=i := (mem_filter.mp hz).2
    rw [sum_congr rfl deg,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] at bound
    exact bound
  have qa : Q 5 ≤ 5*a := upper 5
  have qb : Q 6 ≤ 6*b := upper 6
  have qc : Q 7 ≤ 7*c := upper 7
  have massMax := sum_le_sum (s := F 8) peak
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at massMax
  change (∑ y ∈ F 8, H y) ≤ d*H v at massMax
  have hcap : H v ≤ 64 := by
    have bound := sum_le_sum (s := G.neighborFinset v) (fun y _ => maximum y)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,G.card_neighborFinset_eq_degree,dv] at bound
    exact bound
  have sumDeficit : (64-H v)*d ≤ 3*Q 5+2*Q 6+Q 7 := by
    apply deficit_mul (H v) d (∑ y ∈ F 8, H y) _ hcap
    · omega
    · exact massMax
  have boundSum : (64-H v)*(7+2*a+b) ≤ 126-6*a-2*b := by
    rw [← eqD]
    omega
  have outside (y : V) :
      n 5 y+n 6 y+n 7 y=degreeOn G (F 8)ᶜ y := by
    let U := coreProfile G (F 8)ᶜ y
    obtain ⟨eq,_⟩ := degree_counts G U (fun z _ => minimum z) (fun z _ => maximum z)
    have point (i : ℕ) (h : i < 8) :
        U.filter (fun z => G.degree z=i) = (F i).filter (G.Adj y) := by
      ext z
      simp only [U,coreProfile,F,mem_filter,mem_compl,mem_univ,true_and]
      constructor
      · rintro ⟨⟨_,hy⟩,hz⟩
        exact ⟨hz,hy⟩
      · rintro ⟨hz,hy⟩
        exact ⟨⟨by omega,hy⟩,hz⟩
    have empty : U.filter (fun z => G.degree z=8) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have outside := (mem_filter.mp (mem_filter.mp hz).1).1
      exact (mem_compl.mp outside) (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩)
    simp only [degreeCounts,DegreeCounts.total,point 5 (by decide),point 6 (by decide),
      point 7 (by decide),empty,card_empty,add_zero] at eq
    rw [← coreProfile_card_eq_degreeOn]
    exact eq
  have cross := sum_congr (s₁ := F 8) rfl (fun y _ => outside y)
  rw [sum_add_distrib,sum_add_distrib] at cross
  have pair := crossing_sum_le G (F 8) m bad
  change (F 8).sum (degreeOn G (F 8)ᶜ) ≤ 65 at pair
  rw [← cross] at pair
  change Q 5+Q 6+Q 7 ≤ 65 at pair
  have boundCut : (64-H v)*(7+2*a+b) ≤ 65+10*a+6*b := by
    rw [← eqD]
    omega
  let S := G.neighborFinset v
  let R := (Sᶜ : Finset V).erase v
  let s := degreeCounts G S
  let r := degreeCounts G R
  obtain ⟨ss,sm⟩ := degree_counts G S (fun a _ => minimum a) (fun a _ => maximum a)
  have size : S.card = 8 := (G.card_neighborFinset_eq_degree v).trans dv
  change s.total = S.card at ss
  change s.mass = H v at sm
  rw [size] at ss
  have vOut : v ∈ (Sᶜ : Finset V) := by simp [S]
  have split (i : ℕ) :
      (S.filter (fun y => G.degree y=i)).card+(R.filter (fun y => G.degree y=i)).card+
        (if i=8 then 1 else 0) = (F i).card := by
    have parts := sum_add_sum_compl S (fun y => if G.degree y=i then (1 : ℕ) else 0)
    have tail := sum_erase_add (s := (Sᶜ : Finset V)) (fun y => if G.degree y=i then (1 : ℕ) else 0) vOut
    have swap : (if 8=i then 1 else 0 : ℕ) = (if i=8 then 1 else 0) := by
      by_cases h : i=8
      · simp [h]
      · simp [h,Ne.symm h]
    rw [dv,swap] at tail
    simp only [← card_filter] at parts tail
    change (R.filter (fun y => G.degree y=i)).card+(if i=8 then 1 else 0)=
      ((Sᶜ : Finset V).filter (fun y => G.degree y=i)).card at tail
    change _ + _ + _ = (univ.filter (fun y => G.degree y=i)).card
    omega
  have s5 : s.five+r.five=a := by simpa [s,r,a,degreeCounts] using split 5
  have s6 : s.six+r.six=b := by simpa [s,r,b,degreeCounts] using split 6
  have s7 : s.seven+r.seven=c := by simpa [s,r,c,degreeCounts] using split 7
  have s8 : s.eight+r.eight+1=d := by simpa [s,r,d,degreeCounts] using split 8
  have mode := candidate_mode_mem a b s.five s.six s.seven s.eight (H v) (by omega)
    (by omega) (by omega) (by omega) (by omega) ss sm.symm boundCut boundSum
  have re : (⟨a-s.five,b-s.six,18-3*a-2*b-s.seven,7+2*a+b-s.eight-1⟩ : DegreeCounts) = r := by
    rw [show a-s.five=r.five by omega,show b-s.six=r.six by omega,
      show 18-3*a-2*b-s.seven=r.seven by omega,show 7+2*a+b-s.eight-1=r.eight by omega]
  rw [re] at mode
  exact ⟨v,dv,apos,capA,mode⟩

end Erdos23SwitchSat.MinFive


