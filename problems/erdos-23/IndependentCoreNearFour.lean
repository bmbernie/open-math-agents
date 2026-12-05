import IndependentCoreBalancedFour

/-! Two different nearly balanced four-vertex profiles cannot occur in a 33-edge core. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

structure NearBalancedFour (G : SimpleGraph V) (T I : Finset V) : Prop where
  size : I.card = 4
  subset : I ⊆ T
  independent : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b
  degree : ∀ y ∈ T, y ∉ I → 1 ≤ degreeOn G I y ∧ degreeOn G I y ≤ 2
  exceptional : ∀ y ∈ T, y ∉ I → degreeOn G I y = 1 →
    ∀ z ∈ T, z ∉ I → degreeOn G I z = 1 → y = z

private theorem sum_of_nearly_two (B : Finset V) (f : V → ℕ)
    (each : ∀ y ∈ B, 1 ≤ f y ∧ f y ≤ 2)
    (uniq : ∀ y ∈ B, f y = 1 → ∀ z ∈ B, f z = 1 → y = z) :
    (∑ y ∈ B, f y) ≤ 2*B.card ∧ 2*B.card ≤ (∑ y ∈ B, f y)+1 := by
  let J := B.filter (fun y => f y = 1)
  have cardJ : J.card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    exact uniq y (mem_filter.mp hy).1 (mem_filter.mp hy).2 z (mem_filter.mp hz).1 (mem_filter.mp hz).2
  have p (y : V) (hy : y ∈ B) : f y+(if f y = 1 then 1 else 0) = 2 := by
    obtain ⟨lo,hi⟩ := each y hy
    split <;> omega
  have sum := sum_congr (s₁ := B) rfl p
  simp only [sum_add_distrib, ← card_filter, sum_const, nsmul_eq_mul, Nat.cast_id] at sum
  change (∑ y ∈ B, f y)+J.card = B.card*2 at sum
  omega

private theorem all_two_of_sum (B : Finset V) (f : V → ℕ) (upper : ∀ y ∈ B, f y ≤ 2)
    (sum : (∑ y ∈ B, f y) = 2*B.card) {y : V} (hy : y ∈ B) : f y = 2 := by
  by_contra hn
  have h := sum_lt_sum upper ⟨y,hy,lt_of_le_of_ne (upper y hy) hn⟩
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, sum] at h
  omega

private theorem one_of_sum (B : Finset V) (f : V → ℕ)
    (range : ∀ y ∈ B, 1 ≤ f y ∧ f y ≤ 2)
    (sum : (∑ y ∈ B, f y) < 2*B.card) : ∃ y ∈ B, f y = 1 := by
  by_contra! missing
  have point (y : V) (hy : y ∈ B) : f y = 2 := by
    obtain ⟨lo,hi⟩ := range y hy
    have ne := missing y hy
    omega
  have h := sum_congr (s₁ := B) rfl point
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at h
  change (∑ y ∈ B, f y) = B.card*2 at h
  omega

theorem near_balanced_four_profiles_eq (G : SimpleGraph V) (T I J : Finset V)
    (tf : G.CliqueFree 3) (size : T.card = 14)
    (edges : 33 ≤ (G.induce (T : Set V)).edgeFinset.card)
    (hi : NearBalancedFour G T I) (hj : NearBalancedFour G T J)
    (both : (I ∩ J).Nonempty) : I = J := by
  classical
  let A := I ∩ J
  let X := I \ J
  let Y := J \ I
  let U := I ∪ J
  let R := T \ U
  let dx := degreeOn G X
  let dy := degreeOn G Y
  let da := degreeOn G A
  let dr := degreeOn G R
  let du := degreeOn G U
  let k := ∑ z ∈ X, dy z
  have ai : A ⊆ I := inter_subset_left
  have aj : A ⊆ J := inter_subset_right
  have xi : X ⊆ I := sdiff_subset
  have yj : Y ⊆ J := sdiff_subset
  have rT : R ⊆ T := sdiff_subset
  have uT : U ⊆ T := union_subset hi.subset hj.subset
  have iAx : A ∪ X = I := by ext y; simp [A,X]; tauto
  have jAy : A ∪ Y = J := by ext y; simp [A,Y]; tauto
  have uIy : I ∪ Y = U := by ext y; simp [U,Y]
  have cover : U ∪ R = T := union_sdiff_of_subset uT
  have aX : Disjoint A X := disjoint_left.mpr fun _ ha hx => (mem_sdiff.mp hx).2 (aj ha)
  have aY : Disjoint A Y := disjoint_left.mpr fun _ ha hy => (mem_sdiff.mp hy).2 (ai ha)
  have iY : Disjoint I Y := disjoint_sdiff
  have uR : Disjoint U R := disjoint_sdiff
  have cx : A.card+X.card = 4 := by rw [← card_union_of_disjoint aX, iAx, hi.size]
  have cy : A.card+Y.card = 4 := by rw [← card_union_of_disjoint aY, jAy, hj.size]
  have cu : U.card = 4+Y.card := by rw [← uIy, card_union_of_disjoint iY, hi.size]
  have cr : U.card+R.card = 14 := by rw [← card_union_of_disjoint uR, cover, size]
  have yToI (y : V) (hy : y ∈ Y) : degreeOn G I y = dx y := by
    rw [← iAx, degreeOn_union G aX, zero_from_independent G hj.independent aj (yj hy), zero_add]
  have xToJ (y : V) (hy : y ∈ X) : degreeOn G J y = dy y := by
    rw [← jAy, degreeOn_union G aY, zero_from_independent G hi.independent ai (xi hy), zero_add]
  have yRange (y : V) (hy : y ∈ Y) : 1 ≤ dx y ∧ dx y ≤ 2 := by
    have h := hi.degree y (hj.subset (yj hy)) (mem_sdiff.mp hy).2
    rwa [yToI y hy] at h
  have xRange (y : V) (hy : y ∈ X) : 1 ≤ dy y ∧ dy y ≤ 2 := by
    have h := hj.degree y (hi.subset (xi hy)) (mem_sdiff.mp hy).2
    rwa [xToJ y hy] at h
  have yUniq (a : V) (ha : a ∈ Y) (ea : dx a = 1) (b : V) (hb : b ∈ Y) (eb : dx b = 1) : a = b :=
    hi.exceptional a (hj.subset (yj ha)) (mem_sdiff.mp ha).2 ((yToI a ha).trans ea)
      b (hj.subset (yj hb)) (mem_sdiff.mp hb).2 ((yToI b hb).trans eb)
  have xUniq (a : V) (ha : a ∈ X) (ea : dy a = 1) (b : V) (hb : b ∈ X) (eb : dy b = 1) : a = b :=
    hj.exceptional a (hi.subset (xi ha)) (mem_sdiff.mp ha).2 ((xToJ a ha).trans ea)
      b (hi.subset (xi hb)) (mem_sdiff.mp hb).2 ((xToJ b hb).trans eb)
  have inot {z : V} (hz : z ∈ R) : z ∉ I := fun h => (mem_sdiff.mp hz).2 (mem_union_left J h)
  have jnot {z : V} (hz : z ∈ R) : z ∉ J := fun h => (mem_sdiff.mp hz).2 (mem_union_right I h)
  have iParts (z : V) : degreeOn G I z = da z+dx z := by rw [← iAx, degreeOn_union G aX]
  have jParts (z : V) : degreeOn G J z = da z+dy z := by rw [← jAy, degreeOn_union G aY]
  have uParts (z : V) : du z = da z+dx z+dy z := by
    change degreeOn G U z = _
    rw [← uIy, degreeOn_union G iY, iParts]
  have rRange (z : V) (hz : z ∈ R) :
      (1 ≤ da z+dx z ∧ da z+dx z ≤ 2) ∧ (1 ≤ da z+dy z ∧ da z+dy z ≤ 2) := by
    have hI := hi.degree z (rT hz) (inot hz)
    have hJ := hj.degree z (rT hz) (jnot hz)
    rw [iParts] at hI
    rw [jParts] at hJ
    exact ⟨hI,hJ⟩
  have kEq : (∑ y ∈ Y, dx y) = k := by
    change (∑ y ∈ Y, degreeOn G X y) = ∑ y ∈ X, degreeOn G Y y
    exact degree_incidence_transpose G X Y
  have kBounds : k ≤ 2*X.card ∧ 2*X.card ≤ k+1 :=
    sum_of_nearly_two X dy xRange xUniq
  have total : 2*(G.induce (T : Set V)).edgeFinset.card =
      2*k+2*(∑ y ∈ R, du y)+(∑ y ∈ R, dr y) := by
    have zeroI : (∑ z ∈ I, degreeOn G I z) = 0 :=
      sum_eq_zero fun z hz => zero_from_independent G hi.independent (by rfl) hz
    have zeroY : (∑ z ∈ Y, degreeOn G Y z) = 0 :=
      sum_eq_zero fun z hz => zero_from_independent G hj.independent yj (yj hz)
    have cross : (∑ z ∈ Y, degreeOn G I z) = k :=
      (sum_congr rfl yToI).trans kEq
    have inner : (∑ z ∈ U, degreeOn G U z) = 2*k := by
      rw [← uIy, degree_mass_union G iY, zeroI, zeroY, cross]
      omega
    have totals := induced_degree_sum G T
    rw [← cover, degree_mass_union G uR, inner, cover] at totals
    exact totals.symm
  have rNormal (small : k < 2*X.card) (z : V) (hz : z ∈ R) :
      da z+dx z = 2 ∧ da z+dy z = 2 := by
    obtain ⟨a,ha,aOne⟩ := one_of_sum X dy xRange small
    have ySmall : (∑ y ∈ Y, dx y) < 2*Y.card := by rw [kEq]; omega
    obtain ⟨b,hb,bOne⟩ := one_of_sum Y dx yRange ySmall
    have zi : degreeOn G I z ≠ 1 := by
      intro zOne
      have eq := hi.exceptional z (rT hz) (inot hz) zOne b (hj.subset (yj hb))
        (mem_sdiff.mp hb).2 ((yToI b hb).trans bOne)
      apply jnot hz
      rw [eq]
      exact yj hb
    have zj : degreeOn G J z ≠ 1 := by
      intro zOne
      have eq := hj.exceptional z (rT hz) (jnot hz) zOne a (hi.subset (xi ha))
        (mem_sdiff.mp ha).2 ((xToJ a ha).trans aOne)
      apply inot hz
      rw [eq]
      exact xi ha
    rw [iParts] at zi
    rw [jParts] at zj
    obtain ⟨⟨iLo,iHi⟩,⟨jLo,jHi⟩⟩ := rRange z hz
    omega
  by_contra different
  have aPos : 1 ≤ A.card := card_pos.mpr both
  have yPos : 1 ≤ Y.card := by
    by_contra! hn
    have empty : Y = ∅ := card_eq_zero.mp (by omega)
    have same : J = I := by
      apply eq_of_subset_of_card_le
      · intro y hy
        by_contra hnot
        have h : y ∈ Y := mem_sdiff.mpr ⟨hy,hnot⟩
        simp [empty] at h
      · rw [hi.size,hj.size]
    exact different same.symm
  have bCases : A.card = 1 ∨ 2 ≤ A.card := by omega
  rcases bCases with aOne | aLarge
  · have xThree : X.card = 3 := by omega
    have yThree : Y.card = 3 := by omega
    have rSeven : R.card = 7 := by omega
    have daCap (z : V) : da z ≤ 1 := by
      have h := degreeOn_cap G A z
      change da z ≤ A.card at h
      omega
    let F := R.filter (fun z => da z = 0)
    have fBound (z : V) (hz : z ∈ F) :
        degreeOn G I z = 1 ∧ du z = 2 := by
      obtain ⟨hz,zZero⟩ := mem_filter.mp hz
      obtain ⟨⟨xLo,xHi⟩,⟨yLo,yHi⟩⟩ := rRange z hz
      by_cases full : k = 6
      · have xx (y : V) (hy : y ∈ X) : dy y = 2 :=
          all_two_of_sum X dy (fun y hy => (xRange y hy).2) (by change k = 2*X.card; omega) hy
        have yy (y : V) (hy : y ∈ Y) : dx y = 2 :=
          all_two_of_sum Y dx (fun y hy => (yRange y hy).2) (by rw [kEq]; omega) hy
        obtain ⟨a,ha,aAdj⟩ := neighbor_of_degree_pos G X (show 0 < dx z by omega)
        obtain ⟨b,hb,bAdj⟩ := neighbor_of_degree_pos G Y (show 0 < dy z by omega)
        have boundY := Erdos23Dense.degreeOn_sum_of_adj_le_card G tf Y aAdj
        have boundX := Erdos23Dense.degreeOn_sum_of_adj_le_card G tf X bAdj
        change dy z+dy a ≤ Y.card at boundY
        change dx z+dx b ≤ X.card at boundX
        rw [xx a ha, yThree] at boundY
        rw [yy b hb, xThree] at boundX
        rw [iParts, uParts]
        omega
      · obtain ⟨normalX,normalY⟩ := rNormal (by omega) z hz
        let Z := coreProfile G X z
        have single : Z.card ≤ 1 := by
          apply card_le_one.mpr
          intro a ha b hb
          have vOne (u : V) (hu : u ∈ Z) : dy u = 1 := by
            have adj := (mem_filter.mp hu).2
            have ub := Erdos23Dense.degreeOn_sum_of_adj_le_card G tf Y adj
            change dy z+dy u ≤ Y.card at ub
            have lb := (xRange u (mem_filter.mp hu).1).1
            omega
          exact xUniq a (mem_filter.mp ha).1 (vOne a ha) b (mem_filter.mp hb).1 (vOne b hb)
        have equal : Z.card = dx z := coreProfile_card_eq_degreeOn G X z
        omega
    have fCard : F.card ≤ 1 := by
      apply card_le_one.mpr
      intro z hz z' hz'
      have hzR := (mem_filter.mp hz).1
      have hzR' := (mem_filter.mp hz').1
      exact hi.exceptional z (rT hzR) (inot hzR) (fBound z hz).1
        z' (rT hzR') (inot hzR') (fBound z' hz').1
    have clean {z : V} (hz : z ∈ R) (hF : z ∉ F) : da z = 1 := by
      have no : da z ≠ 0 := fun h => hF (mem_filter.mpr ⟨hz,h⟩)
      have le := daCap z
      omega
    have indep (W : Finset V) (sub : W ⊆ R) (no : ∀ z ∈ W, z ∉ F) :
        ∀ z ∈ W, ∀ z' ∈ W, ¬ G.Adj z z' := by
      intro z hz z' hz' adj
      have h := Erdos23Dense.degreeOn_sum_of_adj_le_card G tf A adj
      change da z+da z' ≤ A.card at h
      rw [clean (sub hz) (no z hz), clean (sub hz') (no z' hz'), aOne] at h
      omega
    have dCap (z : V) (hz : z ∈ R) : du z ≤ 3 := by
      by_cases hF : z ∈ F
      · rw [(fBound z hF).2]; decide
      · obtain ⟨⟨_,ux⟩,⟨_,uy⟩⟩ := rRange z hz
        have h := clean hz hF
        rw [uParts]
        omega
    by_cases covered : F.Nonempty
    · obtain ⟨z,hz⟩ := covered
      let W := R.erase z
      have zR : z ∈ R := (mem_filter.mp hz).1
      have wCap : W.card = 6 := by rw [card_erase_of_mem zR, rSeven]
      have wSub : W ⊆ R := erase_subset ..
      have wInd := indep W wSub (fun y hy hyF =>
        (mem_erase.mp hy).1 ((card_le_one.mp fCard) y hyF z hz))
      have coverR : W ∪ {z} = R := by rw [union_singleton, insert_erase zR]
      have dis : Disjoint W {z} := disjoint_singleton_right.mpr (notMem_erase z R)
      have ext := sum_le_sum (s := W) fun y hy => dCap y (wSub hy)
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id, wCap] at ext
      have cross : (∑ y ∈ R, du y) ≤ 20 := by
        rw [← coverR, sum_union dis, sum_singleton, (fBound z hz).2]
        omega
      have massR : (∑ y ∈ R, dr y) ≤ 12 := by
        change (∑ y ∈ R, degreeOn G R y) ≤ 12
        rw [← coverR, degree_mass_union G dis, sum_singleton, sum_singleton]
        have zero : (∑ y ∈ W, degreeOn G W y) = 0 :=
          sum_eq_zero fun y hy => zero_from_independent G wInd (by rfl) hy
        have capW := degreeOn_cap G W z
        rw [wCap] at capW
        have diag : degreeOn G {z} z = 0 := by simp [degreeOn,w]
        omega
      omega
    · have hR := indep R (by rfl) fun z hz hy => covered ⟨z,hy⟩
      have massR : (∑ z ∈ R, dr z) = 0 :=
        sum_eq_zero fun z hz => zero_from_independent G hR (by rfl) hz
      have agg := sum_le_sum (s := R) dCap
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id, rSeven] at agg
      omega
  · have xSmall : X.card ≤ 2 := by omega
    have ySmall : Y.card ≤ 2 := by omega
    have rSmall : R.card ≤ 9 := by omega
    by_cases full : k = 2*X.card
    · have xTwo : X.card = 2 := by
        obtain ⟨a,ha⟩ := card_pos.mp (show 0 < X.card by omega)
        have value := all_two_of_sum X dy (fun y hy => (xRange y hy).2) full ha
        have cap := degreeOn_cap G Y a
        change dy a ≤ Y.card at cap
        omega
      have yTwo : Y.card = 2 := by omega
      have rEight : R.card = 8 := by omega
      have aTwo : A.card = 2 := by omega
      have complete {a b : V} (ha : a ∈ X) (hb : b ∈ Y) : G.Adj a b := by
        have h := all_two_of_sum X dy (fun y hy => (xRange y hy).2) full ha
        exact all_of_full_degree G Y (h.trans yTwo.symm) b hb
      have zeroSide (z : V) : dx z = 0 ∨ dy z = 0 := by
        by_contra! bothPos
        obtain ⟨a,ha,adjA⟩ := neighbor_of_degree_pos G X (show 0 < dx z by omega)
        obtain ⟨b,hb,adjB⟩ := neighbor_of_degree_pos G Y (show 0 < dy z by omega)
        exact tf {z,a,b} (is3Clique_triple_iff.mpr ⟨adjA,adjB,complete ha hb⟩)
      have dCap (z : V) (hz : z ∈ R) : du z ≤ 2 ∧ 1 ≤ da z := by
        obtain ⟨⟨il,iu⟩,⟨jl,ju⟩⟩ := rRange z hz
        rw [uParts]
        rcases zeroSide z with zx | zy <;> omega
      let E := R.filter (fun z => degreeOn G I z = 1 ∨ degreeOn G J z = 1)
      let EI := R.filter (fun z => degreeOn G I z = 1)
      let EJ := R.filter (fun z => degreeOn G J z = 1)
      have eiCard : EI.card ≤ 1 := by
        apply card_le_one.mpr
        intro z hz z' hz'
        obtain ⟨hz,e⟩ := mem_filter.mp hz
        obtain ⟨hz',e'⟩ := mem_filter.mp hz'
        exact hi.exceptional z (rT hz) (inot hz) e z' (rT hz') (inot hz') e'
      have ejCard : EJ.card ≤ 1 := by
        apply card_le_one.mpr
        intro z hz z' hz'
        obtain ⟨hz,e⟩ := mem_filter.mp hz
        obtain ⟨hz',e'⟩ := mem_filter.mp hz'
        exact hj.exceptional z (rT hz) (jnot hz) e z' (rT hz') (jnot hz') e'
      have eCard : E.card ≤ 2 := by
        have sets : E = EI ∪ EJ := by ext z; simp [E,EI,EJ]; tauto
        rw [sets]
        exact (card_union_le EI EJ).trans (by omega)
      have zero (z : V) (hz : z ∈ R) (notE : z ∉ E) : dr z = 0 := by
        obtain ⟨⟨il,iu⟩,⟨jl,ju⟩⟩ := rRange z hz
        have ui : da z+dx z ≠ 1 := fun h => notE (mem_filter.mpr ⟨hz,Or.inl ((iParts z).trans h)⟩)
        have uj : da z+dy z ≠ 1 := fun h => notE (mem_filter.mpr ⟨hz,Or.inr ((jParts z).trans h)⟩)
        have fullA : da z = 2 := by rcases zeroSide z with zx | zy <;> omega
        apply sum_eq_zero
        intro v hv
        have no : ¬ G.Adj z v := by
          intro adj
          have bound := Erdos23Dense.degreeOn_sum_of_adj_le_card G tf A adj
          change da z+da v ≤ A.card at bound
          have low := (dCap v hv).2
          omega
        simp [w,no]
      have sumR : (∑ z ∈ R, dr z) ≤ 16 := by
        have restrict : (∑ z ∈ E, dr z) = ∑ z ∈ R, dr z := sum_subset (filter_subset ..) zero
        have up := sum_le_sum (s := E) fun z _ => degreeOn_cap G R z
        change (∑ z ∈ E, dr z) ≤ ∑ _z ∈ E, R.card at up
        simp only [sum_const, nsmul_eq_mul, Nat.cast_id, rEight, restrict] at up
        omega
      have sumU := sum_le_sum (s := R) fun z hz => (dCap z hz).1
      simp only [sum_const,nsmul_eq_mul,Nat.cast_id,rEight] at sumU
      omega
    · have small : k < 2*X.card := by omega
      have rPieces (z : V) (hz : z ∈ R) : dx z = dy z ∧ dx z ≤ 1 ∧ 1 ≤ da z := by
        obtain ⟨toI,toJ⟩ := rNormal small z hz
        have bound : dx z ≤ 1 := by
          by_contra! wide
          obtain ⟨a,ha,adj⟩ := neighbor_of_degree_pos G X (show 0 < dx z by omega)
          have ub := Erdos23Dense.degreeOn_sum_of_adj_le_card G tf Y adj
          change dy z+dy a ≤ Y.card at ub
          have low := (xRange a ha).1
          omega
        omega
      have rInd (z : V) (hz : z ∈ R) (z' : V) (hz' : z' ∈ R) : ¬ G.Adj z z' := by
        intro adj
        obtain ⟨sync,hx,ha⟩ := rPieces z hz
        obtain ⟨sync',hx',ha'⟩ := rPieces z' hz'
        obtain ⟨toI,toJ⟩ := rNormal small z hz
        obtain ⟨toI',toJ'⟩ := rNormal small z' hz'
        have bound := Erdos23Dense.degreeOn_sum_of_adj_le_card G tf A adj
        change da z+da z' ≤ A.card at bound
        by_cases aTwo : A.card = 2
        · have xPos : 0 < dx z := by omega
          have xPos' : 0 < dx z' := by omega
          obtain ⟨a,ma,adjA⟩ := neighbor_of_degree_pos G X xPos
          obtain ⟨b,mb,adjB⟩ := neighbor_of_degree_pos G X xPos'
          have ua := Erdos23Dense.degreeOn_sum_of_adj_le_card G tf Y adjA
          have ub := Erdos23Dense.degreeOn_sum_of_adj_le_card G tf Y adjB
          change dy z+dy a ≤ Y.card at ua
          change dy z'+dy b ≤ Y.card at ub
          have la := (xRange a ma).1
          have lb := (xRange b mb).1
          have equal := xUniq a ma (by omega) b mb (by omega)
          have adjB' : G.Adj z' a := by rw [equal]; exact adjB
          exact tf {a,z,z'} (is3Clique_triple_iff.mpr ⟨adjA.symm,adjB'.symm,adj⟩)
        · have yOne : Y.card = 1 := by omega
          have d0 (v : V) (hv : v ∈ R) : dx v = 0 := by
            obtain ⟨sync,_,_⟩ := rPieces v hv
            by_contra! hn
            obtain ⟨a,ha,adjA⟩ := neighbor_of_degree_pos G X (show 0 < dx v by omega)
            have ub := Erdos23Dense.degreeOn_sum_of_adj_le_card G tf Y adjA
            change dy v+dy a ≤ Y.card at ub
            have lb := (xRange a ha).1
            omega
          have := d0 z hz
          have := d0 z' hz'
          omega
      have zero : (∑ z ∈ R, dr z) = 0 :=
        sum_eq_zero fun z hz => zero_from_independent G rInd (by rfl) hz
      have bound (z : V) (hz : z ∈ R) : du z ≤ 3 := by
        obtain ⟨_,hx,_⟩ := rPieces z hz
        obtain ⟨_,toJ⟩ := rNormal small z hz
        rw [uParts]
        omega
      have agg := sum_le_sum (s := R) bound
      simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at agg
      omega

end N5Reduction
