import IndependentCoreCoverageBridge
import IndependentCoreWeighted

/-! Exclude the twenty-eight-edge sharp core when the original graph has at least 88 edges. -/

namespace N5Reduction

open Finset SimpleGraph IndependentCoreSlope Erdos23Enumeration.IndependentCoreLayout
open scoped Classical

theorem graphProfile_admissible {β : Type*} [Fintype β] [DecidableEq β]
    (B : SimpleGraph β) (I : Finset β)
    (size : Fintype.card β = 13) (tf : B.CliqueFree 3)
    (ind : ∀ i ∈ I, ∀ j ∈ I, ¬ B.Adj i j) (h₁ : 4 ≤ I.card) (h₂ : I.card ≤ 9) :
    let e := B.edgeFinset.card
    let D := ∑ y, B.degree y ^ 2
    let K := ∑ y ∈ I, B.degree y
    profileAllowed e D I.card K ∧ graphProfilePenalty B I ≤ profilePenalty I.card K := by
  let e := B.edgeFinset.card
  let K := ∑ y ∈ I, B.degree y
  have cards : Iᶜ.card = 13 - I.card := by rw [card_compl, size]
  have ⟨hK, rem⟩ := Erdos23Catalogue.independent_incidence_bound B tf I ind (by omega)
  have ⟨cross, penalty⟩ := Erdos23Catalogue.independent_neighborhood_penalty B I ind
  have degSum := sum_add_sum_compl I (fun y => B.degree y)
  rw [B.sum_degrees_eq_twice_card_edges] at degSum
  have rest : (∑ y ∈ Iᶜ, B.degree y) = 2 * e - K := by
    change K + (∑ y ∈ Iᶜ, B.degree y) = 2 * e at degSum
    omega
  have sq := Nat.add_le_add (minimumSquares_le I (fun y => B.degree y))
    (minimumSquares_le Iᶜ (fun y => B.degree y))
  rw [rest, cards, sum_add_sum_compl] at sq
  rw [cards] at rem cross penalty
  refine ⟨⟨h₁,h₂,hK,cross,rem,sq⟩, ?_⟩
  have pen : graphProfilePenalty B I = ∑ v,
      min ((I.filter (B.Adj v)).card) (I.card - (I.filter (B.Adj v)).card) := by
    unfold graphProfilePenalty
    apply sum_congr rfl
    intro v _
    have split := card_filter_add_card_filter_not (B.Adj v) (s := I)
    congr 1
    omega
  rw [pen]
  exact penalty

set_option maxHeartbeats 1500000 in
/-- The sharp complementary core cannot have 28 edges in this edge range. -/
theorem independentCore_e28_impossible_of_87 (G : SimpleGraph V) (S : Finset V) (size : S.card = 12)
    (tf : G.CliqueFree 3) (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (cap : ∀ x, G.degree x ≤ 9) (minDegree : G.edgeFinset.card ≤ 100 → ∀ x, 4 ≤ G.degree x)
    (bad : ∀ c, 52 ≤ loss G c univ) (edgeLo : 87 ≤ G.edgeFinset.card)
    (edges28 : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 28) : False := by
  let T := Sᶜ
  let U := ↑(↑T : Set V)
  let B := G.induce (T : Set V)
  let m := G.edgeFinset.card
  let D := ∑ y, B.degree y ^ 2
  let I (a : V) : Finset U := univ.filter (fun y => G.Adj a y)
  let H (a : V) := (I a).card
  let K (a : V) := ∑ y ∈ I a, B.degree y
  let L (a : V) := coreNeighborhoodPenalty G T a
  let d (y : V) := ∑ z ∈ T, w G y z
  let cross (y : V) := ∑ a ∈ S, if y ∈ coreProfile G T a then (1 : ℕ) else 0
  let deficit (y : V) := 9 - G.degree y
  have tailSize : T.card = 13 := by
    rw [show T = Sᶜ from rfl, card_compl, size]
    decide
  have tailOrder : Fintype.card U = 13 := by simp [U, tailSize]
  have eB : B.edgeFinset.card = 28 := edges28
  have hSharp := (independentCore_sharp G S size tf ind cap minDegree bad).1
  change sharpCore B.edgeFinset.card D at hSharp
  rw [eB] at hSharp
  obtain ⟨loD, _⟩ : 246 ≤ D ∧ D ≤ 260 := by simpa [sharpCore] using hSharp
  have ⟨dBound', tightD⟩ := independentCore_28_squares G S size tf ind cap bad edges28
  change D = 244 ∨ D = 246 at tightD
  have exactD : D = 246 := by omega
  have degreeSum : (∑ y, B.degree y) = 56 := by
    rw [B.sum_degrees_eq_twice_card_edges, eB]
  have reindex (f : V → ℕ) : (∑ y : U, f y) = ∑ y ∈ T, f y :=
    (sum_subtype T (p := fun y => y ∈ (T : Set V)) (fun _ => Iff.rfl) f).symm
  have degreeB (y : U) : B.degree y = d y := by
    rw [← B.card_neighborFinset_eq_degree, B.neighborFinset_eq_filter, card_filter]
    exact reindex (w G y)
  have dSum : (∑ y ∈ T, d y) = 56 := by
    rw [← reindex]
    simpa only [degreeB] using degreeSum
  have dSq : (∑ y ∈ T, d y ^ 2) = D := by
    calc
      _ = ∑ y : U, d (y : V) ^ 2 := (reindex (fun y => d y ^ 2)).symm
      _ = D := by
        unfold D
        apply sum_congr rfl
        intro y _
        rw [degreeB y]
  have cardProfile (a : V) : H a = (coreProfile G T a).card := by
    simp only [H, I, coreProfile, card_filter]
    exact reindex (fun y => if G.Adj a y then 1 else 0)
  have cardEq (a : V) (ha : a ∈ S) : H a = G.degree a := by
    rw [cardProfile, ← G.card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp only [coreProfile, mem_filter, T, mem_compl, mem_neighborFinset]
    exact ⟨And.right, fun hadj => ⟨fun hy => ind a ha y hy hadj, hadj⟩⟩
  have hsCross : (∑ a ∈ S, H a) = m - 28 := by
    have count := coreProfile_edge_count G S ind
    change 2 * (∑ a ∈ S, (coreProfile G T a).card) + (∑ y ∈ T, d y) = 2*m at count
    rw [dSum] at count
    simp_rw [← cardProfile] at count
    omega
  have mHi : m ≤ 89 := by
    have h := independentCore_capacity G S 9 cap
    change (∑ a ∈ S, (coreProfile G T a).card) + (∑ y ∈ T, d y) ≤ T.card * 9 at h
    simp_rw [← cardProfile, hsCross, dSum, tailSize] at h
    omega
  have crossSum : (∑ y ∈ T, cross y) = ∑ a ∈ S, H a := by
    unfold cross
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [cardProfile, ← card_filter]
    congr 1
    ext y
    simp only [coreProfile, mem_filter]
    tauto
  have capEq (y : V) (hy : y ∈ T) : cross y + d y = G.degree y :=
    coreProfile_capacity G S hy
  have coreDegrees : (∑ y ∈ T, G.degree y) = (m - 28) + 56 := by
    calc
      _ = ∑ y ∈ T, (cross y + d y) := sum_congr rfl (fun y hy => (capEq y hy).symm)
      _ = _ := by rw [sum_add_distrib, crossSum, hsCross, dSum]
  have deficitSum : (∑ y ∈ T, deficit y) = 89 - m := by
    have h : (∑ y ∈ T, (deficit y + G.degree y)) = ∑ _y ∈ T, 9 :=
      sum_congr rfl (fun y _ => Nat.sub_add_cancel (cap y))
    rw [sum_add_distrib, coreDegrees, sum_const, nsmul_eq_mul, tailSize] at h
    omega
  have incidence : (∑ a ∈ S, K a) = ∑ y ∈ T, d y * cross y := by
    have line (a : V) : K a = ∑ y ∈ T, if G.Adj a y then d y else 0 := by
      simp only [K, I, sum_filter, degreeB]
      exact reindex (fun y => if G.Adj a y then d y else 0)
    simp only [line]
    rw [sum_comm]
    apply sum_congr rfl
    intro y hy
    dsimp only [cross]
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    by_cases adj : G.Adj a y <;> simp [coreProfile, hy, adj]
  have used :
      (∑ a ∈ S, K a) + D + (∑ y ∈ T, d y * deficit y) = 504 := by
    have point := sum_congr (s₁ := T) rfl fun y hy => calc
        d y * cross y + d y ^ 2 + d y * deficit y =
            d y * (cross y + d y + deficit y) := by ring
        _ = 9 * d y := by
          dsimp only [deficit]
          rw [capEq y hy, Nat.add_sub_of_le (cap y), mul_comm]
    simp only [sum_add_distrib, ← mul_sum, ← incidence, dSq, dSum] at point
    exact point
  have deficitWeighted : (∑ y ∈ T, d y * deficit y) ≤ 5 * (89 - m) := by
    rw [← deficitSum, mul_sum]
    exact sum_le_sum fun y hy => Nat.mul_le_mul_right _ (dBound' y hy)
  have incidenceLower : 258 - 5 * (89 - m) ≤ ∑ a ∈ S, K a := by
    omega
  have perProfile (a : V) (ha : a ∈ S) :
      profileAllowed 28 D (H a) (K a) ∧ L a ≤ profilePenalty (H a) (K a) := by
    have tfB : B.CliqueFree 3 := tf.comap (Embedding.induce _).isContained
    have indI : ∀ x ∈ I a, ∀ y ∈ I a, ¬ B.Adj x y := by
      intro x hx y hy edge
      exact tf {a,(x : V),(y : V)} (is3Clique_triple_iff.mpr
        ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2,edge⟩)
    have allowed := graphProfile_admissible B (I a) tailOrder tfB indI
      ((minDegree (by omega) a).trans_eq (cardEq a ha).symm)
      ((cardEq a ha).trans_le (cap a))
    have same : graphProfilePenalty B (I a) = L a :=
      graphProfilePenalty_induce G T a (I a) (fun y => by simp [I])
    change profileAllowed B.edgeFinset.card D (H a) (K a) ∧
      graphProfilePenalty B (I a) ≤ profilePenalty (H a) (K a) at allowed
    rwa [eB, same] at allowed
  have cutLower := coreNeighborhoodPenalty_lower G S size tf ind bad
  change 338 + D ≤ 13 * B.edgeFinset.card + ∑ a ∈ S, L a at cutLower
  rw [eB, exactD] at cutLower
  exact e28_contradiction_of_tight_degrees S size edgeLo mHi H K L hsCross incidenceLower cutLower
    (fun a ha => exactD ▸ (perProfile a ha).1) (fun a ha => (perProfile a ha).2)

theorem independentCore_e28_impossible (G : SimpleGraph V) (S : Finset V) (size : S.card = 12)
    (tf : G.CliqueFree 3) (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (cap : ∀ x, G.degree x ≤ 9) (minDegree : G.edgeFinset.card ≤ 100 → ∀ x, 4 ≤ G.degree x)
    (bad : ∀ c, 52 ≤ loss G c univ) (edgeLo : 88 ≤ G.edgeFinset.card)
    (edges28 : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 28) : False :=
  independentCore_e28_impossible_of_87 G S size tf ind cap minDegree bad (by omega) edges28

end N5Reduction
