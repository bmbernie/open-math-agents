import IndependentCore28Enumerate

/-! Evaluate the overlap inequalities from finite histograms. -/

namespace N5Reduction.Core28Histograms

open Finset SimpleGraph
open scoped Classical

def rowSum (val : TypeCode → ℕ → ℤ) : List TypeCode → List ℕ → ℤ
  | t::ts, n::ns => val t n+rowSum val ts ns
  | _, _ => 0

private theorem rowSum_histogram (val : TypeCode → ℕ → ℤ)
    (ts : List TypeCode) (S : Finset V) (code : V → TypeCode) (nodup : ts.Nodup) :
    rowSum val ts (histogram ts S code) =
      ∑ t ∈ ts.toFinset, val t ((S.filter fun a => code a = t).card) := by
  rw [List.sum_toFinset _ nodup]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases List.nodup_cons.mp nodup with
    | intro _ hn =>
      change val t _ + rowSum val ts (histogram ts S code) = val t _+_
      rw [ih hn]
      rfl

theorem histogram_rowSum (val : TypeCode → ℕ → ℤ)
    (ts : List TypeCode) (S : Finset V) (code : V → TypeCode) (nodup : ts.Nodup) :
    rowSum val ts (histogram ts S code) =
      ∑ t ∈ ts.toFinset, val t ((S.filter fun a => code a = t).card) :=
  rowSum_histogram val ts S code nodup

theorem histogram_rowSum_weight (val : TypeCode → ℤ) (ts : List TypeCode) (S : Finset V)
    (code : V → TypeCode) (nodup : ts.Nodup) (covers : ∀ y ∈ S, code y ∈ ts) :
    rowSum (fun t n => (n : ℤ)*val t) ts (histogram ts S code) = ∑ y ∈ S, val (code y) := by
  have into (y : V) (hy : y ∈ S) : code y ∈ ts.toFinset := by simpa using covers y hy
  have grouped := sum_fiberwise_of_maps_to' into val
  rw [histogram_rowSum _ _ _ _ nodup]
  simpa only [sum_const, nsmul_eq_mul] using grouped

def pairRow (i : Fin 4) (ns : List ℕ) : ℤ :=
  rowSum (fun a n => rowSum (fun b m =>
    (n*(m-(if a = b then 1 else 0)) : ℕ)*e28PairBound i a.2 b.2) profileTypes ns) profileTypes ns

private theorem pairFilter_card (S : Finset V) (code : V → TypeCode) (a b : TypeCode) :
    (S.offDiag.filter (fun ab => (code ab.1,code ab.2) = (a,b))).card =
      (S.filter fun v => code v = a).card *
        ((S.filter fun v => code v = b).card - (if a = b then 1 else 0)) := by
  by_cases h : a = b
  · subst b
    rw [if_pos rfl, ← card_offDiag_mul]
    apply congrArg Finset.card
    ext z
    simp only [mem_filter, mem_offDiag, Prod.mk.injEq]
    tauto
  · rw [if_neg h, Nat.sub_zero, ← card_product]
    apply congrArg Finset.card
    ext z
    simp only [mem_filter, mem_offDiag, mem_product, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h₁,h₂,_⟩,e₁,e₂⟩
      exact ⟨⟨h₁,e₁⟩,h₂,e₂⟩
    · rintro ⟨⟨h₁,e₁⟩,h₂,e₂⟩
      have ne : z.1 ≠ z.2 := fun eq => h (e₁.symm.trans ((congrArg code eq).trans e₂))
      exact ⟨⟨h₁,h₂,ne⟩,e₁,e₂⟩

theorem pairRow_histogram (i : Fin 4) (S : Finset V) (code : V → TypeCode)
    (covers : ∀ a ∈ S, code a ∈ profileTypes) :
    pairRow i (histogram profileTypes S code) =
      ∑ ab ∈ S.offDiag, e28PairBound i (code ab.1).2 (code ab.2).2 := by
  let M := profileTypes.toFinset
  let f (p : TypeCode × TypeCode) := e28PairBound i p.1.2 p.2.2
  let g (p : V × V) := (code p.1,code p.2)
  have into (p : V × V) (hp : p ∈ S.offDiag) : g p ∈ M ×ˢ M := by
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hp
    exact mem_product.mpr ⟨by simpa [M] using covers p.1 ha,by simpa [M] using covers p.2 hb⟩
  have projected := sum_fiberwise_of_maps_to' into f
  rw [sum_product] at projected
  change (∑ a ∈ M, ∑ b ∈ M,
    ∑ p ∈ S.offDiag.filter (fun p => (code p.1,code p.2) = (a,b)), e28PairBound i a.2 b.2) =
      ∑ p ∈ S.offDiag, e28PairBound i (code p.1).2 (code p.2).2 at projected
  simp only [sum_const, nsmul_eq_mul, pairFilter_card] at projected
  unfold pairRow
  rw [rowSum_histogram _ _ _ _ profileTypes_nodup]
  simp_rw [rowSum_histogram _ _ _ _ profileTypes_nodup]
  exact projected

def score (i : Fin 4) (core profile : List ℕ) : ℤ :=
  let P := weight (fun t => t.2.choose 2) coreTypes core
  let K := weight (fun t => t.1*t.2) coreTypes core
  let H₂ := weight (fun t => t.2*(t.2-1)) profileTypes profile
  pairRow i profile + 2*(e28SlopeR i : ℤ)*P +
    2*(e28SlopeS i : ℤ)*(22+2*P-K)-2*(e28SlopeQ i : ℤ)*(H₂-189)

def pairCandidate (core profile : List ℕ) : Bool :=
  let P := weight (fun t => t.2.choose 2) coreTypes core
  let K := weight (fun t => t.1*t.2) coreTypes core
  decide (K ≤ 22+2*P) && (List.finRange 4).all (fun i => decide (0 ≤ score i core profile))

theorem actual_pairCandidate (G : SimpleGraph V) (S : Finset V) (size : S.card = 11)
    (tf : G.CliqueFree 3) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (cap : ∀ a, G.degree a ≤ 9) (minimum : ∀ a, 4 ≤ G.degree a)
    (bad : ∀ c, 52 ≤ loss G c univ)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 28) :
    let T := Sᶜ
    let c (y : V) := (degreeOn G T y,degreeOn G S y)
    let h (a : V) := (0,(coreProfile G T a).card)
    pairCandidate (histogram coreTypes T c) (histogram profileTypes S h) = true := by
  let T := Sᶜ
  let b := degreeOn G T
  let x := degreeOn G S
  let c (y : V) := (b y,x y)
  let h (a : V) := (0,(coreProfile G T a).card)
  let P := ∑ y ∈ T, (x y).choose 2
  let K := ∑ y ∈ T, x y*b y
  let H₂ := ∑ a ∈ S, (h a).2*((h a).2-1)
  let B := histogram coreTypes T c
  let A := histogram profileTypes S h
  have types := core_28_type_parameters G S size tf ind cap minimum bad saturated edges
  have covers (y : V) (hy : y ∈ T) : c y ∈ coreTypes := by
    obtain ⟨d₁,d₂,d₃,d₄,d₅,d₆⟩ := types.1 y hy
    change 1 ≤ b y at d₁
    change b y ≤ 5 at d₂
    change 1 ≤ x y at d₃
    change b y ≤ x y+2 at d₄
    change 4 ≤ b y+x y at d₅
    change b y+x y ≤ 9 at d₆
    exact coreTypes_complete ⟨b y, by omega⟩ ⟨x y, by omega⟩ d₁ d₂ d₃ d₄ d₅ d₆
  have support (a : V) (ha : a ∈ S) : h a ∈ profileTypes := by
    obtain ⟨d₁,d₂⟩ := types.2.2.2.2.2 a ha
    change 4 ≤ (h a).2 at d₁
    change (h a).2 ≤ 8 at d₂
    exact profileTypes_complete ⟨(h a).2, by omega⟩ d₁
  have pEq : weight (fun t => t.2.choose 2) coreTypes B = P :=
    weight_histogram coreTypes T c coreTypes_nodup covers _
  have kEq : weight (fun t => t.1*t.2) coreTypes B = K := by
    calc
      _ = ∑ y ∈ T, b y*x y := weight_histogram coreTypes T c coreTypes_nodup covers _
      _ = K := sum_congr rfl fun y _ => Nat.mul_comm ..
  have hEq : weight (fun t => t.2*(t.2-1)) profileTypes A = H₂ :=
    weight_histogram profileTypes S h profileTypes_nodup support _
  have bounds := (coreOverlap_bounds G S (le_of_eq size) tf ind cap bad).2.1
  change S.card*26+K+_ ≤ S.card*(G.induce (Sᶜ : Finset V)).edgeFinset.card+2*P at bounds
  rw [size,edges] at bounds
  have nonneg : K ≤ 22+2*P := by omega
  change pairCandidate B A = true
  simp only [pairCandidate, pEq, kEq, decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true]
  refine ⟨nonneg, fun i _ => ?_⟩
  simp only [score, pEq, kEq, hEq]
  rw [show A = histogram profileTypes S h from rfl, pairRow_histogram i S h support]
  exact core_28_overlap_slope G S size tf ind cap minimum bad saturated edges i

end N5Reduction.Core28Histograms
