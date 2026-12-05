import IndependentCore28Slopes

/-! A finite enumeration of weighted histograms of the core and its profiles. -/

namespace N5Reduction.Core28Histograms

abbrev TypeCode := ℕ × ℕ

def coreTypes : List TypeCode := [(5,3), (5,4), (4,2), (4,3), (4,4), (4,5), (3,1), (3,2), (3,3), (3,4), (3,5), (3,6), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8)]
def profileTypes : List TypeCode := [(0,8),(0,7),(0,6),(0,5),(0,4)]

theorem coreTypes_complete : ∀ b x : Fin 10,
    1 ≤ b.val → b.val ≤ 5 → 1 ≤ x.val → b.val ≤ x.val+2 →
    4 ≤ b.val+x.val → b.val+x.val ≤ 9 → (b.val,x.val) ∈ coreTypes := by
  decide +kernel

theorem profileTypes_complete : ∀ h : Fin 9, 4 ≤ h.val → (0,h.val) ∈ profileTypes := by
  decide +kernel

def slack (t : TypeCode) : ℕ :=
  t.2*(t.1+2-t.2)+t.2+10-5*t.1

def five (t : TypeCode) : ℕ := if t.1 = 5 then 1 else 0

theorem gain_tangent : ∀ t ∈ coreTypes, 5*t.1 ≤ t.2*(t.1+2-t.2)+t.2+10 := by
  decide +kernel

def weight (val : TypeCode → ℕ) : List TypeCode → List ℕ → ℕ
  | t::ts, n::ns => n*val t+weight val ts ns
  | _, _ => 0

def maxWeight (val : TypeCode → ℕ) : List TypeCode → ℕ
  | [] => 0
  | t::ts => max (val t) (maxWeight val ts)

def minWeight (val : TypeCode → ℕ) : List TypeCode → ℕ
  | [] => 100
  | t::ts => min (val t) (minWeight val ts)

private theorem weight_upper (val : TypeCode → ℕ) (ts : List TypeCode) (ns : List ℕ) :
    weight val ts ns ≤ ns.sum*maxWeight val ts := by
  induction ts generalizing ns with
  | nil => simp [weight,maxWeight]
  | cons t ts ih =>
    cases ns with
    | nil => simp [weight]
    | cons n ns =>
      have a := Nat.mul_le_mul_left n (le_max_left (val t) (maxWeight val ts))
      have b := (ih ns).trans (Nat.mul_le_mul_left ns.sum (le_max_right (val t) (maxWeight val ts)))
      simpa only [weight, maxWeight, List.sum_cons, Nat.add_mul] using Nat.add_le_add a b

private theorem weight_lower (val : TypeCode → ℕ) (ts : List TypeCode) (ns : List ℕ)
    (len : ts.length = ns.length) : ns.sum*minWeight val ts ≤ weight val ts ns := by
  induction ts generalizing ns with
  | nil =>
    cases ns with
    | nil => simp [weight]
    | cons _ _ => simp at len
  | cons t ts ih =>
    cases ns with
    | nil => simp at len
    | cons n ns =>
      have a := Nat.mul_le_mul_left n (min_le_left (val t) (minWeight val ts))
      have b := (Nat.mul_le_mul_left ns.sum (min_le_right (val t) (minWeight val ts))).trans
        (ih ns (by simpa using len))
      simpa only [weight, minWeight, List.sum_cons, Nat.add_mul] using Nat.add_le_add a b

private theorem weight_add (f g : TypeCode → ℕ) (ts : List TypeCode) (ns : List ℕ) :
    weight (fun t => f t+g t) ts ns = weight f ts ns+weight g ts ns := by
  induction ts generalizing ns with
  | nil => simp [weight]
  | cons t ts ih =>
    cases ns with
    | nil => simp [weight]
    | cons n ns => simp only [weight, ih, Nat.mul_add]; omega

def enumerate : List TypeCode → ℕ → ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | [], n, b, x, _, _ => if n = 0 ∧ b = 0 ∧ x = 0 then [[]] else []
  | t::ts, n, b, x, z, j =>
    if b ≤ n*maxWeight Prod.fst (t::ts) ∧
        b+x ≤ n*maxWeight (fun t => t.1+t.2) (t::ts) ∧
        n*minWeight Prod.snd (t::ts) ≤ x ∧ x ≤ n*maxWeight Prod.snd (t::ts) ∧
        n*minWeight slack (t::ts) ≤ z then
      (List.range (n+1)).flatMap fun c =>
        if c*t.1 ≤ b ∧ c*t.2 ≤ x ∧ c*slack t ≤ z ∧ c*five t ≤ j then
          (enumerate ts (n-c) (b-c*t.1) (x-c*t.2) (z-c*slack t) (j-c*five t)).map (c::·)
        else []
    else []

theorem enumerate_complete (ts : List TypeCode) (ns : List ℕ) {n b x z j : ℕ}
    (len : ts.length = ns.length) (count : ns.sum = n)
    (core : weight Prod.fst ts ns = b) (cross : weight Prod.snd ts ns = x)
    (gain : weight slack ts ns ≤ z) (fives : weight five ts ns ≤ j) :
    ns ∈ enumerate ts n b x z j := by
  induction ts generalizing ns n b x z j with
  | nil =>
    cases ns with
    | nil =>
      simpa [enumerate, weight] using And.intro count.symm (And.intro core.symm cross.symm)
    | cons _ _ => simp at len
  | cons t ts ih =>
    cases ns with
    | nil => simp at len
    | cons c ns =>
      have capB : b ≤ n*maxWeight Prod.fst (t::ts) := by
        simpa only [count,core] using weight_upper Prod.fst (t::ts) (c::ns)
      have capG : b+x ≤ n*maxWeight (fun t => t.1+t.2) (t::ts) := by
        simpa only [weight_add Prod.fst Prod.snd, count,core,cross] using
          weight_upper (fun t => t.1+t.2) (t::ts) (c::ns)
      have loX : n*minWeight Prod.snd (t::ts) ≤ x := by
        simpa only [count,cross] using weight_lower Prod.snd (t::ts) (c::ns) len
      have hiX : x ≤ n*maxWeight Prod.snd (t::ts) := by
        simpa only [count,cross] using weight_upper Prod.snd (t::ts) (c::ns)
      have loZ : n*minWeight slack (t::ts) ≤ z := by
        simpa only [count] using (weight_lower slack (t::ts) (c::ns) len).trans gain
      simp only [List.length_cons, Nat.add_right_cancel_iff] at len
      simp only [List.sum_cons] at count
      simp only [weight] at core cross gain fives
      have hc : c ∈ List.range (n+1) := List.mem_range.mpr (by omega)
      have hcore : c*t.1 ≤ b := by omega
      have hcross : c*t.2 ≤ x := by omega
      have hgain : c*slack t ≤ z := by omega
      have hfives : c*five t ≤ j := by omega
      have checked : b ≤ n*maxWeight Prod.fst (t::ts) ∧
          b+x ≤ n*maxWeight (fun t => t.1+t.2) (t::ts) ∧
          n*minWeight Prod.snd (t::ts) ≤ x ∧ x ≤ n*maxWeight Prod.snd (t::ts) ∧
          n*minWeight slack (t::ts) ≤ z := ⟨capB,capG,loX,hiX,loZ⟩
      rw [enumerate, if_pos checked]
      apply List.mem_flatMap.mpr
      refine ⟨c,hc,?_⟩
      have take : c*t.1 ≤ b ∧ c*t.2 ≤ x ∧ c*slack t ≤ z ∧ c*five t ≤ j :=
        ⟨hcore,hcross,hgain,hfives⟩
      rw [if_pos take]
      apply List.mem_map.mpr
      exact ⟨ns,ih ns len (by omega) (by omega) (by omega) (by omega) (by omega),rfl⟩

def coreCandidates (H : ℕ) : List (List ℕ) :=
  enumerate coreTypes 14 56 H (2*H-118) 5

def profileCandidates (H : ℕ) : List (List ℕ) :=
  enumerate profileTypes 11 0 H (H+110) 0

open Finset SimpleGraph
open scoped Classical

def histogram (ts : List TypeCode) (U : Finset V) (code : V → TypeCode) : List ℕ :=
  ts.map fun t => (U.filter fun y => code y = t).card

theorem coreTypes_nodup : coreTypes.Nodup := by decide +kernel
theorem profileTypes_nodup : profileTypes.Nodup := by decide +kernel

theorem weight_histogram (ts : List TypeCode) (U : Finset V) (code : V → TypeCode)
    (nodup : ts.Nodup) (covers : ∀ y ∈ U, code y ∈ ts) (val : TypeCode → ℕ) :
    weight val ts (histogram ts U code) = ∑ y ∈ U, val (code y) := by
  have weights : weight val ts (histogram ts U code) =
      ∑ t ∈ ts.toFinset, ((U.filter fun y => code y = t).card)*val t := by
    clear covers
    induction ts with
    | nil => simp [weight]
    | cons t ts ih =>
      obtain ⟨hnot,hn⟩ := List.nodup_cons.mp nodup
      have ht : t ∉ ts.toFinset := by simpa using hnot
      simp only [List.toFinset_cons, sum_insert ht]
      change _+weight val ts (histogram ts U code) = _+_
      rw [ih hn]
  rw [weights]
  simp_rw [card_filter, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  have inT : code y ∈ ts.toFinset := by simpa using covers y hy
  simp [inT]

theorem histogram_total (ts : List TypeCode) (U : Finset V) (code : V → TypeCode)
    (nodup : ts.Nodup) (covers : ∀ y ∈ U, code y ∈ ts) :
    (histogram ts U code).sum = U.card := by
  have eq : weight (fun _ => 1) ts (histogram ts U code) = (histogram ts U code).sum := by
    clear nodup covers
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      change (U.filter (fun y => code y = t)).card*1+weight (fun _ => 1) ts (histogram ts U code) =
        (U.filter (fun y => code y = t)).card+(histogram ts U code).sum
      rw [mul_one, ih]
  simpa only [eq,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using
    weight_histogram ts U code nodup covers (fun _ => 1)

theorem actual_mem (G : SimpleGraph V) (S : Finset V) (size : S.card = 11)
    (tf : G.CliqueFree 3) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (cap : ∀ a, G.degree a ≤ 9) (minimum : ∀ a, 4 ≤ G.degree a)
    (bad : ∀ c, 52 ≤ loss G c univ)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 28) :
    let T := Sᶜ
    let c (y : V) := (degreeOn G T y, degreeOn G S y)
    let h (a : V) := (0,(coreProfile G T a).card)
    let H := ∑ a ∈ S, (h a).2
    histogram coreTypes T c ∈ coreCandidates H ∧
      histogram profileTypes S h ∈ profileCandidates H := by
  let T := Sᶜ
  let b := degreeOn G T
  let x := degreeOn G S
  let c (y : V) := (b y,x y)
  let h (a : V) := (0,(coreProfile G T a).card)
  let H := ∑ a ∈ S, (h a).2
  have types := core_28_type_parameters G S size tf ind cap minimum bad saturated edges
  change (∀ y ∈ T, 1 ≤ b y ∧ b y ≤ 5 ∧ 1 ≤ x y ∧
    b y ≤ x y+2 ∧ 4 ≤ b y+x y ∧ b y+x y ≤ 9) ∧
    ((∑ y ∈ T, b y) = 56) ∧ ((∑ y ∈ T, x y) = H) ∧ (H+28 = G.edgeFinset.card) ∧
    ((∑ y ∈ T, x y*(b y+2-x y)) ≤ H+22) ∧
    (∀ a ∈ S, 4 ≤ (h a).2 ∧ (h a).2 ≤ 8) at types
  obtain ⟨bounds,bSum,xSum,_,gain,profiles⟩ := types
  have sizeT : T.card = 14 := by
    rw [show T = Sᶜ from rfl, card_compl, size]
    decide
  have covers (y : V) (hy : y ∈ T) : c y ∈ coreTypes := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := bounds y hy
    exact coreTypes_complete ⟨b y, by omega⟩ ⟨x y, by omega⟩ h₁ h₂ h₃ h₄ h₅ h₆
  have support (a : V) (ha : a ∈ S) : h a ∈ profileTypes := by
    obtain ⟨lo,hi⟩ := profiles a ha
    exact profileTypes_complete ⟨(h a).2, by omega⟩ lo
  have gainSum : (∑ y ∈ T, slack (c y)) ≤ 2*H-118 := by
    have point (y : V) (hy : y ∈ T) :
        slack (c y)+5*b y = x y*(b y+2-x y)+x y+10 :=
      Nat.sub_add_cancel (gain_tangent (c y) (covers y hy))
    have total := sum_congr (s₁ := T) rfl point
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, sizeT, bSum, xSum] at total
    omega
  have fives : (∑ y ∈ T, five (c y)) ≤ 5 := by
    have bound := core_28_fives_card G S tf ind cap bad edges
    rw [card_filter] at bound
    exact bound
  have profileGain : (∑ a ∈ S, slack (h a)) ≤ H+110 := by
    have each (a : V) (ha : a ∈ S) : slack (h a) = (h a).2+10 := by
      have h₄ := (profiles a ha).1
      have h₂ : 2-(h a).2 = 0 := by omega
      simp [slack, h, show 2-(coreProfile G T a).card = 0 from h₂]
    have total := sum_congr (s₁ := S) rfl each
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, size] at total
    exact total.le
  change histogram coreTypes T c ∈ coreCandidates H ∧
    histogram profileTypes S h ∈ profileCandidates H
  have wc := weight_histogram coreTypes T c coreTypes_nodup covers
  have wp := weight_histogram profileTypes S h profileTypes_nodup support
  constructor
  · apply enumerate_complete
    · simp [histogram]
    · rw [histogram_total _ _ _ coreTypes_nodup covers, sizeT]
    · exact (wc Prod.fst).trans bSum
    · exact (wc Prod.snd).trans xSum
    · exact (wc slack).trans_le gainSum
    · exact (wc five).trans_le fives
  · apply enumerate_complete
    · simp [histogram]
    · rw [histogram_total _ _ _ profileTypes_nodup support, size]
    · simpa [h] using wp Prod.fst
    · exact wp Prod.snd
    · exact (wp slack).trans_le profileGain
    · simpa [h,five] using (wp five).le

end N5Reduction.Core28Histograms
