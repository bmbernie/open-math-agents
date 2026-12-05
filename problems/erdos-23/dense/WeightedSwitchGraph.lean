import WeightedSwitchRows
import Erdos23DegreeSeven91

/-! A checked weighted switch obstruction rules out any copy in the complementary core. -/

namespace Erdos23SwitchSat

open Finset SimpleGraph N5Reduction
open scoped Classical

noncomputable def edgeMatrix {n : ℕ} (G : SimpleGraph V) (f : Fin n ↪ V) (ab : Edge n) : Bool :=
  decide (G.Adj (f ab.1) (f ab.2))

private theorem mass_image {n : ℕ} (G : SimpleGraph V) (f : Fin n ↪ V) (U : Finset (Fin n)) :
    mass G (U.image f) = 2*(liveEdges (edgeMatrix G f) U).card := by
  let A := edgeMatrix G f
  let E := (U ×ˢ U).filter (fun p => A p = true)
  let lower := ((U ×ˢ U).filter (fun p => p.2 < p.1)).filter (fun p => A p = true)
  let upper := liveEdges A U
  have sym (p : Edge n) : A p.swap = A p := by
    simp [A,edgeMatrix,G.adj_comm]
  have noLoop (a : Fin n) : A (a,a) = false := by simp [A,edgeMatrix]
  have dis : Disjoint upper lower := disjoint_left.mpr fun p hu hl =>
    (not_lt_of_ge (le_of_lt (mem_filter.mp (mem_filter.mp hu).1).2))
      (mem_filter.mp (mem_filter.mp hl).1).2
  have split : E = upper ∪ lower := by
    ext p
    simp only [E,upper,lower,liveEdges,pairs,mem_filter,mem_union]
    constructor
    · rintro ⟨inside,edge⟩
      rcases lt_trichotomy p.1 p.2 with hi | equal | lo
      · exact Or.inl ⟨⟨inside,hi⟩,edge⟩
      · have loop : p = (p.1,p.1) := Prod.ext rfl equal.symm
        rw [loop,noLoop] at edge
        cases edge
      · exact Or.inr ⟨⟨inside,lo⟩,edge⟩
    · rintro (⟨⟨inside,_⟩,edge⟩ | ⟨⟨inside,_⟩,edge⟩) <;> exact ⟨inside,edge⟩
  have relabel : upper.map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding = lower := by
    ext p
    constructor
    · rintro hp
      obtain ⟨q,hq,eq⟩ := mem_map.mp hp
      change q.swap = p at eq
      subst p
      obtain ⟨hpairs,edge⟩ := mem_filter.mp hq
      obtain ⟨inside,order⟩ := mem_filter.mp hpairs
      obtain ⟨h₁,h₂⟩ := mem_product.mp inside
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h₂,h₁⟩,order⟩,by rwa [sym]⟩
    · intro hp
      obtain ⟨hpairs,edge⟩ := mem_filter.mp hp
      obtain ⟨inside,order⟩ := mem_filter.mp hpairs
      obtain ⟨h₁,h₂⟩ := mem_product.mp inside
      apply mem_map.mpr
      exact ⟨p.swap,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h₂,h₁⟩,order⟩,by rwa [sym]⟩,
        Prod.swap_swap p⟩
  have equalCard : lower.card = upper.card := by rw [← relabel,card_map]
  have massCard : mass G (U.image f) = E.card := by
    change (∑ a ∈ U.image f, ∑ b ∈ U.image f, w G a b) = E.card
    simp_rw [sum_image (fun a _ b _ h => f.injective h)]
    rw [← sum_product' U U (fun a b => w G (f a) (f b))]
    change (∑ p ∈ U ×ˢ U, w G (f p.1) (f p.2)) = E.card
    rw [show E.card = ∑ p ∈ U ×ˢ U, if A p = true then 1 else 0 from card_filter _ _]
    exact sum_congr rfl fun p _ => by simp [A,edgeMatrix,w]
  rw [massCard,split,card_union_of_disjoint dis,equalCard]
  change upper.card+upper.card = 2*upper.card
  omega

theorem graph_eliminates (G : SimpleGraph V) (S : Finset V) (tf : G.CliqueFree 3)
    (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) (bad : ∀ c, 52 ≤ loss G c univ)
    {n : ℕ} (f : Fin n ↪ V) (gain : Fin n → ℕ) (target : ℕ)
    (inside : ∀ i, f i ∈ Sᶜ)
    (dom : ∀ i, gain i+2*degreeOn G S (f i) ≤ G.degree (f i))
    (budget : (G.induce (Sᶜ : Finset V)).edgeFinset.card ≤ 25+target)
    (abstract : ∀ A : Edge n → Bool,
      (∀ a b c, A (a,b) = true → A (a,c) = true → A (b,c) = true → False) →
      (∀ U, (∑ a ∈ U, gain a)+1 ≤ target+2*(liveEdges A U).card) → False) : False := by
  apply abstract (edgeMatrix G f)
  · intro a b c ab ac bc
    exact tf {f a,f b,f c} (is3Clique_triple_iff.mpr
      ⟨of_decide_eq_true ab,of_decide_eq_true ac,of_decide_eq_true bc⟩)
  · intro U
    have sub : U.image f ⊆ Sᶜ := by
      intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact inside i
    have move := cross_switch_mass_bound G S (U.image f) ind bad sub
    rw [mass_image] at move
    simp_rw [sum_image (fun a _ b _ h => f.injective h)] at move
    have total := sum_le_sum (s := U) fun i _ => dom i
    simp only [sum_add_distrib,← mul_sum] at total
    omega

structure CertifiedSeed (target : ℕ) where
  weights : List ℕ
  sorted : weights.Pairwise (fun a b => b ≤ a)
  excludes : ∀ A : Edge weights.length → Bool,
    (∀ a b c, A (a,b) = true → A (a,c) = true → A (b,c) = true → False) →
    (∀ U, (∑ a ∈ U, weights.get a)+1 ≤ target+2*(liveEdges A U).card) → False

theorem embed_of_threshold_counts {α : Type} [DecidableEq α] (available : Finset α)
    (gain : α → ℕ) (weights : List ℕ)
    (sorted : weights.Pairwise (fun a b => b ≤ a))
    (capacity : ∀ t : ℕ,
      (weights.filter (fun w => decide (t ≤ w))).length ≤
      (available.filter (fun a => t ≤ gain a)).card) :
    ∃ f : Fin weights.length ↪ α, ∀ i, f i ∈ available ∧ weights.get i ≤ gain (f i) := by
  induction weights generalizing available with
  | nil =>
    refine ⟨⟨Fin.elim0,fun i _ _ => Fin.elim0 i⟩,?_⟩
    intro i
    exact Fin.elim0 i
  | cons w ws ih =>
    obtain ⟨allHead,tailSorted⟩ := List.pairwise_cons.mp sorted
    have found : 0 < (available.filter (fun a => w ≤ gain a)).card := by
      have h := capacity w
      simp at h
      omega
    obtain ⟨a,ha⟩ := card_pos.mp found
    obtain ⟨haU,headGain⟩ := mem_filter.mp ha
    have tailCapacity (t : ℕ) :
        (ws.filter (fun w => decide (t ≤ w))).length ≤
          ((available.erase a).filter (fun b => t ≤ gain b)).card := by
      by_cases small : t ≤ w
      · have inFilter : a ∈ available.filter (fun b => t ≤ gain b) :=
          mem_filter.mpr ⟨haU,small.trans headGain⟩
        have eq : (available.erase a).filter (fun b => t ≤ gain b) =
            (available.filter (fun b => t ≤ gain b)).erase a := by
          ext b
          simp only [mem_filter,mem_erase]
          tauto
        rw [eq,card_erase_of_mem inFilter]
        have h := capacity t
        simp [small] at h
        omega
      · have empty : ws.filter (fun w => decide (t ≤ w)) = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro b hb
          obtain ⟨bIn,lower⟩ := List.mem_filter.mp hb
          exact small ((of_decide_eq_true lower).trans (allHead b bIn))
        simp [empty]
    obtain ⟨f,hf⟩ := ih (available.erase a) tailSorted tailCapacity
    let g : Fin (w::ws).length → α := Fin.cases a f
    have injected : Function.Injective g := by
      intro i j
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => intro _; rfl
        | succ j =>
          intro eq
          have missing := (mem_erase.mp (hf j).1).1
          exact (missing eq.symm).elim
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          intro eq
          have missing := (mem_erase.mp (hf i).1).1
          exact (missing eq).elim
        | succ j =>
          intro eq
          have equal := f.injective (show f i = f j from eq)
          rw [equal]
    refine ⟨⟨g,injected⟩,?_⟩
    intro i
    induction i using Fin.cases with
    | zero => exact ⟨haU,headGain⟩
    | succ i => exact ⟨mem_of_mem_erase (hf i).1,(hf i).2⟩

structure GraphSeed where
  target : ℕ
  weights : List ℕ
  sorted : weights.Pairwise (fun a b => b ≤ a)
  bounded : ∀ w ∈ weights, w ≤ 6
  excludes : ∀ (G : SimpleGraph V) (S : Finset V) (f : Fin weights.length ↪ V),
    G.CliqueFree 3 → (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) → (∀ c, 52 ≤ loss G c univ) →
    (∀ i, f i ∈ Sᶜ) → (∀ i, weights.get i+2*degreeOn G S (f i) ≤ G.degree (f i)) →
    (G.induce (Sᶜ : Finset V)).edgeFinset.card ≤ 25+target → False

def CertifiedSeed.toGraphSeed {target : ℕ} (seed : CertifiedSeed target)
    (bounded : ∀ w ∈ seed.weights, w ≤ 6) : GraphSeed :=
  ⟨target,seed.weights,seed.sorted,bounded,fun G S f tf ind bad inside dom budget =>
    graph_eliminates G S tf ind bad f seed.weights.get target inside dom budget seed.excludes⟩

theorem GraphSeed.graph_eliminates (seed : GraphSeed) (G : SimpleGraph V) (S : Finset V)
    (tf : G.CliqueFree 3) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) (bad : ∀ c, 52 ≤ loss G c univ)
    (available : Finset V) (inside : available ⊆ Sᶜ)
    (positive : ∀ a ∈ available, 2*degreeOn G S a ≤ G.degree a)
    (budget : (G.induce (Sᶜ : Finset V)).edgeFinset.card ≤ 25+seed.target)
    (capacity : ∀ t : ℕ, (seed.weights.filter (fun w => decide (t ≤ w))).length ≤
      (available.filter (fun a => t ≤ G.degree a-2*degreeOn G S a)).card) : False := by
  obtain ⟨f,hf⟩ := embed_of_threshold_counts available
    (fun a => G.degree a-2*degreeOn G S a) seed.weights seed.sorted capacity
  apply seed.excludes G S f tf ind bad (fun i => inside (hf i).1) ?_ budget
  intro i
  have point := (hf i).2
  have lower := positive (f i) (hf i).1
  omega

theorem independent_gain_bound (G : SimpleGraph V) (S U : Finset V) (target : ℕ)
    (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (free : ∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b)
    (bad : ∀ c, 52 ≤ loss G c univ) (sub : U ⊆ Sᶜ)
    (positive : ∀ a ∈ U, 2*degreeOn G S a ≤ G.degree a)
    (budget : (G.induce (Sᶜ : Finset V)).edgeFinset.card ≤ 25+target) :
    (∑ a ∈ U, (G.degree a-2*degreeOn G S a))+1 ≤ target := by
  have total := sum_congr (s₁ := U) rfl fun a ha => Nat.sub_add_cancel (positive a ha)
  simp only [sum_add_distrib,← mul_sum] at total
  have move := independentCore_cross_switch_bound G S U ind free sub bad
  omega

end Erdos23SwitchSat
