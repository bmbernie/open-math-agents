import IndependentCore28BaseReplay

/-! A checked histogram screen supplies the finite cases for the graph certificate. -/

namespace N5Reduction.Core28Histograms

open Finset SimpleGraph
open scoped Classical

theorem actual_mem_screen (G : SimpleGraph V) (S : Finset V) (size : S.card = 11)
    (tf : G.CliqueFree 3) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (cap : ∀ a, G.degree a ≤ 9) (minimum : ∀ a, 4 ≤ G.degree a)
    (bad : ∀ c, 52 ≤ loss G c univ)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 28)
    {H : ℕ} (edgeCount : G.edgeFinset.card = H+28)
    {cores : List CoreStat} {profiles : List ProfileStat} {cases : List Case}
    (coreExact : (coreCandidates H).map coreStat = cores)
    (profileExact : (profileCandidates H).map profileStat = profiles)
    (checked : screenCases cores profiles = cases) :
    let T := Sᶜ
    let c (y : V) := (degreeOn G T y,degreeOn G S y)
    let h (a : V) := (0,(coreProfile G T a).card)
    (histogram coreTypes T c,histogram profileTypes S h) ∈ cases := by
  let T := Sᶜ
  let c (y : V) := (degreeOn G T y,degreeOn G S y)
  let h (a : V) := (0,(coreProfile G T a).card)
  let N := ∑ a ∈ S, (h a).2
  let B := histogram coreTypes T c
  let A := histogram profileTypes S h
  have hSum : N+28 = G.edgeFinset.card :=
    (core_28_type_parameters G S size tf ind cap minimum bad saturated edges).2.2.2.1
  have hN : N = H := by omega
  have enumerated := actual_mem G S size tf ind cap minimum bad saturated edges
  change B ∈ coreCandidates N ∧ A ∈ profileCandidates N at enumerated
  rw [hN] at enumerated
  have Bmem : coreStat B ∈ cores := by
    rw [← coreExact]
    exact List.mem_map.mpr ⟨B,enumerated.1,rfl⟩
  have Amem : profileStat A ∈ profiles := by
    rw [← profileExact]
    exact List.mem_map.mpr ⟨A,enumerated.2,rfl⟩
  have pass : pairCandidate B A = true :=
    actual_pairCandidate G S size tf ind cap minimum bad saturated edges
  rw [← checked]
  exact screenCases_coverage Bmem Amem pass

theorem eliminates_screen (G : SimpleGraph V) (S : Finset V) (size : S.card = 11)
    (tf : G.CliqueFree 3) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (cap : ∀ a, G.degree a ≤ 9) (minimum : ∀ a, 4 ≤ G.degree a)
    (bad : ∀ c, 52 ≤ loss G c univ)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 28)
    {H : ℕ} (edgeCount : G.edgeFinset.card = H+28)
    {cores : List CoreStat} {profiles : List ProfileStat} {cases : List Case}
    (coreExact : (coreCandidates H).map coreStat = cores)
    (profileExact : (profileCandidates H).map profileStat = profiles)
    (checked : screenCases cores profiles = cases)
    (witnesses : ∀ k ∈ cases, Nonempty (BaseWitness k.1 k.2)) : False := by
  obtain ⟨witness⟩ := witnesses _ (actual_mem_screen G S size tf ind cap minimum bad saturated
    edges edgeCount coreExact profileExact checked)
  exact BaseWitness.eliminates G S size tf ind cap minimum bad saturated edges witness

end N5Reduction.Core28Histograms
