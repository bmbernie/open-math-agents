import IndependentCore28HistogramScore

/-! Cache the small histogram statistics used in the first overlap screening. -/

namespace N5Reduction.Core28Histograms

structure CoreStat where
  counts : List ℕ
  moment : ℕ
  incidence : ℕ
deriving DecidableEq

structure ProfileStat where
  counts : List ℕ
  orderedPairs : ℕ
  rows : List ℤ
deriving DecidableEq

abbrev Case := List ℕ × List ℕ

def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, w => (w % 16)::unpack n (w / 16)

def enumerateBranch (t : TypeCode) (ts : List TypeCode) (n b x z j c : ℕ) : List (List ℕ) :=
  if c*t.1 ≤ b ∧ c*t.2 ≤ x ∧ c*slack t ≤ z ∧ c*five t ≤ j then
    (enumerate ts (n-c) (b-c*t.1) (x-c*t.2) (z-c*slack t) (j-c*five t)).map (c::·)
  else []

theorem enumerate_step (t : TypeCode) (ts : List TypeCode) (n b x z j : ℕ)
    (checked : b ≤ n*maxWeight Prod.fst (t::ts) ∧
      b+x ≤ n*maxWeight (fun t => t.1+t.2) (t::ts) ∧
      n*minWeight Prod.snd (t::ts) ≤ x ∧ x ≤ n*maxWeight Prod.snd (t::ts) ∧
      n*minWeight slack (t::ts) ≤ z) :
    enumerate (t::ts) n b x z j = (List.range (n+1)).flatMap (enumerateBranch t ts n b x z j) := by
  rw [enumerate, if_pos checked]
  rfl

def coreStat (counts : List ℕ) : CoreStat :=
  ⟨counts, weight (fun t => t.2.choose 2) coreTypes counts, weight (fun t => t.1*t.2) coreTypes counts⟩

def profileStat (counts : List ℕ) : ProfileStat :=
  ⟨counts, weight (fun t => t.2*(t.2-1)) profileTypes counts,
    (List.finRange 4).map fun i => pairRow i counts⟩

def coreLiteral (word moment incidence : ℕ) : CoreStat :=
  ⟨unpack 24 word,moment,incidence⟩

def profileLiteral (word orderedPairs : ℕ) (rows : List ℤ) : ProfileStat :=
  ⟨unpack 5 word,orderedPairs,rows⟩

def screen (core : CoreStat) (profile : ProfileStat) : Bool :=
  decide (core.incidence ≤ 22+2*core.moment) &&
  (List.finRange 4).all (fun i => decide (0 ≤ profile.rows[i.val]! +
    2*(e28SlopeR i : ℤ)*core.moment +
    2*(e28SlopeS i : ℤ)*(22+2*core.moment-core.incidence) -
    2*(e28SlopeQ i : ℤ)*(profile.orderedPairs-189)))

theorem screen_eq_pairCandidate (c a : List ℕ) :
    screen (coreStat c) (profileStat a) = pairCandidate c a := by
  unfold screen pairCandidate coreStat profileStat
  congr 1

def screenCases (cores : List CoreStat) (profiles : List ProfileStat) : List Case :=
  cores.flatMap fun c => (profiles.filter (screen c)).map fun a => (c.counts,a.counts)

theorem screenCases_nil (profiles : List ProfileStat) : screenCases [] profiles = [] := rfl

theorem screenCases_append (a b : List CoreStat) (profiles : List ProfileStat) :
    screenCases (a ++ b) profiles = screenCases a profiles ++ screenCases b profiles := by
  simp only [screenCases, List.flatMap_append]

structure ScreenChunk (profiles : List ProfileStat) where
  cores : List CoreStat
  keep : List Case
  statExact : cores.map (fun c => coreStat c.counts) = cores
  screenExact : screenCases cores profiles = keep

theorem ScreenChunk.stats {profiles : List ProfileStat} (chunks : List (ScreenChunk profiles)) :
    ((chunks.map ScreenChunk.cores).flatten.map CoreStat.counts).map coreStat =
      (chunks.map ScreenChunk.cores).flatten := by
  induction chunks with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.map_map, Function.comp_def]
      at ih ⊢
    rw [c.statExact,ih]

theorem ScreenChunk.screen {profiles : List ProfileStat} (chunks : List (ScreenChunk profiles)) :
    screenCases (chunks.map ScreenChunk.cores).flatten profiles =
      (chunks.map ScreenChunk.keep).flatten := by
  induction chunks with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,List.flatten_cons,screenCases_append,c.screenExact,ih]

theorem screenCases_coverage {c a : List ℕ} {cores : List CoreStat} {profiles : List ProfileStat}
    (cMem : coreStat c ∈ cores) (aMem : profileStat a ∈ profiles) (pass : pairCandidate c a = true) :
    (c,a) ∈ screenCases cores profiles := by
  apply List.mem_flatMap.mpr
  refine ⟨coreStat c,cMem, ?_⟩
  apply List.mem_map.mpr
  refine ⟨profileStat a,List.mem_filter.mpr ⟨aMem,?_⟩,rfl⟩
  rwa [screen_eq_pairCandidate]

end N5Reduction.Core28Histograms
