import WeightedSwitchLinear

/-! Cover every gain histogram avoiding a seed by small upper-bound boxes. -/

namespace Erdos23SwitchSat

abbrev GainBox := Fin 6 → ℕ

def seedCounts (w : List ℕ) : GainBox :=
  fun i => (w.filter (fun a => decide (i.val+1 ≤ a))).length

def profileCounts (p : SwitchProfiles) : GainBox := fun i => p.capacity (i.val+1)

def boxLe (a b : GainBox) : Bool :=
  (List.finRange 6).all fun i => decide (a i ≤ b i)

theorem boxLe_iff (a b : GainBox) : boxLe a b = true ↔ ∀ i, a i ≤ b i := by
  simp [boxLe,List.all_eq_true]

def boxLiteral (values : List ℕ) : GainBox := fun i => values[i.val]!

def restrictBox (box : GainBox) (j : Fin 6) (n : ℕ) : GainBox :=
  fun i => if j ≤ i then min (box i) n else box i

def rejectPieces (box seed : GainBox) : List GainBox :=
  if boxLe seed box then
    (List.finRange 6).filterMap fun j =>
      if seed j = 0 then none else some (restrictBox box j (seed j-1))
  else [box]

theorem rejectPieces_covers (box seed counts : GainBox)
    (mono : ∀ i j, i ≤ j → counts j ≤ counts i)
    (inside : ∀ i, counts i ≤ box i)
    (missing : ¬ ∀ i, seed i ≤ counts i) :
    ∃ next ∈ rejectPieces box seed, ∀ i, counts i ≤ next i := by
  by_cases pass : boxLe seed box = true
  · have witness : ∃ j, counts j < seed j := by
      by_contra! h
      exact missing (fun i => by have := h i; omega)
    obtain ⟨j,tooFew⟩ := witness
    let next := restrictBox box j (seed j-1)
    have nonzero : seed j ≠ 0 := by omega
    have start : next ∈ rejectPieces box seed := by
      simp only [rejectPieces,pass,if_true]
      exact List.mem_filterMap.mpr ⟨j,List.mem_finRange j,by simp [next,nonzero]⟩
    refine ⟨next,start,?_⟩
    intro i
    by_cases later : j ≤ i
    · simp only [next,restrictBox,if_pos later]
      exact le_min (inside i) ((mono j i later).trans (by omega))
    · simpa [next,restrictBox,later] using inside i
  · exact ⟨box,by simp [rejectPieces,pass],inside⟩

def insertBox (boxes : List GainBox) (next : GainBox) : List GainBox :=
  if boxes.any (boxLe next) then boxes else next::boxes.filter (fun old => !(boxLe old next))

private theorem insertBox_covers (boxes : List GainBox) (next a : GainBox)
    (ha : a ∈ next::boxes) : ∃ b ∈ insertBox boxes next, ∀ i, a i ≤ b i := by
  by_cases found : boxes.any (boxLe next) = true
  · rw [insertBox,if_pos found]
    rcases List.mem_cons.mp ha with eq | ha
    · subst a
      obtain ⟨b,hb,inside⟩ := List.any_eq_true.mp found
      exact ⟨b,hb,(boxLe_iff _ _).mp inside⟩
    · exact ⟨a,ha,fun _ => le_rfl⟩
  · rw [insertBox,if_neg found]
    rcases List.mem_cons.mp ha with eq | ha
    · subst a
      exact ⟨next,List.mem_cons_self,fun _ => le_rfl⟩
    · by_cases fits : boxLe a next = true
      · exact ⟨next,List.mem_cons_self,(boxLe_iff _ _).mp fits⟩
      · exact ⟨a,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨ha,by simp_all⟩),fun _ => le_rfl⟩

private theorem foldBoxes_covers (pool boxes : List GainBox) (a : GainBox)
    (ha : a ∈ pool ∨ a ∈ boxes) :
    ∃ b ∈ pool.foldl insertBox boxes, ∀ i, a i ≤ b i := by
  induction pool generalizing boxes a with
  | nil => exact ⟨a,ha.resolve_left (by simp),fun _ => le_rfl⟩
  | cons x xs ih =>
    rcases ha with ha | ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · obtain ⟨b,hb,scale⟩ := insertBox_covers boxes a a List.mem_cons_self
        obtain ⟨c,hc,scale'⟩ := ih (insertBox boxes a) b (Or.inr hb)
        exact ⟨c,hc,fun i => (scale i).trans (scale' i)⟩
      · exact ih (insertBox boxes x) a (Or.inl ha)
    · obtain ⟨b,hb,scale⟩ := insertBox_covers boxes x a (List.mem_cons_of_mem _ ha)
      obtain ⟨c,hc,scale'⟩ := ih (insertBox boxes x) b (Or.inr hb)
      exact ⟨c,hc,fun i => (scale i).trans (scale' i)⟩

def refineBoxes (boxes : List GainBox) (seed : GainBox) : List GainBox :=
  (boxes.flatMap (fun box => rejectPieces box seed)).foldl insertBox []

theorem refineBoxes_covers (boxes : List GainBox) (seed counts : GainBox)
    (mono : ∀ i j, i ≤ j → counts j ≤ counts i)
    (represented : ∃ box ∈ boxes, ∀ i, counts i ≤ box i)
    (missing : ¬ ∀ i, seed i ≤ counts i) :
    ∃ box ∈ refineBoxes boxes seed, ∀ i, counts i ≤ box i := by
  obtain ⟨box,hb,inside⟩ := represented
  obtain ⟨mid,hm,scale⟩ := rejectPieces_covers box seed counts mono inside missing
  have h : mid ∈ boxes.flatMap (fun box => rejectPieces box seed) := List.mem_flatMap.mpr ⟨box,hb,hm⟩
  obtain ⟨result,hr,scale'⟩ := foldBoxes_covers _ [] mid (Or.inl h)
  exact ⟨result,hr,fun i => (scale i).trans (scale' i)⟩

def remainingBoxes (seeds : List (List ℕ)) : List GainBox :=
  seeds.foldl (fun boxes seed => refineBoxes boxes (seedCounts seed)) [fun _ => 16]

theorem remainingBoxes_covers (seeds : List (List ℕ)) (counts : GainBox)
    (mono : ∀ i j, i ≤ j → counts j ≤ counts i) (upper : ∀ i, counts i ≤ 16)
    (missing : ∀ w ∈ seeds, ¬ ∀ i, seedCounts w i ≤ counts i) :
    ∃ box ∈ remainingBoxes seeds, ∀ i, counts i ≤ box i := by
  have loop (seeds : List (List ℕ)) (boxes : List GainBox)
      (represented : ∃ box ∈ boxes, ∀ i, counts i ≤ box i)
      (missing : ∀ w ∈ seeds, ¬ ∀ i, seedCounts w i ≤ counts i) :
      ∃ box ∈ seeds.foldl (fun boxes seed => refineBoxes boxes (seedCounts seed)) boxes,
        ∀ i, counts i ≤ box i := by
    induction seeds generalizing boxes with
    | nil => exact represented
    | cons seed rest ih =>
      apply ih (refineBoxes boxes (seedCounts seed))
      · exact refineBoxes_covers boxes (seedCounts seed) counts mono represented (missing seed (by simp))
      · exact fun w hw => missing w (by simp [hw])
  exact loop seeds [fun _ => 16] ⟨fun _ => 16,by simp,upper⟩ missing

def checkBoxCover (seeds : List (List ℕ)) (expected : List GainBox) : Bool :=
  (remainingBoxes seeds).all fun box => expected.any (boxLe box)

theorem checkBoxCover_sound (seeds : List (List ℕ)) (boxes : List GainBox) (counts : GainBox)
    (checked : checkBoxCover seeds boxes = true)
    (mono : ∀ i j, i ≤ j → counts j ≤ counts i) (upper : ∀ i, counts i ≤ 16)
    (missing : ∀ w ∈ seeds, ¬ ∀ i, seedCounts w i ≤ counts i) :
    ∃ box ∈ boxes, ∀ i, counts i ≤ box i := by
  obtain ⟨b,hb,scale⟩ := remainingBoxes_covers seeds counts mono upper missing
  obtain ⟨box,hBox,scale'⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked b hb)
  exact ⟨box,hBox,fun i => (scale i).trans ((boxLe_iff _ _).mp scale' i)⟩

def rowsForBox (mode : SwitchMode) (box : GainBox) : List LinearRow :=
  baseLinearRows mode ++ (List.finRange 6).map (fun i => countRow (i.val+1) (box i))

def splitLow : LinearRow := LinearRow.literal [0,0,0,0,0,0,0,1,0,0,0] 6
def splitHigh : LinearRow := LinearRow.literal [0,0,0,0,0,0,0,-1,0,0,0] (-7)

inductive BoxDual where
  | plain (weights : List ℕ)
  | split (lower higher : List ℕ)

def BoxDual.check (mode : SwitchMode) (box : GainBox) : BoxDual → Bool
  | .plain weights => checkCombination (rowsForBox mode box) weights
  | .split low high =>
    checkCombination (rowsForBox mode box ++ [splitLow]) low &&
    checkCombination (rowsForBox mode box ++ [splitHigh]) high

theorem BoxDual.eliminates {mode : SwitchMode} {p : SwitchProfiles} {box : GainBox}
    (fit : ∀ row ∈ baseLinearRows mode, row.holds (linearPoint mode p))
    (zero : p.six.threes = 0)
    (inside : ∀ i, profileCounts p i ≤ box i)
    (dual : BoxDual) (checked : dual.check mode box = true) : False := by
  let x := linearPoint mode p
  have nonnegative := linearPoint_nonneg mode p
  have allRows : ∀ row ∈ rowsForBox mode box, row.holds x := by
    intro row hr
    rcases List.mem_append.mp hr with base | count
    · exact fit _ base
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp count
      exact countRow_holds mode p (i.val+1) (box i) (by omega) (by omega) zero (inside i)
  cases dual with
  | plain mult => exact combination_eliminates _ _ checked x nonnegative allRows
  | split low high =>
    simp only [BoxDual.check,Bool.and_eq_true] at checked
    have lowerEval : splitLow.eval x = x 7 := by
      simp [splitLow,LinearRow.literal,eval_eleven]
    have upperEval : splitHigh.eval x = -x 7 := by
      simp [splitHigh,LinearRow.literal,eval_eleven]
    by_cases small : x 7 ≤ 6
    · apply combination_eliminates _ _ checked.1 x nonnegative
      intro row hr
      rcases List.mem_append.mp hr with valid | last
      · exact allRows _ valid
      · obtain rfl := List.mem_singleton.mp last
        change splitLow.eval x ≤ 6
        rwa [lowerEval]
    · apply combination_eliminates _ _ checked.2 x nonnegative
      intro row hr
      rcases List.mem_append.mp hr with valid | last
      · exact allRows _ valid
      · obtain rfl := List.mem_singleton.mp last
        change splitHigh.eval x ≤ -7
        rw [upperEval]
        omega

end Erdos23SwitchSat
