import DenseEnumeration
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Induction
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-! Build a core by adjoining the adjacency profiles of an independent set. -/

namespace Erdos23Enumeration.IndependentCoreLayout

open Finset

/-- Enumerate profile lists with a checked predicate at each prefix. -/
def generateProfiles (choices : List ℕ → List ℕ) (keep : List ℕ → Bool) :
    ℕ → List ℕ → List (List ℕ)
  | 0, current => if keep current then [current] else []
  | remaining + 1, current =>
    if keep current then
      (choices current).flatMap fun x => generateProfiles choices keep remaining (current ++ [x])
    else []

theorem mem_generateProfiles (choices : List ℕ → List ℕ) (keep : List ℕ → Bool)
    (current suffix : List ℕ)
    (alive : ∀ i ≤ suffix.length, keep (current ++ suffix.take i) = true)
    (allowed : ∀ i, ∀ hi : i < suffix.length,
      suffix[i] ∈ choices (current ++ suffix.take i)) :
    current ++ suffix ∈ generateProfiles choices keep suffix.length current := by
  induction suffix generalizing current with
  | nil =>
    have h : keep current = true := by simpa using alive 0 (by simp)
    simp [generateProfiles, h]
  | cons x xs ih =>
    have start : keep current = true := by simpa using alive 0 (by simp)
    have first : x ∈ choices current := by
      have h := allowed 0 (by simp)
      change x ∈ choices (current ++ (x :: xs).take 0) at h
      simpa only [List.take_zero, List.append_nil] using h
    have childAlive (i : ℕ) (hi : i ≤ xs.length) :
        keep ((current ++ [x]) ++ xs.take i) = true := by
      simpa [List.take_succ_cons, List.append_assoc] using alive (i + 1) (by simp [hi])
    have childAllowed (i : ℕ) (hi : i < xs.length) :
        xs[i] ∈ choices ((current ++ [x]) ++ xs.take i) := by
      have h := allowed (i + 1) (by simp [hi])
      change xs[i] ∈ choices (current ++ (x :: xs).take (i + 1)) at h
      simpa [List.take_succ_cons, List.append_assoc] using h
    simp only [List.length_cons, generateProfiles, start, if_true, List.mem_flatMap]
    refine ⟨x, first, ?_⟩
    simpa [List.append_assoc] using ih (current ++ [x]) childAlive childAllowed

theorem generateProfiles_kept (choices : List ℕ → List ℕ) (keep : List ℕ → Bool)
    {remaining : ℕ} {current profiles : List ℕ}
    (found : profiles ∈ generateProfiles choices keep remaining current) : keep profiles = true := by
  induction remaining generalizing current with
  | zero =>
    by_cases h : keep current = true
    · have hp : profiles = current := by simpa [generateProfiles, h] using found
      exact hp.symm ▸ h
    · simp [generateProfiles, h] at found
  | succ remaining ih =>
    by_cases h : keep current = true
    · simp only [generateProfiles, h, if_true, List.mem_flatMap] at found
      obtain ⟨x, _, hx⟩ := found
      exact ih hx
    · simp [generateProfiles, h] at found

/-- Split a profile search at a fixed prefix length. -/
theorem generateProfiles_split (choices : List ℕ → List ℕ) (keep : List ℕ → Bool)
    (left right : ℕ) (current : List ℕ) :
    generateProfiles choices keep (left + right) current =
      (generateProfiles choices keep left current).flatMap
        (generateProfiles choices keep right) := by
  induction left generalizing current with
  | zero =>
    rw [Nat.zero_add]
    cases h : keep current
    · cases right <;> simp [generateProfiles, h]
    · simp [generateProfiles, h]
  | succ left ih =>
    rw [Nat.succ_add, generateProfiles, generateProfiles]
    cases keep current
    · simp
    · simp only [if_true, List.flatMap_assoc]
      congr 1
      funext x
      exact ih (current ++ [x])

/-- Adjoin an independent block and the given profile of each tail vertex. -/
def attachedCore {h t : ℕ} (tail : AdjMatrix t) (profiles : Fin t → ℕ) : AdjMatrix (h + t) :=
  fun x y => match finSumFinEquiv.symm x, finSumFinEquiv.symm y with
    | .inl _, .inl _ => false
    | .inl i, .inr j => (profiles j).testBit i.val
    | .inr j, .inl i => (profiles j).testBit i.val
    | .inr i, .inr j => tail i j

def encodeProfile {h : ℕ} (f : Fin h → Bool) : ℕ :=
  encodeMask h fun i => if hi : i < h then f ⟨i, hi⟩ else false

@[simp] theorem testBit_encodeProfile {h : ℕ} (f : Fin h → Bool) (i : Fin h) :
    (encodeProfile f).testBit i.val = f i := by
  simp [encodeProfile, testBit_encodeMask, i.isLt]

theorem encodeProfile_lt {h : ℕ} (f : Fin h → Bool) : encodeProfile f < 2 ^ h :=
  encodeMask_lt h _

theorem attachedCore_eq_relabel {h t : ℕ} (A : AdjMatrix (h + t)) (tail : AdjMatrix t)
    (layout : (Fin h ⊕ Fin t) ≃ Fin (h + t)) (symm : Symmetric A)
    (ind : ∀ i j, A (layout (.inl i)) (layout (.inl j)) = false)
    (tail_eq : ∀ i j, tail i j = A (layout (.inr i)) (layout (.inr j))) :
    attachedCore tail (fun j => encodeProfile fun i => A (layout (.inl i)) (layout (.inr j))) =
      relabel A (finSumFinEquiv.symm.trans layout) := by
  funext x y
  let split : (Fin h ⊕ Fin t) ≃ Fin (h + t) := finSumFinEquiv
  obtain ⟨x, rfl⟩ := split.surjective x
  obtain ⟨y, rfl⟩ := split.surjective y
  cases x <;> cases y
  · simpa [attachedCore, relabel, split] using (ind _ _).symm
  · simp [attachedCore, relabel, split]
  · simpa [attachedCore, relabel, split] using symm (layout (.inl _)) (layout (.inr _))
  · simpa [attachedCore, relabel, split] using tail_eq _ _

private def columnStep (i value row : ℕ) : ℕ :=
  2 * value + (row.testBit i).toNat

/-- Read one profile bit from each row, with the first row most significant. -/
def columnCode (profiles : List ℕ) (i : ℕ) : ℕ :=
  profiles.foldl (columnStep i) 0

private theorem foldColumn (rows : List ℕ) (i start : ℕ) :
    rows.foldl (columnStep i) start = 2 ^ rows.length * start + columnCode rows i := by
  induction rows generalizing start with
  | nil => simp [columnCode]
  | cons row rows ih =>
    change rows.foldl (columnStep i) (columnStep i start row) =
      2^(rows.length + 1) * start + rows.foldl (columnStep i) (columnStep i 0 row)
    rw [ih, ih, pow_succ]
    unfold columnStep
    ring

theorem columnCode_append (rows rest : List ℕ) (i : ℕ) :
    columnCode (rows ++ rest) i = 2 ^ rest.length * columnCode rows i + columnCode rest i := by
  unfold columnCode
  rw [List.foldl_append]
  exact foldColumn rest i _

theorem columnCode_lt (rows : List ℕ) (i : ℕ) : columnCode rows i < 2 ^ rows.length := by
  induction rows using List.reverseRecOn with
  | nil => simp [columnCode]
  | append_singleton rows row ih =>
    rw [columnCode_append]
    simp only [List.length_singleton, List.length_append, pow_succ]
    have bit : columnCode [row] i ≤ 1 := by
      cases hb : row.testBit i <;> simp [columnCode, columnStep, hb]
    omega

theorem columnCode_take (rows : List ℕ) (length i : ℕ) :
    columnCode (rows.take length) i = columnCode rows i / 2 ^ (rows.drop length).length := by
  have split := congrArg (fun ps => columnCode ps i) (List.take_append_drop length rows)
  rw [columnCode_append] at split
  have pos : 0 < 2 ^ (rows.drop length).length := by positivity
  rw [← split, Nat.add_comm, Nat.add_mul_div_left _ _ pos,
    Nat.div_eq_of_lt (columnCode_lt _ _), zero_add]

def columnsOrdered (h : ℕ) (rows : List ℕ) : Prop :=
  Antitone fun i : Fin h => columnCode rows i.val

theorem columnsOrdered_take {h : ℕ} {rows : List ℕ} (ordered : columnsOrdered h rows)
    (length : ℕ) : columnsOrdered h (rows.take length) := by
  intro i j hij
  simp only [columnCode_take]
  exact Nat.div_le_div_right (ordered hij)

private theorem exists_descending_perm {h : ℕ} (value : Fin h → ℕ) :
    ∃ p : Equiv.Perm (Fin h), Antitone (value ∘ p) := by
  classical
  let key (i : Fin h) := h * value i + i.val
  have key_mod (i : Fin h) : key i % h = i.val := by
    simp [key, Nat.mod_eq_of_lt i.isLt]
  have key_div (i : Fin h) : key i / h = value i := by
    unfold key
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt i.isLt),
      Nat.div_eq_of_lt i.isLt, zero_add]
  let keyEmb : Fin h ↪ ℕᵒᵈ :=
    ⟨key, fun i j eq => Fin.ext (by simpa only [key_mod] using congrArg (· % h) eq)⟩
  let table := univ.map keyEmb
  let index : Fin h ≃ table := Equiv.ofBijective
    (fun i => ⟨keyEmb i, mem_map_of_mem keyEmb (mem_univ i)⟩) (by
      constructor
      · intro i j eq
        exact keyEmb.injective (congrArg Subtype.val eq)
      · intro x
        obtain ⟨i, _, hi⟩ := mem_map.mp x.2
        exact ⟨i, Subtype.ext hi⟩)
  let increasing : Fin h ≃o table := table.orderIsoOfFin (by simp [table])
  let p := increasing.toEquiv.trans index.symm
  refine ⟨p, ?_⟩
  intro i j hij
  have he (i : Fin h) : index (p i) = increasing i :=
    index.apply_symm_apply (increasing i)
  have hm : (increasing i).val ≤ (increasing j).val := increasing.monotone hij
  rw [← he i, ← he j] at hm
  change key (p j) ≤ key (p i) at hm
  change value (p j) ≤ value (p i)
  simpa only [key_div] using Nat.div_le_div_right (c := h) hm

theorem exists_ordered_profile_permutation {h t : ℕ} (adjacency : Fin h → Fin t → Bool) :
    ∃ p : Equiv.Perm (Fin h), columnsOrdered h
      (List.ofFn fun j => encodeProfile fun i => adjacency (p i) j) := by
  let original (j : Fin t) := encodeProfile fun i => adjacency i j
  obtain ⟨p, ordered⟩ := exists_descending_perm (fun i : Fin h => columnCode (List.ofFn original) i.val)
  let profiles (j : Fin t) := encodeProfile fun i => adjacency (p i) j
  refine ⟨p, ?_⟩
  have packed : List.ofFn profiles =
      (List.ofFn original).map (fun r => encodeProfile fun i => r.testBit (p i).val) := by
    rw [List.map_ofFn]
    congr 1
    funext j
    simp [profiles, original]
  have code (i : Fin h) : columnCode (List.ofFn profiles) i.val =
      columnCode (List.ofFn original) (p i).val := by
    simp only [packed, columnCode, List.foldl_map, columnStep, testBit_encodeProfile]
    rfl
  intro i j hij
  change columnCode (List.ofFn profiles) j.val ≤ columnCode (List.ofFn profiles) i.val
  rw [code i, code j]
  exact ordered hij

theorem attachedCore_ordered_layout {h t : ℕ} (A : AdjMatrix (h + t)) (tail : AdjMatrix t)
    (layout : (Fin h ⊕ Fin t) ≃ Fin (h + t)) (symm : Symmetric A)
    (ind : ∀ i j, A (layout (.inl i)) (layout (.inl j)) = false)
    (tail_eq : ∀ i j, tail i j = A (layout (.inr i)) (layout (.inr j))) :
    ∃ profiles : Fin t → ℕ, (∀ j, profiles j < 2^h) ∧ columnsOrdered h (List.ofFn profiles) ∧
      ∃ p : Equiv.Perm (Fin (h + t)), attachedCore tail profiles = relabel A p := by
  obtain ⟨p, ordered⟩ := exists_ordered_profile_permutation
    (fun i j => A (layout (.inl i)) (layout (.inr j)))
  let normalized := (Equiv.sumCongr p (Equiv.refl (Fin t))).trans layout
  let profiles (j : Fin t) := encodeProfile fun i => A (normalized (.inl i)) (normalized (.inr j))
  refine ⟨profiles, fun j => encodeProfile_lt _, ordered, finSumFinEquiv.symm.trans normalized, ?_⟩
  exact attachedCore_eq_relabel A tail normalized symm (fun i j => ind (p i) (p j)) tail_eq

end Erdos23Enumeration.IndependentCoreLayout
