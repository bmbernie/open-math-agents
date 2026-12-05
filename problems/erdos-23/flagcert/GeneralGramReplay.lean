import GroupedGraphRows
import SubsetFlagReplay

/-! Certify one combined table for a group of moments and evaluate it on unordered flags. -/

namespace Erdos23Enumeration

open Finset Erdos23Finite

abbrev FlagCodeBound (k r d : ℕ) :=
  ∀ (profiles : Fin r → Fin k → Bool) (A : AdjMatrix r), smallFlagCode profiles A < d

abbrev MomentBlockRows := List (ℕ × List (ℕ × ℤ))

def momentCoefficient {d : ℕ} (rows : MomentBlockRows) (a b : Fin d) : ℤ :=
  (rows.map fun (weight, table) => (weight : ℤ) * (table.lookup a.val).getD 0 *
    (table.lookup b.val).getD 0).sum

private def codeForRoot {h k r d : ℕ} (B : AdjMatrix h) (root : Fin k ↪ Fin h)
    (bound : FlagCodeBound k r d) (flag : Fin r ↪ ↥(Set.range root)ᶜ) : Fin d :=
  let e := flag.trans (Function.Embedding.subtype _)
  let profiles := fun i => rootProfile B root (e i)
  ⟨smallFlagCode profiles (sample B e), bound profiles (sample B e)⟩

private theorem codeForRoot_permute {h k r d : ℕ} (B : AdjMatrix h) (root : Fin k ↪ Fin h)
    (bound : FlagCodeBound k r d) (flag : Fin r ↪ ↥(Set.range root)ᶜ) (p : Equiv.Perm (Fin r)) :
    codeForRoot B root bound (p.toEmbedding.trans flag) = codeForRoot B root bound flag := by
  apply Fin.ext
  simp only [codeForRoot, smallFlagCode_eq, Function.Embedding.trans_assoc]
  exact flagCode_permute (fun i => rootProfile B root ((flag.trans (Function.Embedding.subtype _)) i))
    (sample B (flag.trans (Function.Embedding.subtype _))) p

private def gramFactor (n h k r u : ℕ) : ℤ :=
  ((n - k).descFactorial u : ℤ) * ((h - k - u).descFactorial (2 * r - u) : ℤ)

/-- Evaluate a matrix of flag coefficients once per pair of vertex sets. -/
def blockRootExec {h k r d : ℕ} (n : ℕ) (B : AdjMatrix h) (root : Fin k ↪ Fin h)
    (bound : FlagCodeBound k r d) (coeff : Fin d → Fin d → ℤ) : ℤ :=
  letI := unusedFintype root
  let sets := flagSubsets ↥(Set.range root)ᶜ r
  let bank := sets.attach.map (⟨fun s => (s.1, codeForRoot B root bound (sortedFlagSample s.1 s.2)),
    fun _ _ he => Subtype.ext (congrArg Prod.fst he)⟩ : ↥sets ↪ Finset ↥(Set.range root)ᶜ × Fin d)
  (r.factorial : ℤ)^2 * bank.sum fun a => bank.sum fun b => gramFactor n h k r (a.1 ∪ b.1).card * coeff a.2 b.2

private theorem blockRootExec_eq {h k r d : ℕ} (n : ℕ) (B : AdjMatrix h) (root : Fin k ↪ Fin h)
    (bound : FlagCodeBound k r d) (coeff : Fin d → Fin d → ℤ) :
    letI := unusedFintype root
    blockRootExec n B root bound coeff = ∑ a, ∑ b,
      gramFactor n h k r (flagUnionSize a b) * coeff (codeForRoot B root bound a) (codeForRoot B root bound b) := by
  let _ := unusedFintype root
  let f (a b : Fin r ↪ ↥(Set.range root)ᶜ) :=
    gramFactor n h k r (flagUnionSize a b) * coeff (codeForRoot B root bound a) (codeForRoot B root bound b)
  have hleft (a b : Fin r ↪ ↥(Set.range root)ᶜ) (p : Equiv.Perm (Fin r)) :
      f (p.toEmbedding.trans a) b = f a b := by
    simp only [f, codeForRoot_permute, flagUnionSize, ← Finset.map_map, Finset.map_univ_equiv]
  have hright (a b : Fin r ↪ ↥(Set.range root)ᶜ) (p : Equiv.Perm (Fin r)) :
      f a (p.toEmbedding.trans b) = f a b := by
    simp only [f, codeForRoot_permute, flagUnionSize, ← Finset.map_map, Finset.map_univ_equiv]
  change _ = ∑ a, ∑ b, f a b
  rw [sum_flagSubsetPairs f hleft hright]
  have mapped (a : flagSubsets ↥(Set.range root)ᶜ r) :
      univ.map (sortedFlagSample a.1 a.2) = a.1 := by
    calc
      _ = univ.map (a.1.orderEmbOfFin (mem_powersetCard.mp a.2).2).toEmbedding :=
        congrArg (fun e : Fin r ↪ ↥(Set.range root)ᶜ => (univ : Finset (Fin r)).map e)
          (@sortedFlagSample_eq _ (unusedFintype root) inferInstance r a.1 a.2)
      _ = _ := map_orderEmbOfFin_univ a.1 _
  simp only [blockRootExec, sum_map, f]
  congr 1
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  change gramFactor n h k r (a.1 ∪ b.1).card * _ =
    gramFactor n h k r (flagUnionSize (sortedFlagSample a.1 a.2) (sortedFlagSample b.1 b.2)) * _
  rw [flagUnionSize, mapped a, mapped b]
  rfl

/-- Encode the ordered flag on the chosen vertices of the root complement. -/
def rootFlagCode {h k r d : ℕ} (B : AdjMatrix h) (root : Fin k ↪ Fin h)
    (bound : FlagCodeBound k r d) (flag : Fin r ↪ ↥(Set.range root)ᶜ) : Fin d :=
  codeForRoot B root bound flag

/-- Number of ambient and host extensions associated with a flag union. -/
def momentPairFactor (n h k r u : ℕ) : ℤ := gramFactor n h k r u

/-- Reindex the executable subset formula as a sum over ordered flag pairs. -/
theorem blockRootExec_eq_pairs {h k r d : ℕ} (n : ℕ) (B : AdjMatrix h) (root : Fin k ↪ Fin h)
    (bound : FlagCodeBound k r d) (coeff : Fin d → Fin d → ℤ) :
    letI := unusedFintype root
    blockRootExec n B root bound coeff = ∑ a, ∑ b,
      momentPairFactor n h k r (flagUnionSize a b) * coeff (rootFlagCode B root bound a) (rootFlagCode B root bound b) :=
  blockRootExec_eq n B root bound coeff

private theorem blockRoot_single {h k r d : ℕ} (n : ℕ) (B : AdjMatrix h) (root : Fin k ↪ Fin h)
    (bound : FlagCodeBound k r d) (table : List (ℕ × ℤ)) :
    blockRootExec n B root bound (fun a b => (table.lookup a.val).getD 0 * (table.lookup b.val).getD 0) =
      rootedMomentTerm (r := r) n B root (smallFlagWeight table) := by
  rw [blockRootExec_eq, rootedMomentTerm_eq_pairs]
  rfl

private theorem blockRoot_coefficients {h k r d : ℕ} (n : ℕ) (B : AdjMatrix h) (root : Fin k ↪ Fin h)
    (bound : FlagCodeBound k r d) (rows : MomentBlockRows) :
    blockRootExec n B root bound (momentCoefficient rows) =
      (rows.map fun (weight, table) => (weight : ℤ) * rootedMomentTerm (r := r) n B root
        (smallFlagWeight table)).sum := by
  have linear (f g : Fin d → Fin d → ℤ) :
      blockRootExec n B root bound (fun a b => f a b + g a b) =
        blockRootExec n B root bound f + blockRootExec n B root bound g := by
    simp only [blockRootExec_eq, mul_add, sum_add_distrib]
  have scale (f : Fin d → Fin d → ℤ) (w : ℤ) :
      blockRootExec n B root bound (fun a b => w * f a b) = w * blockRootExec n B root bound f := by
    simp only [blockRootExec_eq, mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    ring
  induction rows with
  | nil => simp [blockRootExec_eq, momentCoefficient]
  | cons entry rest ih =>
    obtain ⟨w, table⟩ := entry
    simp only [List.map_cons, List.sum_cons]
    have split (a b : Fin d) : momentCoefficient ((w, table) :: rest) a b =
        (w : ℤ) * ((table.lookup a.val).getD 0 * (table.lookup b.val).getD 0) +
          momentCoefficient rest a b := by
      simp only [momentCoefficient, List.map_cons, List.sum_cons, mul_assoc]
    simp only [show momentCoefficient ((w, table) :: rest) = _ from funext fun a => funext (split a),
      linear, scale, blockRoot_single, ih]

def momentBlockRows {n h lo hi k r : ℕ} (fit : k + 2 * r ≤ h) (word : ℕ)
    (rows : MomentBlockRows) : RowsAtRoot n h lo hi k word :=
  rows.map fun (weight, table) => (weight,
    ⟨RootedGraphRow.ofMomentCodes (k := k) (r := r) fit word table, ⟨rfl, rfl⟩⟩)

def momentBlockExec {h k r d word : ℕ} (n : ℕ) (B : AdjMatrix h) (roots : RootSource B k word)
    (bound : FlagCodeBound k r d) (coeff : Fin d → Fin d → ℤ) : ℤ :=
  let remaining := h - (k + 2*r)
  (remaining.descFactorial remaining : ℤ) *
    (@univ _ roots).sum fun root => blockRootExec n B root.1 bound coeff

theorem momentBlockExec_eq {n h lo hi k r d word : ℕ} (B : AdjMatrix h) (roots : RootSource B k word)
    (fit : k + 2*r ≤ h) (bound : FlagCodeBound k r d) (rows : MomentBlockRows) :
    momentBlockExec n B roots bound (momentCoefficient rows) =
      cachedGroupedScoreExec B [⟨⟨k, word, momentBlockRows (n := n) (lo := lo) (hi := hi) fit word rows⟩, roots⟩] := by
  unfold momentBlockExec cachedGroupedScoreExec
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_sum]
  apply sum_congr rfl
  intro root _
  rw [blockRoot_coefficients, momentBlockRows, List.map_map]
  induction rows with
  | nil => simp
  | cons entry rest ih =>
    obtain ⟨w, table⟩ := entry
    simp only [List.map_cons, List.sum_cons, mul_add, ih]
    congr 1
    let N : ℤ := (h - (k + 2*r)).descFactorial (h - (k + 2*r))
    change N * ((w : ℤ) * rootedMomentTerm (r := r) n B root.1 (smallFlagWeight table)) =
      (w : ℤ) * N * rootedMomentTerm (r := r) n B root.1 (smallFlagWeight table)
    ring

end Erdos23Enumeration






