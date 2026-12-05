import GroupedGraphRows

/-! Combine the coefficient tables for all two-point moments on one root type. -/

namespace Erdos23Enumeration

open Finset Erdos23Finite

abbrev GramRows := List (ℕ × List (ℕ × ℤ))

def gramCoefficient (rows : GramRows) (a b : Fin 32) : ℤ :=
  (rows.map fun (weight, table) => (weight : ℤ) * (table.lookup a.val).getD 0 *
    (table.lookup b.val).getD 0).sum

private def gramCode (B : AdjMatrix 6) (root : Fin 2 ↪ Fin 6)
    (flag : Fin 2 ↪ ↥(Set.range root)ᶜ) : Fin 32 :=
  let e := flag.trans (Function.Embedding.subtype _)
  let profiles := fun i => rootProfile B root (e i)
  ⟨smallFlagCode profiles (sample B e), smallFlagCode_two_lt profiles (sample B e)⟩

private def gramFactor (n u : ℕ) : ℤ :=
  ((n - 2).descFactorial u : ℤ) * ((4 - u).descFactorial (4 - u) : ℤ)

/-- Evaluate a matrix of coefficients after determining each flag code once. -/
def gramRootExec (n : ℕ) (B : AdjMatrix 6) (root : Fin 2 ↪ Fin 6)
    (coeff : Fin 32 → Fin 32 → ℤ) : ℤ :=
  letI := unusedFintype root
  let bank := (@univ _ (sampleFintype ↥(Set.range root)ᶜ 2)).map
    (⟨fun e => (e, (univ : Finset (Fin 2)).map e, gramCode B root e),
      fun _ _ he => congrArg Prod.fst he⟩ :
        (Fin 2 ↪ ↥(Set.range root)ᶜ) ↪ ((Fin 2 ↪ ↥(Set.range root)ᶜ) × Finset ↥(Set.range root)ᶜ × Fin 32))
  bank.sum fun a => bank.sum fun b => gramFactor n (a.2.1 ∪ b.2.1).card * coeff a.2.2 b.2.2

private theorem gramRootExec_eq (n : ℕ) (B : AdjMatrix 6) (root : Fin 2 ↪ Fin 6)
    (coeff : Fin 32 → Fin 32 → ℤ) :
    letI := unusedFintype root
    gramRootExec n B root coeff = ∑ a, ∑ b,
      gramFactor n (flagUnionSize a b) * coeff (gramCode B root a) (gramCode B root b) := by
  let _ := unusedFintype root
  simp only [gramRootExec, sum_map, flagUnionSize]
  rw [Subsingleton.elim (sampleFintype ↥(Set.range root)ᶜ 2)
    (inferInstance : Fintype (Fin 2 ↪ ↥(Set.range root)ᶜ))]
  rfl

private theorem gramRoot_single (n : ℕ) (B : AdjMatrix 6) (root : Fin 2 ↪ Fin 6)
    (table : List (ℕ × ℤ)) :
    gramRootExec n B root (fun a b => (table.lookup a.val).getD 0 * (table.lookup b.val).getD 0) =
      rootedMomentTerm (r := 2) n B root (smallFlagWeight table) := by
  rw [gramRootExec_eq, rootedMomentTerm_eq_pairs]
  rfl

private theorem gramRoot_coefficients (n : ℕ) (B : AdjMatrix 6) (root : Fin 2 ↪ Fin 6)
    (rows : GramRows) : gramRootExec n B root (gramCoefficient rows) =
      (rows.map fun (weight, table) => (weight : ℤ) * rootedMomentTerm (r := 2) n B root
        (smallFlagWeight table)).sum := by
  have linear (f g : Fin 32 → Fin 32 → ℤ) :
      gramRootExec n B root (fun a b => f a b + g a b) =
        gramRootExec n B root f + gramRootExec n B root g := by
    simp only [gramRootExec_eq, mul_add, sum_add_distrib]
  have scale (f : Fin 32 → Fin 32 → ℤ) (w : ℤ) :
      gramRootExec n B root (fun a b => w * f a b) = w * gramRootExec n B root f := by
    simp only [gramRootExec_eq, mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    ring
  induction rows with
  | nil => simp [gramRootExec_eq, gramCoefficient]
  | cons entry rest ih =>
    obtain ⟨w, table⟩ := entry
    simp only [List.map_cons, List.sum_cons]
    have split (a b : Fin 32) : gramCoefficient ((w, table) :: rest) a b =
        (w : ℤ) * ((table.lookup a.val).getD 0 * (table.lookup b.val).getD 0) +
          gramCoefficient rest a b := by
      simp only [gramCoefficient, List.map_cons, List.sum_cons, mul_assoc]
    simp only [show gramCoefficient ((w, table) :: rest) = _ from funext fun a => funext (split a),
      linear, scale, gramRoot_single, ih]

/-- The graph rows corresponding to all terms of a combined moment table. -/
def gramRows {n lo hi : ℕ} (word : ℕ) (rows : GramRows) : RowsAtRoot n 6 lo hi 2 word :=
  rows.map fun (weight, table) => (weight,
    ⟨RootedGraphRow.ofMomentCodes (k := 2) (r := 2) (by decide) word table, ⟨rfl, rfl⟩⟩)

def gramBlockExec (n word : ℕ) (B : AdjMatrix 6) (roots : RootSource B 2 word)
    (coeff : Fin 32 → Fin 32 → ℤ) : ℤ :=
  (@univ _ roots).sum fun root => gramRootExec n B root.1 coeff

theorem gramBlockExec_eq {n lo hi word : ℕ} (B : AdjMatrix 6) (roots : RootSource B 2 word)
    (rows : GramRows) : gramBlockExec n word B roots (gramCoefficient rows) =
      cachedGroupedScoreExec B [⟨⟨2, word, gramRows (n := n) (lo := lo) (hi := hi) word rows⟩, roots⟩] := by
  unfold gramBlockExec cachedGroupedScoreExec
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  apply sum_congr rfl
  intro root _
  rw [gramRoot_coefficients, gramRows, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨w, table⟩ _
  change (w : ℤ) * rootedMomentTerm (r := 2) n B root.1 (smallFlagWeight table) =
    (w : ℤ) * ((0 : ℕ).descFactorial 0 : ℤ) * rootedMomentTerm (r := 2) n B root.1 (smallFlagWeight table)
  simp

end Erdos23Enumeration
