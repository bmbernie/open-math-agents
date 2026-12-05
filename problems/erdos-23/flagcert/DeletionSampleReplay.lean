import GroupedGraphRows
import PinnedSampledScore

/-! Evaluate rows of smaller order using the vertex deletions of a host. -/
namespace Erdos23Enumeration

open Finset Erdos23Finite

private noncomputable def deletedVertexEquiv {h : ℕ} (j : Fin (h + 1)) :
    Fin h ≃ {x : Fin (h + 1) // x ≠ j} :=
  Equiv.ofBijective (fun i => ⟨j.succAbove i, Fin.succAbove_ne j i⟩)
    ⟨fun _ _ e => Fin.succAbove_right_injective (congrArg Subtype.val e), fun x => by
      obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq x.2
      exact ⟨v, Subtype.ext hv⟩⟩

private noncomputable def deletionEmbeddingEquiv (h : ℕ) :
    (Fin (h + 1) × (Fin h ↪ Fin h)) ≃ (Fin h ↪ Fin (h + 1)) := by
  let f (pair : Fin (h + 1) × (Fin h ↪ Fin h)) := pair.2.trans pair.1.succAboveEmb
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨x,e⟩ ⟨y,g⟩ eq
    have same : x = y := by
      by_contra hxy
      obtain ⟨v,hv⟩ := Fin.exists_succAbove_eq hxy
      obtain ⟨i,hi⟩ := g.equivOfFiniteSelfEmbedding.surjective v
      have value := congrArg (fun p : Fin h ↪ Fin (h + 1) => p i) eq
      change x.succAbove (e i) = y.succAbove (g i) at value
      change g i = v at hi
      rw [hi, hv] at value
      exact Fin.succAbove_ne x (e i) value
    subst y
    congr 1
    apply Function.Embedding.ext
    intro i
    exact Fin.succAbove_right_injective (congrArg (fun p : Fin h ↪ Fin (h + 1) => p i) eq)
  · intro e
    have card : #((univ.map e)ᶜ) = 1 := by
      simp [card_compl, card_map]
    obtain ⟨j,hj⟩ := card_eq_one.mp card
    have fresh (i : Fin h) : e i ≠ j := by
      have absent : j ∉ univ.map e := mem_compl.mp (by rw [hj]; simp)
      intro he
      exact absent (mem_map.mpr ⟨i,mem_univ _,he⟩)
    let E := deletedVertexEquiv j
    let g : Fin h ↪ Fin h := ⟨fun i => E.symm ⟨e i,fresh i⟩, fun _ _ eq =>
      e.injective (congrArg Subtype.val (E.symm.injective eq))⟩
    refine ⟨(j,g), ?_⟩
    apply Function.Embedding.ext
    intro i
    change j.succAbove (g i) = e i
    exact congrArg Subtype.val (E.apply_symm_apply ⟨e i,fresh i⟩)

/-- Sum every labeled induced sample by choosing its omitted vertex first. -/
theorem sum_deletion_averages {h : ℕ} (B : AdjMatrix (h + 1)) (f : AdjMatrix h → ℤ) :
    (∑ e : Fin h ↪ Fin (h + 1), f (sample B e)) =
      ∑ j : Fin (h + 1), averageNumerator f (sample B j.succAboveEmb) := by
  rw [← (deletionEmbeddingEquiv h).sum_comp (fun e => f (sample B e)), Fintype.sum_prod_type]
  rfl

/-- Choose the omitted vertex of a sample whose first vertex is fixed. -/
theorem sum_pinned_deletion_averages {h : ℕ} (B : AdjMatrix (h + 2))
    (f : AdjMatrix (h + 1) → ℤ) :
    pinnedSampleSum 0 (fun e => f (sample B e)) =
      ∑ j : Fin (h + 2), if j = 0 then 0 else pinnedAverage f (sample B j.succAboveEmb) := by
  unfold pinnedSampleSum
  rw [← (deletionEmbeddingEquiv (h + 1)).sum_comp
    (fun e => if e 0 = 0 then f (sample B e) else 0), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  change (∑ g : Fin (h + 1) ↪ Fin (h + 1),
    if j.succAbove (g 0) = 0 then f (sample B (g.trans j.succAboveEmb)) else 0) = _
  by_cases pivot : j = 0
  · subst j
    simp
  · have zero : j.succAbove 0 = 0 := Fin.succAbove_ne_zero_zero pivot
    have first (g : Fin (h + 1) ↪ Fin (h + 1)) : j.succAbove (g 0) = 0 ↔ g 0 = 0 := by
      rw [← zero]
      exact Fin.succAbove_right_injective.eq_iff
    simp only [pivot, if_false, pinnedAverage, pinnedSampleSum, sample_sample, first]

/-- Use the same inequality in a host with one additional vertex. -/
def GraphRow.addHostVertex {n h lo hi : ℕ} (row : GraphRow n h lo hi) :
    GraphRow n (h + 1) lo hi where
  order := row.order
  fits := row.fits.trans (Nat.le_succ h)
  raw := row.raw
  nonnegative := row.nonnegative

/-- Every row fitting the smaller host can be evaluated after deleting each vertex. -/
theorem certifiedScore_addHostVertex {n h lo hi : ℕ}
    (rows : List (ℕ × GraphRow n h lo hi)) (B : AdjMatrix (h + 1)) :
    certifiedScore (rows.map fun (w,r) => (w,r.addHostVertex)) B =
      ∑ j : Fin (h + 1), certifiedScore rows (sample B j.succAboveEmb) := by
  let f (A : AdjMatrix h) := (rows.map fun (w,r) => (w : ℤ) * r.score A).sum
  let inc : Fin h ↪ Fin (h + 1) := Fin.castSuccEmb
  have eq : (fun A : AdjMatrix (h + 1) =>
      ((rows.map fun (w,r) => (w,r.addHostVertex)).map fun (w,r) => (w : ℤ) * r.score A).sum)
      = hostLift inc f := by
    funext A
    simp only [List.map_map]
    rfl
  conv_lhs => rw [certifiedScore, eq, averageNumerator, sum_hostLift]
  simp only [Nat.add_sub_cancel_left, Nat.descFactorial_one, Nat.cast_one, one_mul]
  exact sum_deletion_averages B f

end Erdos23Enumeration
