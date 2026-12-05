import FlagReplayCoreThree
import FlagReplayCoreProof
import FlagReplayThreeCodes

/-! Reindex the semantic flag subsets by increasing triples. -/

namespace Erdos23Enumeration

open Finset Erdos23Finite

private theorem mem_orderedTriples (t : Erd23Core.Triple h) :
    t ∈ Erd23Core.orderedTriples h ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by
  rcases t with ⟨x,y,z⟩
  simp [Erd23Core.orderedTriples, and_comm]

private theorem orderedTriples_nodup (h : ℕ) : (Erd23Core.orderedTriples h).Nodup := by
  unfold Erd23Core.orderedTriples
  refine List.nodup_flatMap.2 ⟨?_, (List.nodup_finRange h).imp ?_⟩
  · intro x _
    refine List.nodup_flatMap.2 ⟨?_, ((List.nodup_finRange h).filter _).imp ?_⟩
    · intro y _
      exact ((List.nodup_finRange h).filter _).map (fun _ _ he => congrArg (fun t => t.2.2) he)
    · intro a b hne t ha hb
      rcases List.mem_map.1 ha with ⟨u, _, rfl⟩
      rcases List.mem_map.1 hb with ⟨v, _, he⟩
      exact hne (congrArg (fun t => t.2.1) he).symm
  · intro a b hne t ha hb
    rcases List.mem_flatMap.1 ha with ⟨_, _, ha⟩
    rcases List.mem_flatMap.1 hb with ⟨_, _, hb⟩
    rcases List.mem_map.1 ha with ⟨_, _, rfl⟩
    rcases List.mem_map.1 hb with ⟨_, _, he⟩
    exact hne (congrArg Prod.fst he).symm

private theorem triple_vector_mono {W : Type*} [LinearOrder W] (x y z : W)
    (hxy : x < y) (hyz : y < z) : StrictMono ![x, y, z] := by
  intro i j hij
  have hxz := hxy.trans hyz
  fin_cases i <;> fin_cases j <;>
    simp_all [Fin.lt_def]

private theorem fin3_map [DecidableEq W] (e : Fin 3 ↪ W) :
    (univ : Finset (Fin 3)).map e = {e 0, e 1, e 2} := by
  have all : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [all, Finset.map_insert, Finset.map_insert, Finset.map_singleton]

private theorem sorted_sample_map {W : Type*} [Fintype W] [LinearOrder W]
    (a : flagSubsets W 3) :
    (univ : Finset (Fin 3)).map (sortedFlagSample a.1 a.2) = a.1 := by
  rw [sortedFlagSample_eq, map_orderEmbOfFin_univ]

private theorem root_one_range {h : ℕ} (root : Fin 1 ↪ Fin h) (x : Fin h) :
    x ∈ Set.range root ↔ x = root 0 := by
  constructor
  · rintro ⟨i, rfl⟩
    exact congrArg root (Subsingleton.elim i 0)
  · rintro rfl
    exact ⟨0,rfl⟩

private theorem sum_triple_samples {h : ℕ} (root : Fin 1 ↪ Fin h)
    (f : Erd23Core.Triple h → ℤ) :
    (((Erd23Core.orderedTriples h).filter (Erd23Core.tripleOutside (root 0))).map f).sum =
      letI := unusedFintype root
      ∑ a : flagSubsets ↥(Set.range root)ᶜ 3,
        f ( (sortedFlagSample a.1 a.2 0).val, (sortedFlagSample a.1 a.2 1).val,
          (sortedFlagSample a.1 a.2 2).val) := by
  let _ := unusedFintype root
  let W := ↥(Set.range root)ᶜ
  let projection (a : flagSubsets W 3) : Erd23Core.Triple h :=
    let e := sortedFlagSample a.1 a.2
    ( (e 0).val, (e 1).val, (e 2).val)
  let bank := (Erd23Core.orderedTriples h).filter (Erd23Core.tripleOutside (root 0))
  change (bank.map f).sum = ∑ a : flagSubsets W 3, f (projection a)
  have hinj : Function.Injective projection := by
    intro a b he
    let ea := sortedFlagSample a.1 a.2
    let eb := sortedFlagSample b.1 b.2
    have ee : ea = eb := by
      apply Function.Embedding.ext
      intro i
      apply Subtype.ext
      fin_cases i
      · exact congrArg Prod.fst he
      · exact congrArg (fun t => t.2.1) he
      · exact congrArg (fun t => t.2.2) he
    apply Subtype.ext
    rw [← sorted_sample_map a, ← sorted_sample_map b]
    change Finset.map ea univ = Finset.map eb univ
    rw [ee]
  have hbank : (univ.image projection) = bank.toFinset := by
    ext t
    simp only [mem_image, mem_univ, true_and, List.mem_toFinset, bank, List.mem_filter,
      mem_orderedTriples, Erd23Core.tripleOutside, Bool.and_eq_true, bne_iff_ne]
    constructor
    · rintro ⟨a, rfl⟩
      let e := sortedFlagSample a.1 a.2
      have increasing : StrictMono e := by
        erw [show e = sortedFlagSample a.1 a.2 from rfl, sortedFlagSample_eq]
        exact (a.1.orderEmbOfFin (mem_powersetCard.mp a.2).2).strictMono
      refine ⟨⟨increasing (show (0 : Fin 3) < 1 by decide),
                  increasing (show (1 : Fin 3) < 2 by decide)⟩, ?_⟩
      exact ⟨⟨fun he => (e 0).2 ((root_one_range root _).2 he),
          fun he => (e 1).2 ((root_one_range root _).2 he)⟩,
          fun he => (e 2).2 ((root_one_range root _).2 he)⟩
    · rintro ⟨⟨hxy,hyz⟩,⟨⟨hx,hy⟩,hz⟩⟩
      let x : W := ⟨t.1, fun he => hx ((root_one_range root _).1 he)⟩
      let y : W := ⟨t.2.1, fun he => hy ((root_one_range root _).1 he)⟩
      let z : W := ⟨t.2.2, fun he => hz ((root_one_range root _).1 he)⟩
      let u : Fin 3 ↪ W := ⟨![x,y,z], (triple_vector_mono x y z hxy hyz).injective⟩
      let S := (univ : Finset (Fin 3)).map u
      have hs : S.card = 3 := by simp [S]
      have hm : S ∈ flagSubsets W 3 := mem_powersetCard.2 ⟨subset_univ _, hs⟩
      have he : sortedFlagSample S hm = u := by
        erw [sortedFlagSample_eq]
        apply Function.Embedding.ext
        intro i
        exact (congrFun (orderEmbOfFin_unique hs
          (fun j => mem_map.2 ⟨j, mem_univ _, rfl⟩)
          (triple_vector_mono x y z hxy hyz)) i).symm
      exact ⟨⟨S,hm⟩, by change ((sortedFlagSample S hm 0).val, _, _) = _; erw [he]; rfl⟩
  rw [← List.sum_toFinset f ((orderedTriples_nodup h).filter _), ← hbank, Finset.sum_image]
  exact fun a _ b _ he => hinj he

private theorem card_insert_bool {W : Type*} [DecidableEq W] (S : Finset W) (x : W) :
    (insert x S).card = S.card + (!decide (x ∈ S)).toNat := by
  by_cases hx : x ∈ S
  · simp [hx, insert_eq_of_mem hx]
  · simp [hx, card_insert_of_notMem hx]

private theorem tripleUnion_card {h : ℕ} (a b : Erd23Core.Triple h)
    (ha01 : a.1 ≠ a.2.1) (ha02 : a.1 ≠ a.2.2) (ha12 : a.2.1 ≠ a.2.2)
    (hb01 : b.1 ≠ b.2.1) (hb02 : b.1 ≠ b.2.2) (hb12 : b.2.1 ≠ b.2.2) :
    Erd23Core.tripleUnion a b = ({a.1, a.2.1, a.2.2} ∪ {b.1, b.2.1, b.2.2} :
      Finset (Fin h)).card := by
  let T : Finset (Fin h) := {b.1, b.2.1, b.2.2}
  have hb (x : Fin h) : decide (x ∈ T) = Erd23Core.tripleMembers b x := by
    apply Bool.eq_iff_iff.mpr
    simp [T, Erd23Core.tripleMembers, or_assoc]
  have ht : T.card = 3 := by
    simp [T, card_insert_of_notMem, hb01,hb02,hb12]
  change _ = (insert a.1 (insert a.2.1 {a.2.2}) ∪ T).card
  rw [insert_union, insert_union, singleton_union, card_insert_bool, card_insert_bool,
    card_insert_bool, ht]
  have hx : (a.1 ∈ insert a.2.1 (insert a.2.2 T)) = (a.1 ∈ T) := by simp [ha01,ha02]
  have hy : (a.2.1 ∈ insert a.2.2 T) = (a.2.1 ∈ T) := by simp [ha12]
  simp only [hx, hy, hb]
  unfold Erd23Core.tripleUnion
  omega

private theorem tripleUnion_samples {h : ℕ} (root : Fin 1 ↪ Fin h)
    (a b : @flagSubsets ↥(Set.range root)ᶜ (unusedFintype root) _ 3) :
    let e := @sortedFlagSample _ (unusedFintype root) _ _ a.1 a.2
    let f := @sortedFlagSample _ (unusedFintype root) _ _ b.1 b.2
    Erd23Core.tripleUnion ((e 0).val,(e 1).val,(e 2).val)
        ((f 0).val,(f 1).val,(f 2).val) = (a.1 ∪ b.1).card := by
  let _ := unusedFintype root
  let e := sortedFlagSample a.1 a.2
  let f := sortedFlagSample b.1 b.2
  let emb : ↥(Set.range root)ᶜ ↪ Fin h := Function.Embedding.subtype _
  have ed (i j : Fin 3) (hne : i ≠ j) : (e i).val ≠ (e j).val :=
    fun he => hne (e.injective (Subtype.ext he))
  have fd (i j : Fin 3) (hne : i ≠ j) : (f i).val ≠ (f j).val :=
    fun he => hne (f.injective (Subtype.ext he))
  change Erd23Core.tripleUnion ((e 0).val,(e 1).val,(e 2).val)
    ((f 0).val,(f 1).val,(f 2).val) = (a.1 ∪ b.1).card
  rw [tripleUnion_card _ _ (ed 0 1 (by decide)) (ed 0 2 (by decide)) (ed 1 2 (by decide))
    (fd 0 1 (by decide)) (fd 0 2 (by decide)) (fd 1 2 (by decide))]
  erw [← Finset.card_map (s := a.1 ∪ b.1) emb, Finset.map_union, ← sorted_sample_map a,
    ← sorted_sample_map b, Finset.map_map, Finset.map_map, fin3_map, fin3_map]
  rfl

theorem threeRoot_eq (n : ℕ) (A : AdjMatrix h) (symm : Symmetric A)
    (loopless : ∀ x, A x x = false) (root : Fin 1 ↪ Fin h)
    (bound : FlagCodeBound 1 3 64) (coeff : ℕ → ℕ → ℤ) (factor : ℕ → ℤ)
    (hfactor : ∀ u : ℕ, 3 ≤ u → u ≤ 6 → factor u = momentPairFactor n h 1 3 u) :
    Erd23Core.threeRoot A (root 0) coeff factor =
      blockRootExec n A root bound (fun a b => coeff a.val b.val) := by
  let _ := unusedFintype root
  unfold Erd23Core.threeRoot blockRootExec
  simp only [List.map_map, Finset.sum_map]
  change 36 * _ = 36 * _
  congr 1
  rw [sum_triple_samples root]
  apply Finset.sum_congr rfl
  intro a _
  change (List.map (fun t => _) (List.filter (Erd23Core.tripleOutside (root 0))
    (Erd23Core.orderedTriples h))).sum = _
  erw [sum_triple_samples root]
  apply Finset.sum_congr rfl
  intro b _
  change factor (Erd23Core.tripleUnion _ _) * coeff (Erd23Core.tripleCode A (root 0) _)
    (Erd23Core.tripleCode A (root 0) _) = _ 
  have ha := (mem_powersetCard.mp a.2).2
  have hb := (mem_powersetCard.mp b.2).2
  have low := Finset.card_le_card (s := a.1) (t := a.1 ∪ b.1) Finset.subset_union_left
  have high := Finset.card_union_le a.1 b.1
  erw [tripleUnion_samples root a b]
  rw [hfactor _ (by omega) (by omega)]
  erw [tripleCode_exact A symm loopless root (sortedFlagSample a.1 a.2) bound,
    tripleCode_exact A symm loopless root (sortedFlagSample b.1 b.2) bound]
  rfl

private def oneVertexEquiv (A : AdjMatrix h) (loopless : ∀ x, A x x = false) :
    {e : Fin 1 ↪ Fin h // Matches A (matrix 1 0) e} ≃ Fin h where
  toFun e := e.1 0
  invFun x := ⟨⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩, by
    intro i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    exact loopless x⟩
  left_inv e := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  right_inv _ := rfl

theorem threeScore_eq (n : ℕ) (A : AdjMatrix h) (symm : Symmetric A)
    (loopless : ∀ x, A x x = false) (roots : RootSource A 1 0)
    (remain : ((h - (1 + 2 * 3)).descFactorial (h - (1 + 2 * 3)) : ℤ) = 1)
    (bound : FlagCodeBound 1 3 64) (coeff : ℕ → ℕ → ℤ) (factor : ℕ → ℤ)
    (hfactor : ∀ u : ℕ, 3 ≤ u → u ≤ 6 → factor u = momentPairFactor n h 1 3 u) :
    Erd23Core.threeScore A coeff factor =
      momentBlockExec n A roots bound (fun a b => coeff a.val b.val) := by
  unfold Erd23Core.threeScore momentBlockExec
  simp only [remain, one_mul]
  have full : (List.finRange h).toFinset = (univ : Finset (Fin h)) := by ext i; simp
  rw [← List.sum_toFinset _ (List.nodup_finRange h), full]
  let _ := roots
  rw [← (oneVertexEquiv A loopless).sum_comp]
  apply Finset.sum_congr rfl
  intro root _
  exact threeRoot_eq n A symm loopless root.1 bound coeff factor hfactor

end Erdos23Enumeration







