import FlagReplayPlainOrbit
import FlagReplayCoreTaggedProof

namespace Erdos23Enumeration

private theorem plainEdge_perm (A : AdjMatrix h) (P : AdjMatrix k)
    (sign range threshold : ℤ) {a b : List (Fin h)} (perm : a.Perm b) :
    Erd23Core.edgeTerm A a P sign range threshold =
      Erd23Core.edgeTerm A b P sign range threshold := by
  have outside : Erd23Core.outside a = Erd23Core.outside b := by
    unfold Erd23Core.outside
    congr 1
    funext x
    simp [perm.mem_iff]
  unfold Erd23Core.edgeTerm
  simp only [outside]
  have cross : ((Erd23Core.outside b).map fun x =>
      (a.map fun y => if A y x then sign else 0).sum).sum =
        ((Erd23Core.outside b).map fun x =>
      (b.map fun y => if A y x then sign else 0).sum).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    exact (perm.map _).sum_eq
  rw [cross]

private theorem embeddingOrder_perm (p : Fin k ↪ Fin k) (e : Fin k ↪ Fin h) :
    (List.ofFn (p.trans e)).Perm (List.ofFn e) := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr (p.trans e).injective)
    (List.nodup_ofFn.mpr e.injective)).2
  intro x
  simp only [List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨p i, rfl⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := p.equivOfFiniteSelfEmbedding.surjective i
    exact ⟨j, congrArg e hj⟩

private theorem sum_tagOrbits (A : AdjMatrix h) (word : ℕ)
    (tags : List (Erd23Core.RootTag h)) (autos : List (List (Fin k)))
    (verify : ∀ tag ∈ tags, Erd23Core.checkRootTag A k tag = true)
    (good : autos = compactRootLists (matrix k word) k (matrix k word))
    (φ : List (Fin h) → ℤ)
    (invariant : ∀ {a b : List (Fin h)}, a.Perm b → φ a = φ b) :
    ((Erd23Core.taggedRoots tags word autos).map φ).sum =
      ((Erd23Core.taggedRepresentatives tags word).map
        fun root => (autos.length : ℤ) * φ root).sum := by
  induction tags with
  | nil => rfl
  | cons x xs ih =>
    have tail : ∀ t ∈ xs, Erd23Core.checkRootTag A k t = true :=
      fun t mem => verify t (List.mem_cons_of_mem _ mem)
    have step := ih tail
    by_cases hx : x.1 = word
    · have each (r : List (Fin k)) (mem : r ∈ autos) :
          φ (Erd23Core.reorder x.2 r) = φ x.2 := by
        obtain ⟨e, _, he⟩ := rootTag_witness A x (verify x (by simp))
        rw [good] at mem
        obtain ⟨p, _, rfl⟩ := (mem_compactRootLists _ _ _).1 mem
        rw [← he, reorder_embeddings]
        exact invariant (embeddingOrder_perm p e)
      simp only [Erd23Core.taggedRoots, Erd23Core.taggedRepresentatives, List.flatMap_cons,
        hx, ↓reduceIte, beq_self_eq_true, List.filter_cons, List.map_append, List.map_cons,
        List.sum_append, List.sum_cons, List.map_map] at step ⊢
      change ((autos.map fun r => φ (Erd23Core.reorder x.2 r)).sum + _) = _
      rw [List.map_congr_left each]
      simp [step]
    · simpa only [Erd23Core.taggedRoots, Erd23Core.taggedRepresentatives, List.flatMap_cons,
        hx, ↓reduceIte, beq_eq_false_iff_ne.mpr hx, List.filter_cons, List.nil_append, Bool.false_eq_true, if_false] using step

theorem core_plainEdgeOrbit_eq (A : AdjMatrix h) (word : ℕ)
    (tags : List (Erd23Core.RootTag h)) (autos : List (List (Fin k)))
    (verified : Erd23Core.checkFootprintTags A k tags = true)
    (good : autos = compactRootLists (matrix k word) k (matrix k word))
    (weight : ℕ) (sign range threshold : ℤ) :
    Erd23Core.plainOrbitFromTags tags word k autos.length
      [(weight, fun root => Erd23Core.edgeTerm A root (matrix k word) sign range threshold)] =
        Erd23Core.plainFromRoots (Erd23Core.taggedRoots tags word autos) k
          [(weight, fun root => Erd23Core.edgeTerm A root (matrix k word) sign range threshold)] := by
  unfold Erd23Core.plainOrbitFromTags Erd23Core.plainFromRoots
  symm
  apply sum_tagOrbits A word tags autos (fun _ h => checked_tag_Valid A tags verified h) good
  intro a b perm
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, plainEdge_perm A _ _ _ _ perm]

end Erdos23Enumeration

