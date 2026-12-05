import FlagReplayQuadraticMoment
import FlagReplayCoreTaggedProof
import Mathlib.Tactic.Linarith

namespace Erdos23Enumeration

theorem core_gramPairBank_ordered (A : AdjMatrix h) (root : List (Fin h))
    (a : (Fin h × Fin h) × ℕ) (mem : a ∈ Erd23Core.gramPairBank A root) :
    a.1.1 < a.1.2 := by
  unfold Erd23Core.gramPairBank at mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  obtain ⟨x,_,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
  exact of_decide_eq_true (List.mem_filter.mp hy).2

theorem core_gramPairBank_nodup (A : AdjMatrix h) (root : List (Fin h)) :
    ((Erd23Core.gramPairBank A root).map Prod.fst).Nodup := by
  simp only [Erd23Core.gramPairBank, List.map_map, Function.comp_def]
  change (List.map id _).Nodup
  rw [List.map_id]
  let outer := Erd23Core.outside root
  have nodup : outer.Nodup := (List.nodup_finRange _).filter _
  apply List.nodup_flatMap.2
  refine ⟨?_, nodup.imp ?_⟩
  · intro x _
    exact (nodup.filter _).map (fun _ _ he => congrArg Prod.snd he)
  · intro a b hab t ha hb
    rcases List.mem_map.1 ha with ⟨u,_,rfl⟩
    rcases List.mem_map.1 hb with ⟨v,_,eq⟩
    exact hab (congrArg Prod.fst eq).symm

private theorem core_profile_lt_length (A : AdjMatrix h) (root : List (Fin h)) (x : Fin h) :
    Erd23Core.profile A root x < 2^root.length := by
  induction root with
  | nil => change 0 < 1; decide
  | cons a rest ih =>
    simp only [Erd23Core.profile, List.foldr_cons, List.length_cons, Nat.pow_succ]
    change Erd23Core.bit (A a x) (Erd23Core.profile A rest x) < 2^rest.length*2
    cases ha : A a x <;> simp only [Erd23Core.bit,Bool.cond_false,Bool.cond_true] <;> omega

private theorem sorted_pair_word (A : AdjMatrix h) (sym : Symmetric A) (root : List (Fin h))
    (p : Fin h × Fin h) :
    Erd23Core.pairCode A root p =
      (min (Erd23Core.profile A root p.1) (Erd23Core.profile A root p.2) * 2^root.length +
        max (Erd23Core.profile A root p.1) (Erd23Core.profile A root p.2))*2 + (A p.1 p.2).toNat := by
  let u := Erd23Core.profile A root p.1
  let v := Erd23Core.profile A root p.2
  let W := 2^root.length
  let e := (A p.1 p.2).toNat
  have hw : 1 ≤ W := Nat.one_le_of_lt (pow_pos (by decide) _)
  have aLe (a b : ℕ) (h : a ≤ b) : a*W+b ≤ b*W+a := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have q := Nat.mul_le_mul_left d hw
    nlinarith
  simp only [Erd23Core.pairCode, sym p.2 p.1]
  change min ((u*W+v)*2+e) ((v*W+u)*2+e) = (min u v*W+max u v)*2+e
  rcases le_total u v with huv | hvu
  · rw [min_eq_left (aLe u v huv |> fun h => by omega),min_eq_left huv,max_eq_right huv]
  · rw [min_eq_right (aLe v u hvu |> fun h => by omega),min_eq_right hvu,max_eq_left hvu]

theorem core_pairCode_live (A : AdjMatrix h) (sym : Symmetric A)
    (root : List (Fin h)) (k : ℕ) (size : root.length = k) (p : Fin h × Fin h) :
    Erd23Core.liveCode k (2^(2*k+1)) (Erd23Core.pairCode A root p) = true := by
  rw [sorted_pair_word A sym root p, size]
  let u := min (Erd23Core.profile A root p.1) (Erd23Core.profile A root p.2)
  let v := max (Erd23Core.profile A root p.1) (Erd23Core.profile A root p.2)
  let e := (A p.1 p.2).toNat
  let W := 2^k
  have hu : u < W := by
    unfold u W
    rw [← size]
    exact (min_le_left _ _).trans_lt (core_profile_lt_length A root p.1)
  have hv : v < W := by
    unfold v W
    rw [← size]
    exact max_lt_iff.mpr ⟨core_profile_lt_length A root p.1, core_profile_lt_length A root p.2⟩
  have hsort : u ≤ v := (min_le_left _ _).trans (le_max_left _ _)
  have he : e < 2 := Bool.toNat_lt _
  have hW : 0 < W := pow_pos (by decide) _
  have hd : 2^(2*k+1) = W*W*2 := by unfold W; rw [pow_succ,pow_mul,pow_two,mul_pow]
  have hbody : u*W+v < W*W := by
    have hmul := Nat.mul_le_mul_right W (show u+1 ≤ W by omega)
    rw [Nat.add_mul,one_mul] at hmul
    omega
  unfold Erd23Core.liveCode Erd23Core.canonicalCode
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  ·
    change (u*W+v)*2+e < _
    rw [hd]
    omega
  · change ((u*W+v)*2+e)/2/W ≤ ((u*W+v)*2+e)/2%W
    have divTwo : ((u*W+v)*2+e)/2 = u*W+v := by omega
    rw [divTwo,Nat.mul_add_mod_of_lt hv,Nat.mul_comm u W,Nat.mul_add_div hW,
      Nat.div_eq_of_lt hv,add_zero]
    exact hsort

theorem core_taggedRepresentative_length (B : AdjMatrix h) (k word : ℕ)
    (tags : List (Erd23Core.RootTag h)) (checked : Erd23Core.checkFootprintTags B k tags = true)
    (root : List (Fin h)) (mem : root ∈ Erd23Core.taggedRepresentatives tags word) :
    root.length = k := by
  obtain ⟨tag,ht,rfl⟩ := List.mem_map.mp mem
  obtain ⟨e,_,he⟩ := rootTag_witness B tag (checked_tag_Valid B tags checked (List.mem_filter.1 ht).1)
  rw [← he,List.length_ofFn]

end Erdos23Enumeration

