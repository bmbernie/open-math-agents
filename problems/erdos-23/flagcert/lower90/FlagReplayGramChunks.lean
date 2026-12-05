import FlagReplayCoreTaggedProof

namespace Erdos23Enumeration

private theorem orbitGramRoots_append (n : ℕ) (A : AdjMatrix h) (k : ℕ)
    (a b : List (List (Fin h))) (f : ℕ → ℕ → ℤ) :
    Erd23Core.orbitGramRoots n A k (a ++ b) f =
      Erd23Core.orbitGramRoots n A k a f + Erd23Core.orbitGramRoots n A k b f := by
  simp only [Erd23Core.orbitGramRoots, weightedScore_asSum, List.flatMap_append,
    List.map_append, List.sum_append, mul_add]

theorem orbitGramTaggedChunks (n : ℕ) (A : AdjMatrix h) (k word : ℕ)
    (chunks : List (List (Erd23Core.RootTag h))) (f : ℕ → ℕ → ℤ) :
    Erd23Core.orbitGramRoots n A k (Erd23Core.taggedRepresentatives chunks.flatten word) f =
      (chunks.map fun block => Erd23Core.orbitGramRoots n A k
        (Erd23Core.taggedRepresentatives block word) f).sum := by
  induction chunks with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.flatten_cons, List.map_cons, List.sum_cons,
      Erd23Core.taggedRepresentatives, List.filter_append, List.map_append,
      orbitGramRoots_append]
    exact congrArg (fun x => _ + x) ih

end Erdos23Enumeration
