import Erdos23ResidualD12Targets

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def LocalRowAccepted (word : ℕ) : Prop :=
  ∃ (targets : Array ℕ) (witnesses : ℕ × ℕ),
    checkLocalExtensions 11 26 word targets witnesses = true ∧ targets.toList ⊆ masks12.toList

theorem acceptLocalRow {i word : ℕ} {targets : Array ℕ} {witnesses : ℕ × ℕ}
    {indices : List ℕ} (source : table11.word i = word)
    (checks : checkLocalExtensions 11 26 word targets witnesses = true)
    (linked : checkTargetIndices table12 targets indices = true) :
    LocalRowAccepted (table11.word i) := by
  exact ⟨targets, witnesses, source.symm ▸ checks, included_of_checked_target_indices linked⟩

end Erdos23Residual25D12

