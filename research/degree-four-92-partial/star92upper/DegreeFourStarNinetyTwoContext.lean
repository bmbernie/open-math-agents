import DegreeFourStarLocalExec
import DegreeFourStarCases

/-! Rooted rows for the degree-four certificate with at most 92 edges. -/

namespace DegreeFourStarNinetyTwo

open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.PinnedWeightedRows

structure Facts (A : AdjMatrix 25) (v : Fin 25) : Prop where
  bad : CutObstruction 25 0 92 A
  pivot : degree A v = 4
  cap : ∀ x, degree A x ≤ 9
  saturated : ∀ x y, x ≠ y → A x y = false → ∃ z, A x z = true ∧ A y z = true

theorem Facts.eligible {A : AdjMatrix 25} {v : Fin 25} (facts : Facts A v) : Eligible A v :=
  ⟨facts.pivot, fun x hn edge => facts.saturated v x hn.symm edge⟩

private theorem Facts.graph {A : AdjMatrix 25} {v : Fin 25} (facts : Facts A v) : Symmetric A ∧ Loopless A :=
  ⟨facts.bad.symmetric, facts.bad.loopless⟩

def localCut {k : ℕ} (fit : k + 2 ≤ 8) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (paint : Label (k + 1) → Option Bool) : LocalRow 25 8 Facts k word :=
  let row := ofCut fit word hd paint (fun _ _ (h : Facts _ _) => h.bad)
  LocalRow.ofWeighted row rfl word 104 (colorCoeff paint) (fun _ => rfl)

def localMatching {k : ℕ} (fit : k + 2 ≤ 8) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (paint : Label (k + 1) → Option Bool) (i j : Fin (k + 1)) (ne : i ≠ j)
    (edge : matrix (k + 1) word i j = true)
    (fi : paint (.inl i) = none) (fj : paint (.inl j) = none) : LocalRow 25 8 Facts k word :=
  let row := ofMatchingEdge fit word hd paint i j ne edge fi fj (fun _ _ (h : Facts _ _) => h.bad)
  LocalRow.ofWeighted row rfl word 106 (colorCoeff paint) (fun _ => rfl)

def localDensity {k : ℕ} (fit : k + 2 ≤ 8) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4) :
    LocalRow 25 8 Facts k word :=
  let row := ofDensity fit word hd true (fun _ _ (h : Facts _ _) => h.bad)
  LocalRow.ofWeighted row rfl word (-184) (fun _ _ => -1) (fun _ => rfl)

def localCross {k : ℕ} (fit : k + 2 ≤ 8) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4) :
    LocalRow 25 8 Facts k word :=
  let row := ofCross fit word hd (-1) (-36)
    (fun _ _ (h : Facts _ _) => ⟨h.bad.symmetric, h.bad.loopless, h.pivot⟩)
    (fun _ _ (h : Facts _ _) => by
      have mass := (starDegreeMass_bounds h.bad.symmetric h.bad.loopless h.bad.triangleFree h.eligible h.cap).2
      omega)
  LocalRow.ofWeighted row rfl word (-72) (endpointCoeff (starCoeff word (-1))) (fun _ => rfl)

def localRootDegree {k : ℕ} (fit : k + 2 ≤ 8) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (i : Fin (k + 1)) : LocalRow 25 8 Facts k word :=
  let row := ofRootDegree fit word hd i (-1) (-9) (fun _ _ (h : Facts _ _) => h.graph)
    (fun _ _ h x => by have bound := h.cap x; omega)
  LocalRow.ofWeighted row rfl word (-18) (endpointCoeff (degreeCoeff i (-1))) (fun _ => rfl)

def localOutsideDegree {k : ℕ} (fit : k + 2 ≤ 8) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (target : ℕ) : LocalRow 25 8 Facts k word :=
  let mask : Fin (k + 1) → Bool := fun i => target.testBit i.val
  let row := ofOuterDegree fit (by decide) word hd mask 9 (-1)
    (fun _ _ (h : Facts _ _) => h.graph) (fun _ _ h x => by have bound := h.cap x; omega)
  let c : LocalCoefficients k :=
    ⟨0, fun p => if p = mask then (-1) * ((Erdos23Catalogue.PinnedLocalSampling.profileSize mask : ℤ) - 9) else 0,
      fun p _ edge => if p = mask ∧ edge = true then -1 else 0⟩
  ⟨row, rfl, c, fun _ => rfl⟩

def localRootBias {k : ℕ} (fit : k + 2 ≤ 8) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (paint : Label (k + 1) → Option Bool) (fixedOutside : ∀ p, (paint (.inr p)).isSome = true)
    (independent : ∀ i j, paint (.inl i) = none → paint (.inl j) = none →
      matrix (k + 1) word i j = false) : LocalRow 25 8 Facts k word :=
  let P := matrix (k + 1) word
  let cut := colorCoeff paint
  let row := ofRootBias fit (by decide) word hd paint fixedOutside independent
    (fun _ _ (h : Facts _ _) => h.bad) (fun _ _ h => h.cap)
  let c : LocalCoefficients k :=
    ⟨9 * (weightBase P cut - 104) - 2 * biasBase P paint,
      fun p => 9 * weightLinear cut p - 2 * biasLinear P paint p,
      fun p q edge => 9 * weightPair cut p q edge - 2 * biasPair paint p q⟩
  ⟨row, rfl, c, fun _ => rfl⟩

end DegreeFourStarNinetyTwo

