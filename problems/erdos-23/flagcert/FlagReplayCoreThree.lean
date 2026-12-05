import Init

/-! Evaluate one-root, three-extension Gram flags on eight-vertex hosts. -/

namespace Erd23Core

abbrev Triple (h : Nat) := Fin h × Fin h × Fin h

def tripleOutside (root : Fin h) (t : Triple h) : Bool :=
  (t.1 != root) && (t.2.1 != root) && (t.2.2 != root)

def tripleFits (t : Triple h) : Bool :=
  decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)

def orderedTriples (h : Nat) : List (Triple h) :=
  (List.finRange h).flatMap fun x =>
    ((List.finRange h).filter (fun y => decide (x < y))).flatMap fun y =>
      ((List.finRange h).filter (fun z => decide (y < z))).map fun z => (x, y, z)

def tripleMembers (t : Triple h) (x : Fin h) : Bool :=
  (x == t.1) || (x == t.2.1) || (x == t.2.2)

def tripleUnion (a b : Triple h) : Nat :=
  3 + (!tripleMembers b a.1).toNat + (!tripleMembers b a.2.1).toNat +
    (!tripleMembers b a.2.2).toNat

def rankThree (raw : Nat) : Nat :=
  let table : Array Nat := #[0, 1, 1, 3, 1, 3, 3, 7, 8, 9, 10, 11, 10, 11, 14, 15, 8, 10, 9, 11, 10, 14, 11, 15, 24, 25, 25, 27, 28, 29, 29, 31, 8, 10, 10, 14, 9, 11, 11, 15, 24, 25, 28, 29, 25, 27, 29, 31, 24, 28, 25, 29, 25, 29, 27, 31, 56, 57, 57, 59, 57, 59, 59, 63]
  table[raw]?.getD 0

def rawThree (a b c ab ac bc : Bool) : Nat :=
  32 * a.toNat + 16 * b.toNat + 8 * c.toNat + ab.toNat + 2 * ac.toNat + 4 * bc.toNat

def tripleCode (A : Fin h → Fin h → Bool) (root : Fin h) (t : Triple h) : Nat :=
  rankThree (rawThree (A root t.1) (A root t.2.1) (A root t.2.2)
    (A t.1 t.2.1) (A t.1 t.2.2) (A t.2.1 t.2.2))

def threeRoot (A : Fin h → Fin h → Bool) (root : Fin h)
    (coeff : Nat → Nat → Int) (factor : Nat → Int) : Int :=
  let bank := ((orderedTriples h).filter (tripleOutside root)).map
    fun t => (t, tripleCode A root t)
  36 * (bank.map fun a =>
    (bank.map fun b => factor (tripleUnion a.1 b.1) * coeff a.2 b.2).sum).sum

def threeScore (A : Fin h → Fin h → Bool) (coeff : Nat → Nat → Int)
    (factor : Nat → Int) : Int :=
  ((List.finRange h).map fun x => threeRoot A x coeff factor).sum

end Erd23Core

