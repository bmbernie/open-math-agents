import Init

namespace Erd23Core

abbrev Matrix (n : Nat) := Fin n → Fin n → Bool

def adjacency (word i j : Nat) : Bool :=
  if i = j then false else word.testBit (max i j * (max i j - 1) / 2 + min i j)

def matrix (n word : Nat) : Matrix n :=
  fun i j => adjacency word i.val j.val

def fromRows (n : Nat) (rows : Array Nat) : Matrix n :=
  fun i j => (rows[i.val]?.getD 0).testBit j.val

def tail (P : Matrix (k + 1)) : Matrix k := fun i j => P i.succ j.succ

def pairMatches (ok : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => ok a b && pairMatches ok as bs
  | _, _ => false

def allowedHead (A : Matrix h) (P : Matrix (k + 1))
    (tail : List (Fin h)) (x : Fin h) : Bool :=
  !tail.contains x && (A x x == P 0 0) &&
    pairMatches (fun y bits => (A x y == bits.1) && (A y x == bits.2)) tail
      (List.ofFn (fun i : Fin k => (P 0 i.succ, P i.succ 0)))

def rootsWith (A : Matrix h) : (k : Nat) → Matrix k → (Fin k → Fin h → Bool) → List (List (Fin h))
  | 0, _, _ => [[]]
  | k + 1, P, allow =>
    let candidates := (List.finRange h).filter (allow 0)
    (rootsWith A k (tail P) (fun i => allow i.succ)).flatMap
      fun xs => (candidates.filter (allowedHead A P xs)).map (· :: xs)

def degrees (A : Matrix n) : Array Nat :=
  (List.ofFn fun i => (List.ofFn fun j => if A i j then (1 : Nat) else 0).sum).toArray

def prunedRoots (A : Matrix h) (P : Matrix k) : List (List (Fin h)) :=
  let hostDegrees := degrees A
  let patternDegrees := degrees P
  rootsWith A k P fun i x =>
    let low := patternDegrees[i.val]?.getD 0
    let d := hostDegrees[x.val]?.getD 0
    decide (low ≤ d ∧ d ≤ low + (h - k))

def roots (A : Matrix h) (P : Matrix k) : List (List (Fin h)) :=
  rootsWith A k P fun _ _ => true

def mark (vertices : List Nat) : Nat :=
  vertices.foldr (fun i w => 2 ^ i ||| w) 0

def rootBitmap (root : List (Fin h)) : Nat :=
  mark ((List.range h).filter fun i => (root.map Fin.val).contains i)

def uniqueKeys (key : α → Nat) (seen : Nat) : List α → List α
  | [] => []
  | v :: rest => if seen.testBit (key v) then uniqueKeys key seen rest
    else v :: uniqueKeys key (seen ||| (1 <<< key v)) rest

def representatives (A : Matrix h) (P : Matrix k) : List (List (Fin h)) :=
  uniqueKeys rootBitmap 0 (prunedRoots A P)

def outside (root : List (Fin h)) : List (Fin h) :=
  (List.finRange h).filter fun x => !root.contains x

def bit (b : Bool) (n : Nat) : Nat := cond b (2 * n + 1) (2 * n)

def profile (A : Matrix h) (root : List (Fin h)) (x : Fin h) : Nat :=
  root.foldr (fun r suffix => bit (A r x) suffix) 0

def pairUnion (a b : Fin h × Fin h) : Nat :=
  1 + (if b.1 = b.2 then 0 else 1) + (if a.2 = b.1 ∨ a.2 = b.2 then 0 else 1) +
    (if a.1 = a.2 ∨ a.1 = b.1 ∨ a.1 = b.2 then 0 else 1)

def pairCode (A : Matrix h) (root : List (Fin h)) (p : Fin h × Fin h) : Nat :=
  let a := profile A root p.1
  let b := profile A root p.2
  let width := 2 ^ root.length
  min ((a * width + b) * 2 + (A p.1 p.2).toNat) ((b * width + a) * 2 + (A p.2 p.1).toNat)

def twoKeys (A : Matrix h) (root : List (Fin h)) : List (Nat × Nat × Nat) :=
  let outer := outside root
  let pairs := outer.flatMap fun x => (outer.filter (fun y => decide (x < y))).map fun y => (x,y)
  let bank := pairs.map fun p => (p,pairCode A root p)
  bank.flatMap fun a => bank.map fun b => (a.2, b.2, pairUnion a.1 b.1)

def descFactorial (n : Nat) : Nat → Nat
  | 0 => 1
  | r + 1 => (n-r) * descFactorial n r

def pairFactor (n h k r u : Nat) : Int :=
  (descFactorial (n-k) u : Int) * (descFactorial (h-k-u) (2*r-u) : Int)

def addWeight [DecidableEq α] (key : α) (weight : Int) : List (α × Int) → List (α × Int)
  | [] => [(key, weight)]
  | (old, tally) :: rest =>
    if old = key then (old,tally+weight) :: rest else (old,tally) :: addWeight key weight rest

def KeyWeightTree (α : Type) : Nat → Type
  | 0 => List (α × Int)
  | d+1 => Option (KeyWeightTree α d × KeyWeightTree α d)

def emptyWeights (α : Type) : (d : Nat) → KeyWeightTree α d
  | 0 => []
  | _+1 => none

def insertWeight [DecidableEq α] (index : Nat) (key : α) (weight : Int) :
    (d : Nat) → KeyWeightTree α d → KeyWeightTree α d
  | 0, table => addWeight key weight table
  | d+1, table =>
    let (left, right) := table.getD (emptyWeights α d, emptyWeights α d)
    if index.testBit d then some (left, insertWeight index key weight d right)
    else some (insertWeight index key weight d left, right)

def evaluateWeights (value : α → Int) : (d : Nat) → KeyWeightTree α d → Int
  | 0, table => (table.map fun (key, weight) => weight * value key).sum
  | _+1, none => 0
  | d+1, some (left,right) => evaluateWeights value d left + evaluateWeights value d right

def weightedScore [DecidableEq α] (pairs : List (α × Int)) (value : α → Int)
    (depth : Nat) (index : α → Nat) : Int :=
  evaluateWeights value depth (pairs.foldl
    (fun table (key, weight) => insertWeight (index key) key weight depth table)
    (emptyWeights α depth))

def relabelProfile (root : List (Fin k)) (word : Nat) : Nat :=
  root.foldr (fun i suffix => bit (word.testBit i.val) suffix) 0

def relabelPair (root : List (Fin k)) (word : Nat) : Nat :=
  let body := word / 2
  let a := relabelProfile root (body / 2 ^ k)
  let b := relabelProfile root (body % 2 ^ k)
  (min a b * 2 ^ k + max a b) * 2 + (word.testBit 0).toNat

def orbitCoefficient (autos : List (List (Fin k))) (coeff : Nat → Nat → Int) (a b : Nat) : Int :=
  (autos.map fun p => coeff (relabelPair p a) (relabelPair p b)).sum

def denseCoefficient (d size : Nat) (vectors : List (Nat × Array Int)) (ranks : Array Nat)
    (a b : Nat) : Int :=
  let i := ranks[a%d]?.getD size
  let j := ranks[b%d]?.getD size
  (vectors.map fun (w,v) => (w : Int) * v[i]?.getD 0 * v[j]?.getD 0).sum

def orbitGramRoots (n : Nat) (B : Matrix h) (k : Nat) (reps : List (List (Fin h)))
    (coeff : Nat → Nat → Int) : Int :=
  let weighted := reps.flatMap fun root =>
    (twoKeys B root).map fun (a,b,u) => ((a,b),pairFactor n h root.length 2 u)
  let remaining := h-(k+4)
  (descFactorial remaining remaining : Int) * (4 * weightedScore weighted
    (fun (a,b) => coeff a b) 8 (fun (a,b) => 31*a+b))

def orbitGram (n : Nat) (B : Matrix h) (P : Matrix k)
    (autos : List (List (Fin k))) (coeff : Nat → Nat → Int) : Int :=
  orbitGramRoots n B k (representatives B P) (orbitCoefficient autos coeff)

abbrev CoefficientMemo := Array (List (Nat × Int))

def memoCoefficient (memo : CoefficientMemo) (exactCoeff : Nat → Nat → Int) (a b : Nat) : Int :=
  match (memo[a]?.getD []).lookup b with
  | some value => value
  | none => exactCoeff a b

def checkMemoRow (memo : CoefficientMemo) (exactCoeff : Nat → Nat → Int) (a : Nat) : Bool :=
  (memo[a]?.getD []).all (fun (b, value) => decide (value = exactCoeff a b))

def orbitGramMemo (n : Nat) (B : Matrix h) (P : Matrix k)
    (autos : List (List (Fin k))) (coeff : Nat → Nat → Int) (memo : CoefficientMemo) : Int :=
  orbitGramRoots n B k (representatives B P) (memoCoefficient memo (orbitCoefficient autos coeff))

structure OutsideKey where
  left : Nat
  right : Nat
  forward : Bool
  backward : Bool
  deriving DecidableEq

def outsideKey (B : Matrix h) (root : List (Fin h)) : OutsideKey :=
  match outside root with
  | x :: y :: _ => ⟨profile B root x, profile B root y, B x y, B y x⟩
  | _ => ⟨0, 0, false, false⟩

def cutColor (colors undecided code : Nat) : Option Bool :=
  if undecided.testBit code then none else some (colors.testBit code)

def colorEdge (a b : Option Bool) (edge : Bool) : Int :=
  if edge then
    match a, b with
    | some c, some d => if c = d then 2 else 0
    | _, _ => 1
  else 0

def cutBase (P : Matrix k) (colors : Nat) : Int :=
  ((List.finRange k).map fun i => ((List.finRange k).map fun j =>
    colorEdge (some (colors.testBit i.val)) (some (colors.testBit j.val)) (P i j)).sum).sum

def cutCross (k rootColors outerColors undecided code : Nat) : Int :=
  ((List.finRange k).map fun i => colorEdge (some (rootColors.testBit i.val))
    (cutColor outerColors undecided code) (code.testBit i.val)).sum

def cutPair (n : Nat) (P : Matrix k) (rootColors outerColors undecided : Nat)
    (key : OutsideKey) : Int :=
  let R : Int := (n - k : Nat)
  let base := cutBase P rootColors
  let cross := cutCross k rootColors outerColors undecided key.left +
    cutCross k rootColors outerColors undecided key.right
  let color := cutColor outerColors undecided
  let pair := colorEdge (color key.left) (color key.right) key.forward +
    colorEdge (color key.right) (color key.left) key.backward
  2 * (base - 104) + 2 * R * cross + R * (R - 1) * pair

def momentPair (n k : Nat) (entries : List (Nat × Int)) (key : OutsideKey) : Int :=
  let codes := [key.left, key.right]
  let coeff := fun a b => (entries.lookup a).getD 0 * (entries.lookup b).getD 0
  let diag := (codes.map fun a => coeff a a).sum
  let all := (codes.map fun a => (codes.map (coeff a)).sum).sum
  let same := pairFactor n (k+2) k 1 1
  let split := pairFactor n (k+2) k 1 2
  split * all + (same - split) * diag

def gapPair (n k : Nat) (offset : Int) (contribution : Nat → Int)
    (key : OutsideKey) : Int :=
  let x := contribution key.left
  let y := contribution key.right
  let S : Int := 2
  let D := x+y
  let Q := x*x+y*y
  let R : Int := (n-k : Nat)
  S * (S - 1) * (offset * (offset - 1)) + R * (S - 1) * ((2 * offset - 1) * D + Q) +
    R * (R - 1) * (D * D - Q)

def edgePair (n : Nat) (P : Matrix k) (sign threshold : Int) (key : OutsideKey) : Int :=
  let base := ((List.finRange k).map fun i =>
    ((List.finRange k).map fun j => if P i j then sign else 0).sum).sum
  let cross code := ((List.finRange k).map fun i =>
    if code.testBit i.val then sign else 0).sum
  let forward := if key.forward then sign else 0
  let backward := if key.backward then sign else 0
  let R : Int := (n-k : Nat)
  2 * (base - threshold) + 2 * R * (cross key.left + cross key.right) +
    R * (R - 1) * (forward + backward)

def pairScoreFromRoots (B : Matrix h) (roots : List (List (Fin h)))
    (rows : List (Nat × (OutsideKey → Int))) : Int :=
  let keys := roots.map (outsideKey B)
  weightedScore (keys.map fun key => (key, 1))
    (fun key => (rows.map fun (w,row) => (w : Int) * row key).sum)
    6 (fun key => (31*key.left+key.right)*4 + 2*key.forward.toNat + key.backward.toNat)

def pairScore (B : Matrix h) (P : Matrix k) (rows : List (Nat × (OutsideKey → Int))) : Int :=
  pairScoreFromRoots B (prunedRoots B P) rows

def pinnedRoots (A : Matrix h) (P : Matrix (k + 1)) (pivot : Fin h) :
    List (List (Fin h)) :=
  if A pivot pivot == P 0 0 then
    (rootsWith A k (tail P) (fun i x =>
      (x != pivot) && (A pivot x == P 0 i.succ) && (A x pivot == P i.succ 0))).map
        (pivot :: ·)
  else []

def pairScorePinned (B : Matrix h) (P : Matrix (k + 1))
    (rows : List (Nat × (OutsideKey → Int))) (pivot : Fin h) : Int :=
  pairScoreFromRoots B (pinnedRoots B P pivot) rows

def edgeTerm (A : Matrix h) (roots : List (Fin h)) (P : Matrix k)
    (sign R threshold : Int) : Int :=
  let outer := outside roots
  let s : Int := outer.length
  let base := ((List.finRange k).map fun i =>
    ((List.finRange k).map fun j => if P i j then sign else 0).sum).sum
  let cross := (outer.map fun x => (roots.map fun y => if A y x then sign else 0).sum).sum
  let pairs := (outer.map fun x => (outer.map fun y =>
    if x = y then 0 else if A x y then sign else 0).sum).sum
  s * (s - 1) * (base - threshold) + 2 * R * (s - 1) * cross + R * (R - 1) * pairs

def oneMomentTerm (n : Nat) (A : Matrix h) (roots : List (Fin h))
    (entries : List (Nat × Int)) : Int :=
  let bank := (outside roots).map fun x => (x, (entries.lookup (profile A roots x)).getD 0)
  (bank.map fun (x,a) => (bank.map fun (y,b) =>
    pairFactor n h roots.length 1 (if x = y then 1 else 2) * (a*b)).sum).sum

def plainScore (A : Matrix h) (P : Matrix k) (rows : List (Nat × (List (Fin h) → Int))) : Int :=
  let remaining := h - (k + 2)
  ((prunedRoots A P).map fun root => (rows.map fun (w,row) =>
    (w : Int) * (descFactorial remaining remaining : Int) * row root).sum).sum

end Erd23Core





