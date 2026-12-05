import FlagReplayCoreSieve

/-! Enumerate root orders from labeled representatives of each set of vertices. -/
namespace Erd23Core

abbrev RootTag (h : Nat) := Nat × List (Fin h)

def reorder (vertices : List (Fin h)) (positions : List (Fin k)) : List (Fin h) :=
  positions.filterMap fun i => vertices[i.val]?

def taggedRoots (tags : List (RootTag h)) (word : Nat) (automorphisms : List (List (Fin k))) :
    List (List (Fin h)) :=
  tags.flatMap fun tag =>
    if tag.1 = word then automorphisms.map (reorder tag.2) else []

def checkRootTag (A : Matrix h) (k : Nat) (tag : RootTag h) : Bool :=
  (tag.2.length == k) && decide tag.2.Nodup &&
    (List.finRange k).all fun i => (List.finRange k).all fun j =>
      match tag.2[i.val]?,tag.2[j.val]? with
      | some x,some y => A x y == adjacency tag.1 i.val j.val
      | _,_ => false

def checkFootprintTags (A : Matrix h) (k : Nat) (tags : List (RootTag h)) : Bool :=
  let bitmaps := tags.map fun tag => rootBitmap tag.2
  decide bitmaps.Nodup &&
    tags.all (checkRootTag A k) &&
    (subsets k (List.finRange h)).all fun root => bitmaps.contains (rootBitmap root)

def checkModelSeparation (k : Nat) (models : List Nat) : Bool :=
  let signatures := models.map fun word => (word, patternFingerprint (matrix k word))
  signatures.all fun (a,s) => signatures.all fun (b,t) =>
    (a == b) || (s != t) || (prunedRoots (matrix k a) (matrix k b)).isEmpty

def checkTagLabels (models : List Nat) (tags : List (RootTag h)) : Bool :=
  tags.all fun tag => models.contains tag.1

def taggedRepresentatives (tags : List (RootTag h)) (word : Nat) : List (List (Fin h)) :=
  (tags.filter fun tag => tag.1 == word).map Prod.snd

end Erd23Core




