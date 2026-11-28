import Std

/-!
# The block family `(x_t,w_t)` in Lean

This file generalizes the finite encoding in
`publish/kl-genus-zero-counterexample/lean/KLGenusZeroRefute.lean` from size 12
to the size `n(t)=7+3t` used by the explicit family.  One-line permutations are
functions `Fin n → Fin n`; `p i` is the value at position `i`.

The finite theorems are intended to be kernel-checked.  The universally
quantified part of the file is developed explicitly rather than by reflection:
no `sorry`, no `native_decide`, and no custom axioms are used.
-/

namespace KLGenusZeroFamily

/-- Number of positions at level `t`. -/
def size (t : Nat) : Nat := 7 + 3*t

theorem size_pos (t : Nat) : 0 < size t := by
  unfold size
  omega

abbrev Pos (t : Nat) := Fin (size t)
abbrev PermutationData (t : Nat) := Pos t → Pos t
abbrev TranspositionAt (t : Nat) := Pos t × Pos t

/-- Kernel-small list lookup with a default. -/
def nthD : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n+1, d => nthD xs n d

theorem nthD_lt (l : List Nat) (idx d b : Nat) (hd : d < b)
    (hl : ∀ a ∈ l, a < b) : nthD l idx d < b := by
  induction l generalizing idx with
  | nil => exact hd
  | cons x xs ih =>
    cases idx with
    | zero => exact hl x (by simp)
    | succ k =>
      exact ih k (fun a ha => hl a (by simp only [List.mem_cons]; exact Or.inr ha))

/-- Values of `x_t`, in zero-based one-line notation.  The final lookup table
is the fixed eight-entry suffix starting at position `3t-1`. -/
def xNatEntry (t pos : Nat) : Nat :=
  if t = 0 then
    nthD [2,1,0,6,4,3,5] pos 0
  else
    if pos < t then t + 3 - pos
    else if pos < 2*t - 1 then pos + t + 7
    else if pos = 2*t - 1 then 2
    else if pos < 3*t - 1 then 4*t + 6 - pos
    else nthD [1,0,3*t+6,t+6,t+5,t+4,3,t+7] (pos - (3*t - 1)) 0

/-- Values of `w_t`, in zero-based one-line notation. -/
def wNatEntry (t pos : Nat) : Nat :=
  if t = 0 then
    nthD [6,2,3,4,5,0,1] pos 0
  else
    if pos < 2*t - 1 then pos + t + 8
    else if pos < 3*t + 3 then pos + 5 - 2*t
    else pos - (3*t + 3)

theorem base_x_lt (pos : Nat) : nthD [2,1,0,6,4,3,5] pos 0 < 7 := by
  apply nthD_lt _ _ _ _ (by omega)
  intro a ha
  simp at ha
  omega

theorem base_w_lt (pos : Nat) : nthD [6,2,3,4,5,0,1] pos 0 < 7 := by
  apply nthD_lt _ _ _ _ (by omega)
  intro a ha
  simp at ha
  omega

theorem x_suffix_lt (t k : Nat) (ht : 1 ≤ t) :
    nthD [1,0,3*t+6,t+6,t+5,t+4,3,t+7] k 0 < size t := by
  unfold size
  apply nthD_lt _ _ _ _ (by omega)
  intro a ha
  simp at ha
  omega

/-- Every value of the lower endpoint is in range. -/
theorem xNatEntry_lt (t pos : Nat) (hpos : pos < size t) :
    xNatEntry t pos < size t := by
  unfold size at hpos ⊢
  by_cases ht : t = 0
  · subst t
    simp [xNatEntry]
    exact base_x_lt pos
  · have htpos : 1 ≤ t := Nat.pos_of_ne_zero ht
    unfold xNatEntry
    simp [ht]
    by_cases h1 : pos < t
    · simp [h1]
      omega
    · simp [h1]
      by_cases h2 : pos < 2*t - 1
      · simp [h2]
        omega
      · simp [h2]
        by_cases h3 : pos = 2*t - 1
        · simp [h3]
          omega
        · simp [h3]
          by_cases h4 : pos < 3*t - 1
          · simp [h4]
            omega
          · simp [h4]
            exact x_suffix_lt t (pos - (3*t - 1)) htpos

/-- Every value of the upper endpoint is in range. -/
theorem wNatEntry_lt (t pos : Nat) (hpos : pos < size t) :
    wNatEntry t pos < size t := by
  unfold size at hpos ⊢
  by_cases ht : t = 0
  · subst t
    simp [wNatEntry]
    exact base_w_lt pos
  · have htpos : 1 ≤ t := Nat.pos_of_ne_zero ht
    unfold wNatEntry
    simp [ht]
    by_cases h1 : pos < 2*t - 1
    · simp [h1]
      omega
    · simp [h1]
      by_cases h2 : pos < 3*t + 3
      · simp [h2]
        omega
      · simp [h2]
        omega

/-- Lower endpoint as a one-line permutation-shaped function. -/
def xFun (t : Nat) : PermutationData t := fun i =>
  ⟨xNatEntry t i.val, xNatEntry_lt t i.val i.isLt⟩

/-- Upper endpoint as a one-line permutation-shaped function. -/
def wFun (t : Nat) : PermutationData t := fun i =>
  ⟨wNatEntry t i.val, wNatEntry_lt t i.val i.isLt⟩

def positions (t : Nat) : List (Pos t) := List.finRange (size t)

/-- A one-line function represents a permutation when it is injective. -/
abbrev IsPermutationAt (t : Nat) (p : PermutationData t) : Prop :=
  ∀ i j : Pos t, (p i).val = (p j).val → i.val = j.val

/-- Coxeter length: the number of inversions of the one-line notation. -/
def inversionLength (t : Nat) (p : PermutationData t) : Nat :=
  (positions t).foldl (fun acc i =>
    acc + (positions t).foldl (fun acc2 j =>
      if i.val < j.val && (p j).val < (p i).val then acc2 + 1 else acc2) 0) 0

/-- The strict-prefix rank-matrix entry `#{k < i : j ≤ p(k)}`. -/
def rankCount (t : Nat) (p : PermutationData t) (i j : Pos t) : Nat :=
  ((positions t).filter (fun k => k.val < i.val && j.val ≤ (p k).val)).length

/-- Type-A Bruhat order by the rank-matrix criterion. -/
abbrev BruhatLeAt (t : Nat) (x w : PermutationData t) : Prop :=
  ∀ i j : Pos t, rankCount t x i j ≤ rankCount t w i j

/-- Boolean form of the rank-matrix comparison. -/
def bruhatLeB (t : Nat) (x w : PermutationData t) : Bool :=
  (positions t).all (fun i =>
    (positions t).all (fun j => Nat.ble (rankCount t x i j) (rankCount t w i j)))

/-- Position transposition: swap the values in positions `a` and `b`. -/
def transposePositions (t : Nat) (p : PermutationData t) (a b : Pos t) : PermutationData t := fun i =>
  if i.val = a.val then p b else if i.val = b.val then p a else p i

def applyTranspositions (t : Nat) (p : PermutationData t) : List (TranspositionAt t) → PermutationData t
  | [] => p
  | (a,b) :: ts => applyTranspositions t (transposePositions t p a b) ts

/-- First position (if any) sent to value `v`; used as permutation inversion. -/
def findPosition (t : Nat) (p : PermutationData t) (v : Pos t) : Pos t :=
  match (positions t).find? (fun i => (p i).val == v.val) with
  | some i => i
  | none => ⟨0, size_pos t⟩

/-- Inverse of a permutation in one-line notation. -/
def inversePerm (t : Nat) (p : PermutationData t) : PermutationData t := fun v =>
  findPosition t p v

/-- Composition of one-line permutations as functions, `(f ∘ g)(i) = f(g(i))`. -/
def composePerm (t : Nat) (f g : PermutationData t) : PermutationData t := fun i =>
  f (g i)

/-- The relative permutation `x^-1 w`. -/
def relativePerm (t : Nat) (x w : PermutationData t) : PermutationData t :=
  composePerm t (inversePerm t x) w

/-- Follow the orbit of `start`; fuel `size t` is enough for a permutation of `size t` points. -/
def orbitListAux (t : Nat) (p : PermutationData t) (start : Pos t) :
    Nat → Pos t → List (Pos t) → List (Pos t)
  | 0, _, acc => acc.reverse
  | fuel+1, cur, acc =>
      if cur.val == start.val && !acc.isEmpty then acc.reverse
      else orbitListAux t p start fuel (p cur) (cur :: acc)

def orbitList (t : Nat) (p : PermutationData t) (start : Pos t) : List (Pos t) :=
  orbitListAux t p start (size t) start []

def markMany (visited : List Bool) : List (Pos t) → List Bool
  | [] => visited
  | i :: is => markMany (visited.set i.val true) is

/-- All cycle supports of a permutation, including one-point cycles. -/
def cyclesOf (t : Nat) (p : PermutationData t) : List (List (Pos t)) :=
  let initial := List.replicate (size t) false
  let step := fun (state : List Bool × List (List (Pos t))) (i : Pos t) =>
    let visited := state.1
    let cycles := state.2
    if nthD visited i.val false then state
    else
      let orb := orbitList t p i
      (markMany visited orb, cycles ++ [orb])
  ((positions t).foldl step (initial, [])).2

/-- Number of cycles, fixed points included. -/
def cycleCount (t : Nat) (p : PermutationData t) : Nat := (cyclesOf t p).length

/-- Warrington's cancellation difference. -/
def warringtonD (t : Nat) (x w : PermutationData t) (i j : Pos t) : Int :=
  (rankCount t w i j : Int) - (rankCount t x i j : Int)

/-- There is no common entry whose cancellation difference vanishes. -/
abbrev UncompressibleAt (t : Nat) (x w : PermutationData t) : Prop :=
  ∀ i : Pos t, (x i).val = (w i).val → warringtonD t x w i (x i) ≠ 0

/-- Undirected adjacency coming from one edge of a chain. -/
def transpositionAdjacent (t : Nat) (edges : List (TranspositionAt t)) (a b : Pos t) : Bool :=
  edges.any (fun e => (e.1.val == a.val && e.2.val == b.val) || (e.1.val == b.val && e.2.val == a.val))

/-- One expansion step of a Boolean reachability vector indexed by positions. -/
def reachStep (t : Nat) (edges : List (TranspositionAt t)) (reach : List Bool) : List Bool :=
  (positions t).map (fun b =>
    nthD reach b.val false ||
    (positions t).any (fun a => nthD reach a.val false && transpositionAdjacent t edges a b))

def iterateReach (t : Nat) : Nat → List (TranspositionAt t) → List Bool → List Bool
  | 0, _, reach => reach
  | n+1, edges, reach => iterateReach t n edges (reachStep t edges reach)

/-- Reachability in the transposition graph. -/
def reachableInTranspositionGraph (t : Nat) (edges : List (TranspositionAt t)) (a b : Pos t) : Bool :=
  let initial := (positions t).map (fun v => v.val == a.val)
  nthD (iterateReach t (size t) edges initial) b.val false

/-- Connectivity of the graph on positions with chain transpositions as edges. -/
abbrev TranspositionGraphConnectedAt (t : Nat) (edges : List (TranspositionAt t)) : Prop :=
  ∀ a b : Pos t, reachableInTranspositionGraph t edges a b = true

/-- Length difference along the interval. -/
def intervalLengthDiff (t : Nat) (x w : PermutationData t) : Nat :=
  inversionLength t w - inversionLength t x

/-- The integer `G=(d-m-c+2)/2` from the conjecture; here `m=size t`. -/
def genusG (m d c : Nat) : Int :=
  ((d : Int) - (m : Int) - (c : Int) + 2) / 2

/-- Oddness of the interval length difference. -/
abbrev oddLengthDiff (t : Nat) (x w : PermutationData t) : Prop :=
  intervalLengthDiff t x w % 2 = 1

/-- Reflective saturated-chain checker.  Each edge is applied to the current state;
    the length must increase by exactly one and the result must stay below `w`. -/
def saturatedChainCorrectB (t : Nat) (w : PermutationData t) :
    PermutationData t → List (TranspositionAt t) → Bool
  | _, [] => true
  | u, (a,b) :: ts =>
      let v := transposePositions t u a b
      inversionLength t v == inversionLength t u + 1 &&
      bruhatLeB t v w &&
      saturatedChainCorrectB t w v ts

/-- The supplied transpositions form a saturated chain staying below `w`. -/
abbrev IsSaturatedChainToAt (t : Nat) (w x : PermutationData t)
    (edges : List (TranspositionAt t)) : Prop :=
  saturatedChainCorrectB t w x edges = true

/-- Position constructor used in generated data.  The entries used below are in range;
    the modulus only gives a total constructor and is removed by later correctness lemmas. -/
def posOf (t k : Nat) : Pos t := ⟨k % size t, Nat.mod_lt _ (size_pos t)⟩

def posPair (t a b : Nat) : TranspositionAt t := (posOf t a, posOf t b)

/-- Count `count` indices beginning at `start`. -/
def intervalMap (count start : Nat) (f : Nat → TranspositionAt t) : List (TranspositionAt t) :=
  (List.range count).map (fun k => f (start + k))

/-- The explicit transposition chain displayed in `FAMILY.md`. -/
def displayedTranspositions (t : Nat) : List (TranspositionAt t) :=
  if t = 0 then
    [posPair t 0 3, posPair t 1 3, posPair t 2 3, posPair t 2 5,
     posPair t 3 4, posPair t 4 5, posPair t 4 6]
  else
    let h := 2*t - 2
    let r := 3*t - 2
    let M := 3*t + 1
    intervalMap (t-1) 0 (fun i => posPair t i (r-i)) ++
    intervalMap (t-1) (t-1) (fun i => posPair t i (i+1)) ++
    intervalMap (t-1) 0 (fun k => posPair t h (2*t+k)) ++
    [posPair t h M] ++
    intervalMap (t-1) (2*t-1) (fun i => posPair t i (i+1)) ++
    [posPair t r M,
     posPair t (M-2) M, posPair t (M-2) (M+3),
     posPair t (M-1) M, posPair t (M-1) (M+2), posPair t M (M+1),
     posPair t (M+1) (M+2), posPair t (M+1) (M+3),
     posPair t (M+1) (M+4), posPair t (M+1) (M+5)]

/-- The endpoint reached by applying the displayed chain. -/
def displayedChainEnd (t : Nat) : PermutationData t :=
  applyTranspositions t (xFun t) (displayedTranspositions t)

/-- The relative permutation of the family endpoints. -/
def familyRelative (t : Nat) : PermutationData t :=
  relativePerm t (xFun t) (wFun t)

end KLGenusZeroFamily

