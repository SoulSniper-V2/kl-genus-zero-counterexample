import Std

/-!
Kernel-checkable finite data for the claimed counterexample to PatternMiner's
`conj:kl-genus-zero`.  Permutations are in zero-based one-line notation as
functions `Fin 12 → Fin 12`: `p i` is the value at position `i`.

The finite checkers deliberately avoid `List.getD` and `BEq` on `Fin`: in core
Lean those convenient library definitions can pull `propext` or classical
instances into an otherwise computational proof.  The small replacements here
keep the final `#print axioms` output empty.
-/

namespace KLGenusZeroRefute

abbrev Pos12 := Fin 12
abbrev Perm12 := Fin 12 → Fin 12
abbrev Transposition12 := Pos12 × Pos12
abbrev ChainStep12 := Transposition12 × Perm12

/-- Numeral constructor for `Fin 12` whose proof term is kernel-small and axiom-free. -/
def p12 (n : Nat) (h : n < 12 := by decide) : Pos12 := ⟨n,h⟩

def positions12 : List Pos12 := List.finRange 12

/-- Kernel-small list lookup with a default. -/
def nthD : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n+1, d => nthD xs n d

/-- Convert a twelve-entry table to a one-line function. -/
def permOfTable (table : List Pos12) : Perm12 := fun i =>
  nthD table i.val (p12 0)

/-- The lower witness permutation `10765432ba98` in hexadecimal one-line notation. -/
def witnessX : Perm12 :=
  permOfTable [p12 1, p12 0, p12 7, p12 6, p12 5, p12 4, p12 3, p12 2, p12 11, p12 10, p12 9, p12 8]

/-- The upper witness permutation `479ab0135682` in hexadecimal one-line notation. -/
def witnessW : Perm12 :=
  permOfTable [p12 4, p12 7, p12 9, p12 10, p12 11, p12 0, p12 1, p12 3, p12 5, p12 6, p12 8, p12 2]

/-- A one-line function represents a permutation when it is injective. -/
abbrev IsPermutation12 (p : Perm12) : Prop :=
  ∀ i j : Pos12, (p i).val = (p j).val → i.val = j.val

/-- Coxeter length: the number of inversions of the one-line notation. -/
def inversionLength (p : Perm12) : Nat :=
  positions12.foldl (fun acc i =>
    acc + positions12.foldl (fun acc2 j =>
      if i.val < j.val && (p j).val < (p i).val then acc2 + 1 else acc2) 0) 0

/-- The strict-prefix rank-matrix entry `#{k < i : j ≤ p(k)}`. -/
def rankCount (p : Perm12) (i j : Pos12) : Nat :=
  (positions12.filter (fun k => k.val < i.val && j.val ≤ (p k).val)).length

/--
Type-A Bruhat order by the rank-matrix criterion.  With one-based mathematical
labels this is `# {k<i : x(k) ≥ j} ≤ # {k<i : w(k) ≥ j}` at all positions `i`
and values `j`; the zero-based values used here are exactly the one-based values
minus one.
-/
abbrev BruhatLe (x w : Perm12) : Prop :=
  ∀ i j : Pos12, rankCount x i j ≤ rankCount w i j

/-- Boolean form of the same rank-matrix comparison, for use in reflective chain checking. -/
def bruhatLeB (x w : Perm12) : Bool :=
  positions12.all (fun i =>
    positions12.all (fun j => Nat.ble (rankCount x i j) (rankCount w i j)))

/-- Position transposition: swap the values in positions `a` and `b`. -/
def transposePositions (p : Perm12) (a b : Pos12) : Perm12 := fun i =>
  if i.val = a.val then p b else if i.val = b.val then p a else p i

def applyTranspositions (p : Perm12) : List Transposition12 → Perm12
  | [] => p
  | (a,b) :: ts => applyTranspositions (transposePositions p a b) ts

/-- Chain state 1, one-line `40765132ba98`. -/
def chainState1 : Perm12 :=
  permOfTable [p12 4, p12 0, p12 7, p12 6, p12 5, p12 1, p12 3, p12 2, p12 11, p12 10, p12 9, p12 8]

/-- Chain state 2, one-line `47065132ba98`. -/
def chainState2 : Perm12 :=
  permOfTable [p12 4, p12 7, p12 0, p12 6, p12 5, p12 1, p12 3, p12 2, p12 11, p12 10, p12 9, p12 8]

/-- Chain state 3, one-line `47605132ba98`. -/
def chainState3 : Perm12 :=
  permOfTable [p12 4, p12 7, p12 6, p12 0, p12 5, p12 1, p12 3, p12 2, p12 11, p12 10, p12 9, p12 8]

/-- Chain state 4, one-line `47905132ba68`. -/
def chainState4 : Perm12 :=
  permOfTable [p12 4, p12 7, p12 9, p12 0, p12 5, p12 1, p12 3, p12 2, p12 11, p12 10, p12 6, p12 8]

/-- Chain state 5, one-line `47950132ba68`. -/
def chainState5 : Perm12 :=
  permOfTable [p12 4, p12 7, p12 9, p12 5, p12 0, p12 1, p12 3, p12 2, p12 11, p12 10, p12 6, p12 8]

/-- Chain state 6, one-line `479a0132b568`. -/
def chainState6 : Perm12 :=
  permOfTable [p12 4, p12 7, p12 9, p12 10, p12 0, p12 1, p12 3, p12 2, p12 11, p12 5, p12 6, p12 8]

/-- Chain state 7, one-line `479a1032b568`. -/
def chainState7 : Perm12 :=
  permOfTable [p12 4, p12 7, p12 9, p12 10, p12 1, p12 0, p12 3, p12 2, p12 11, p12 5, p12 6, p12 8]

/-- Chain state 8, one-line `479a3012b568`. -/
def chainState8 : Perm12 :=
  permOfTable [p12 4, p12 7, p12 9, p12 10, p12 3, p12 0, p12 1, p12 2, p12 11, p12 5, p12 6, p12 8]

/-- Chain state 9, one-line `479ab0123568`. -/
def chainState9 : Perm12 :=
  permOfTable [p12 4, p12 7, p12 9, p12 10, p12 11, p12 0, p12 1, p12 2, p12 3, p12 5, p12 6, p12 8]

/-- Chain state 10, one-line `479ab0132568`. -/
def chainState10 : Perm12 :=
  permOfTable [p12 4, p12 7, p12 9, p12 10, p12 11, p12 0, p12 1, p12 3, p12 2, p12 5, p12 6, p12 8]

/-- Chain state 11, one-line `479ab0135268`. -/
def chainState11 : Perm12 :=
  permOfTable [p12 4, p12 7, p12 9, p12 10, p12 11, p12 0, p12 1, p12 3, p12 5, p12 2, p12 6, p12 8]

/-- Chain state 12, one-line `479ab0135628`. -/
def chainState12 : Perm12 :=
  permOfTable [p12 4, p12 7, p12 9, p12 10, p12 11, p12 0, p12 1, p12 3, p12 5, p12 6, p12 2, p12 8]

/-- Chain state 13, one-line `479ab0135682`. -/
def chainState13 : Perm12 :=
  permOfTable [p12 4, p12 7, p12 9, p12 10, p12 11, p12 0, p12 1, p12 3, p12 5, p12 6, p12 8, p12 2]

/-- The explicit saturated chain: a position transposition and the resulting one-line permutation. -/
def witnessChainSteps : List ChainStep12 :=
  [((p12 0,p12 5), chainState1),
  ((p12 1,p12 2), chainState2),
  ((p12 2,p12 3), chainState3),
  ((p12 2,p12 10), chainState4),
  ((p12 3,p12 4), chainState5),
  ((p12 3,p12 9), chainState6),
  ((p12 4,p12 5), chainState7),
  ((p12 4,p12 6), chainState8),
  ((p12 4,p12 8), chainState9),
  ((p12 7,p12 8), chainState10),
  ((p12 8,p12 9), chainState11),
  ((p12 9,p12 10), chainState12),
  ((p12 10,p12 11), chainState13)]

/-- The thirteen transpositions produced by the independent Python checker. -/
def witnessTranspositions : List Transposition12 :=
  witnessChainSteps.map Prod.fst

/-- Reflective checker for one step and then the rest of a saturated chain. -/
def saturatedChainCorrectB (w : Perm12) : Perm12 → List ChainStep12 → Bool
  | _, [] => true
  | u, ((a,b),v) :: ts =>
      positions12.all (fun i => (v i).val == (transposePositions u a b i).val) &&
      inversionLength v == inversionLength u + 1 &&
      bruhatLeB v w &&
      saturatedChainCorrectB w v ts

/--
The supplied chain steps form a saturated chain into `w`: every step is the
claimed position transposition, has length exactly one higher, and stays below `w`.
-/
abbrev IsSaturatedChainTo (w : Perm12) (x : Perm12) (steps : List ChainStep12) : Prop :=
  saturatedChainCorrectB w x steps = true

/-- First position (if any) sent to value `v`; used as permutation inversion. -/
def findPosition (p : Perm12) (v : Pos12) : Pos12 :=
  match positions12.find? (fun i => (p i).val == v.val) with
  | some i => i
  | none => p12 0

/-- Inverse of a permutation in one-line notation. -/
def inversePerm (p : Perm12) : Perm12 := fun v => findPosition p v

/-- Composition of one-line permutations as functions, `(f ∘ g)(i) = f(g(i))`. -/
def composePerm (f g : Perm12) : Perm12 := fun i => f (g i)

/-- The relative permutation `x^-1 w`. -/
def relativePerm (x w : Perm12) : Perm12 := composePerm (inversePerm x) w

/-- Follow the orbit of `start`; fuel `12` is enough for a permutation of twelve points. -/
def orbitListAux (p : Perm12) (start : Pos12) : Nat → Pos12 → List Pos12 → List Pos12
  | 0, _, acc => acc.reverse
  | fuel+1, cur, acc =>
      if cur.val == start.val && !acc.isEmpty then acc.reverse
      else orbitListAux p start fuel (p cur) (cur :: acc)

def orbitList (p : Perm12) (start : Pos12) : List Pos12 :=
  orbitListAux p start 12 start []

def markMany (visited : List Bool) : List Pos12 → List Bool
  | [] => visited
  | i :: is => markMany (visited.set i.val true) is

/-- All cycle supports of a permutation, including one-point cycles. -/
def cyclesOf (p : Perm12) : List (List Pos12) :=
  let initial := List.replicate 12 false
  let step := fun (state : List Bool × List (List Pos12)) (i : Pos12) =>
    let visited := state.1
    let cycles := state.2
    if nthD visited i.val false then state
    else
      let orb := orbitList p i
      (markMany visited orb, cycles ++ [orb])
  (positions12.foldl step (initial, [])).2

/-- Number of cycles, fixed points included. -/
def cycleCount (p : Perm12) : Nat := (cyclesOf p).length

/-- Warrington's cancellation difference
`D_{x,w}(i,j) = # {k<i:w(k) ≥ j} - # {k<i:x(k) ≥ j}`. -/
def warringtonD (x w : Perm12) (i j : Pos12) : Int :=
  (rankCount w i j : Int) - (rankCount x i j : Int)

/--
Uncompressibility in Warrington's sense: there is no common entry
`x(i)=w(i)=j` whose cancellation difference `D_{x,w}(i,j)` vanishes.
-/
abbrev Uncompressible (x w : Perm12) : Prop :=
  ∀ i : Pos12, (x i).val = (w i).val → warringtonD x w i (x i) ≠ 0

/-- Undirected adjacency coming from one edge of the explicit chain. -/
def transpositionAdjacent (edges : List Transposition12) (a b : Pos12) : Bool :=
  edges.any (fun e => (e.1.val == a.val && e.2.val == b.val) || (e.1.val == b.val && e.2.val == a.val))

/-- One expansion step of a Boolean reachability vector indexed by positions. -/
def reachStep (edges : List Transposition12) (reach : List Bool) : List Bool :=
  positions12.map (fun b =>
    nthD reach b.val false ||
    positions12.any (fun a => nthD reach a.val false && transpositionAdjacent edges a b))

def iterateReach : Nat → List Transposition12 → List Bool → List Bool
  | 0, _, reach => reach
  | n+1, edges, reach => iterateReach n edges (reachStep edges reach)

/--
Twelve-step reachability in the twelve-vertex transposition graph.  Twelve is a
sufficient bound because a simple path in this graph has at most eleven edges.
-/
def reachableInTranspositionGraph (edges : List Transposition12) (a b : Pos12) : Bool :=
  let initial := positions12.map (fun v => v.val == a.val)
  nthD (iterateReach 12 edges initial) b.val false

/-- Connectivity of the graph on the twelve positions with the chain transpositions as edges. -/
abbrev TranspositionGraphConnected (edges : List Transposition12) : Prop :=
  ∀ a b : Pos12, reachableInTranspositionGraph edges a b = true

/-- Length difference along the interval. -/
def intervalLengthDiff (x w : Perm12) : Nat := inversionLength w - inversionLength x

/-- The integer `G=(d-m-c+2)/2` from the conjecture; here `m=12`. -/
def genusG (m d c : Nat) : Int :=
  ((d : Int) - (m : Int) - (c : Int) + 2) / 2

/-- Oddness of the interval length difference. -/
abbrev oddLengthDiff (x w : Perm12) : Prop := intervalLengthDiff x w % 2 = 1

/-- The final listed state of the explicit chain. -/
def witnessChainEnd : Perm12 := chainState13

/-- The relative permutation of the two witnesses. -/
def witnessRelative : Perm12 := relativePerm witnessX witnessW

/-- Both one-line tables really are permutations of the twelve positions. -/
theorem witness_tables_are_permutations :
    IsPermutation12 witnessX ∧ IsPermutation12 witnessW := by
  decide


/-- The scanned inverses really are right inverses at every value. -/
theorem witness_inverse_correct :
    (∀ v : Pos12, (witnessX (inversePerm witnessX v)).val = v.val) ∧
    (∀ v : Pos12, (witnessW (inversePerm witnessW v)).val = v.val) := by
  decide +kernel

/-- The lower witness is below the upper witness in the rank-matrix Bruhat criterion. -/
theorem witness_bruhat_le : BruhatLe witnessX witnessW := by
  decide

/-- Lengths and the odd length difference `d=13`. -/
theorem witness_length_data :
    inversionLength witnessX = 22 ∧
    inversionLength witnessW = 35 ∧
    intervalLengthDiff witnessX witnessW = 13 ∧
    oddLengthDiff witnessX witnessW := by
  decide

/-- The relative permutation is the one computed independently, and it has three cycles. -/
theorem witness_cycle_data :
    (∀ i : Pos12,
      (witnessRelative i).val = (
        if i.val = 0 then 5 else
        if i.val = 1 then 2 else
        if i.val = 2 then 10 else
        if i.val = 3 then 9 else
        if i.val = 4 then 8 else
        if i.val = 5 then 1 else
        if i.val = 6 then 0 else
        if i.val = 7 then 6 else
        if i.val = 8 then 4 else
        if i.val = 9 then 3 else
        if i.val = 10 then 11 else 7)) ∧
    cycleCount witnessRelative = 3 := by
  constructor
  · decide
  · decide

/-- There is no Warrington cancellation entry. -/
theorem witness_uncompressible : Uncompressible witnessX witnessW := by
  decide

/-- The thirteen supplied transpositions form a saturated chain staying below `witnessW`. -/
theorem witness_chain_is_saturated :
    IsSaturatedChainTo witnessW witnessX witnessChainSteps := by
  decide

/-- The explicit saturated chain ends at the upper witness, checked at every position. -/
theorem witness_chain_reaches_w :
    ∀ i : Pos12, (witnessChainEnd i).val = (witnessW i).val := by
  decide

/-- The graph of the explicit saturated chain is connected. -/
theorem witness_transposition_graph_connected :
    TranspositionGraphConnected witnessTranspositions := by
  decide

/-- The genus statistic of the witness is zero. -/
theorem witness_genus_zero :
    genusG 12 (intervalLengthDiff witnessX witnessW) (cycleCount witnessRelative) = 0 := by
  decide

/--
Combined finite certificate: the witness lies in the hypothesis class of
`conj:kl-genus-zero` (with the transposition graph supplied by the explicit
saturated chain above), and its genus statistic is zero.
-/
theorem witness_satisfies_conjecture_hypotheses :
    IsPermutation12 witnessX ∧
    IsPermutation12 witnessW ∧
    (∀ v : Pos12, (witnessX (inversePerm witnessX v)).val = v.val) ∧
    (∀ v : Pos12, (witnessW (inversePerm witnessW v)).val = v.val) ∧
    BruhatLe witnessX witnessW ∧
    intervalLengthDiff witnessX witnessW = 13 ∧
    oddLengthDiff witnessX witnessW ∧
    cycleCount witnessRelative = 3 ∧
    Uncompressible witnessX witnessW ∧
    IsSaturatedChainTo witnessW witnessX witnessChainSteps ∧
    (∀ i : Pos12, (witnessChainEnd i).val = (witnessW i).val) ∧
    TranspositionGraphConnected witnessTranspositions ∧
    genusG 12 (intervalLengthDiff witnessX witnessW) (cycleCount witnessRelative) = 0 := by
  exact ⟨
    witness_tables_are_permutations.1,
    witness_tables_are_permutations.2,
    witness_inverse_correct.1,
    witness_inverse_correct.2,
    witness_bruhat_le,
    witness_length_data.2.2.1,
    witness_length_data.2.2.2,
    witness_cycle_data.2,
    witness_uncompressible,
    witness_chain_is_saturated,
    witness_chain_reaches_w,
    witness_transposition_graph_connected,
    witness_genus_zero⟩

#eval (positions12.map witnessX).map Fin.val
#eval (positions12.map witnessW).map Fin.val
#eval inversionLength witnessX
#eval inversionLength witnessW
#eval (positions12.map witnessRelative).map Fin.val
#eval cycleCount witnessRelative
#eval witnessTranspositions.length

#print axioms witness_tables_are_permutations
#print axioms witness_inverse_correct
#print axioms witness_bruhat_le
#print axioms witness_length_data
#print axioms witness_cycle_data
#print axioms witness_uncompressible
#print axioms witness_chain_is_saturated
#print axioms witness_chain_reaches_w
#print axioms witness_transposition_graph_connected
#print axioms witness_genus_zero
#print axioms witness_satisfies_conjecture_hypotheses

end KLGenusZeroRefute
