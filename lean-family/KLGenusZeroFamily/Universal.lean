import Mathlib.Tactic
import KLGenusZeroFamily.Inversions

/-!
# Universal consequences of the inversion calculation

The word-level inversion calculation in `Inversions.lean` is summarized here as
a theorem about every nonnegative level.  The base level is checked directly;
positive levels use the block calculation.
-/

namespace KLGenusZeroFamily

/-- Lower endpoint word at every level. -/
def xWord (t : Nat) : List Nat :=
  if t = 0 then [2,1,0,6,4,3,5] else xWordPos t

/-- Upper endpoint word at every level. -/
def wWord (t : Nat) : List Nat :=
  if t = 0 then [6,2,3,4,5,0,1] else wWordPos t

/-- Length-gap formula for every nonnegative level, in the recursive word encoding. -/
theorem length_gap_word_all (t : Nat) :
    invCount (wWord t) - invCount (xWord t) = 7 + 4*t := by
  cases t with
  | zero =>
    decide
  | succ s =>
    exact length_gap_word_succ s

/-- The length gap is odd at every level. -/
theorem length_gap_word_odd_all (t : Nat) :
    (invCount (wWord t) - invCount (xWord t)) % 2 = 1 := by
  rw [length_gap_word_all]
  omega

/-- The genus arithmetic once the length gap `7+4t` and cycle count `t+2` are available. -/
theorem genus_zero_of_length_and_cycle_count (t c : Nat) (hc : c = t + 2) :
    genusG (size t) (7 + 4*t) c = 0 := by
  subst c
  unfold genusG size
  omega

/-- Size of the displayed chain at positive level, as a list-length calculation. -/
theorem displayedTranspositions_length_pos (t : Nat) (ht : t ≠ 0) :
    (displayedTranspositions t).length = 7 + 4*t := by
  simp [displayedTranspositions, ht, intervalMap]
  omega

/-- Size of the displayed chain at every level. -/
theorem displayedTranspositions_length_all (t : Nat) :
    (displayedTranspositions t).length = 7 + 4*t := by
  by_cases ht : t = 0
  · subst t
    decide
  · exact displayedTranspositions_length_pos t ht

#print axioms length_gap_word_all
#print axioms length_gap_word_odd_all
#print axioms genus_zero_of_length_and_cycle_count
#print axioms displayedTranspositions_length_all

end KLGenusZeroFamily
