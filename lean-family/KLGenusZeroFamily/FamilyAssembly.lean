import Mathlib.Tactic
import KLGenusZeroFamily.Covers
import KLGenusZeroFamily.Connectivity
import KLGenusZeroFamily.Uncompressibility
import KLGenusZeroFamily.Permutations
import KLGenusZeroFamily.Cycles

/-!
# Packaging of the family hypotheses

The hard chain-specific input is isolated in this module.  Once the displayed
chain is proved to consist of covers and to end at `wFun t`, every other
universal hypothesis is already available and is packaged here in exactly the
shape used by the finite kernel checks.
-/

namespace KLGenusZeroFamily

/-- All PatternMiner `conj:kl-genus-zero` structural hypotheses for level `t`,
conditionally on the two remaining chain-specific facts. -/
theorem family_hypotheses_of_chain_correctness (t : Nat)
    (hcov : ChainCovers t (xFun t) (displayedTranspositions t))
    (hend : displayedChainEnd t = wFun t) :
    IsPermutationAt t (xFun t) ∧
    IsPermutationAt t (wFun t) ∧
    BruhatLeAt t (xFun t) (wFun t) ∧
    intervalLengthDiff t (xFun t) (wFun t) = 7 + 4*t ∧
    oddLengthDiff t (xFun t) (wFun t) ∧
    cycleCount t (familyRelative t) = t + 2 ∧
    UncompressibleAt t (xFun t) (wFun t) ∧
    IsSaturatedChainToAt t (wFun t) (xFun t) (displayedTranspositions t) ∧
    (∀ i : Pos t, ((displayedChainEnd t) i).val = ((wFun t) i).val) ∧
    TranspositionGraphConnectedAt t (displayedTranspositions t) ∧
    genusG (size t) (intervalLengthDiff t (xFun t) (wFun t))
      (cycleCount t (familyRelative t)) = 0 := by
  have hend_apply : applyTranspositions t (xFun t) (displayedTranspositions t) = wFun t :=
    hend
  have hbruhat : BruhatLeAt t (xFun t) (wFun t) :=
    bruhatLe_of_chainCovers t (xFun t) (wFun t) (displayedTranspositions t) hcov hend_apply
  have hsat : IsSaturatedChainToAt t (wFun t) (xFun t) (displayedTranspositions t) :=
    isSaturatedChainToAt_of_chainCovers t (xFun t) (wFun t)
      (displayedTranspositions t) hcov hend_apply
  refine ⟨x_isPermutation_all t, w_isPermutation_all t, hbruhat,
    intervalLengthDiff_family_all t, oddLengthDiff_family_all t,
    cycleCount_familyRelative_all t, uncompressible_all t, hsat, ?_,
    transpositionGraphConnected_displayed_all t, genus_zero_family_all t⟩
  intro i
  rw [hend]

#print axioms family_hypotheses_of_chain_correctness

end KLGenusZeroFamily
