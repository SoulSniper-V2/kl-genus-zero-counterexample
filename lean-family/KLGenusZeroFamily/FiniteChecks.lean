import KLGenusZeroFamily.Basic

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KLGenusZeroFamily

/-- All finite structural hypotheses at level 0. -/
theorem finite0_family_hypotheses :
    IsPermutationAt 0 (xFun 0) ∧
    IsPermutationAt 0 (wFun 0) ∧
    BruhatLeAt 0 (xFun 0) (wFun 0) ∧
    intervalLengthDiff 0 (xFun 0) (wFun 0) = 7 ∧
    oddLengthDiff 0 (xFun 0) (wFun 0) ∧
    cycleCount 0 (familyRelative 0) = 2 ∧
    UncompressibleAt 0 (xFun 0) (wFun 0) ∧
    IsSaturatedChainToAt 0 (wFun 0) (xFun 0) (displayedTranspositions 0) ∧
    (∀ i : Pos 0, ((displayedChainEnd 0) i).val = ((wFun 0) i).val) ∧
    TranspositionGraphConnectedAt 0 (displayedTranspositions 0) ∧
    genusG (size 0) (intervalLengthDiff 0 (xFun 0) (wFun 0)) (cycleCount 0 (familyRelative 0)) = 0 := by
  decide

#print axioms finite0_family_hypotheses

end KLGenusZeroFamily

namespace KLGenusZeroFamily

/-- All finite structural hypotheses at level 1. -/
theorem finite1_family_hypotheses :
    IsPermutationAt 1 (xFun 1) ∧
    IsPermutationAt 1 (wFun 1) ∧
    BruhatLeAt 1 (xFun 1) (wFun 1) ∧
    intervalLengthDiff 1 (xFun 1) (wFun 1) = 11 ∧
    oddLengthDiff 1 (xFun 1) (wFun 1) ∧
    cycleCount 1 (familyRelative 1) = 3 ∧
    UncompressibleAt 1 (xFun 1) (wFun 1) ∧
    IsSaturatedChainToAt 1 (wFun 1) (xFun 1) (displayedTranspositions 1) ∧
    (∀ i : Pos 1, ((displayedChainEnd 1) i).val = ((wFun 1) i).val) ∧
    TranspositionGraphConnectedAt 1 (displayedTranspositions 1) ∧
    genusG (size 1) (intervalLengthDiff 1 (xFun 1) (wFun 1)) (cycleCount 1 (familyRelative 1)) = 0 := by
  decide

#print axioms finite1_family_hypotheses

end KLGenusZeroFamily

namespace KLGenusZeroFamily

/-- All finite structural hypotheses at level 2. -/
theorem finite2_family_hypotheses :
    IsPermutationAt 2 (xFun 2) ∧
    IsPermutationAt 2 (wFun 2) ∧
    BruhatLeAt 2 (xFun 2) (wFun 2) ∧
    intervalLengthDiff 2 (xFun 2) (wFun 2) = 15 ∧
    oddLengthDiff 2 (xFun 2) (wFun 2) ∧
    cycleCount 2 (familyRelative 2) = 4 ∧
    UncompressibleAt 2 (xFun 2) (wFun 2) ∧
    IsSaturatedChainToAt 2 (wFun 2) (xFun 2) (displayedTranspositions 2) ∧
    (∀ i : Pos 2, ((displayedChainEnd 2) i).val = ((wFun 2) i).val) ∧
    TranspositionGraphConnectedAt 2 (displayedTranspositions 2) ∧
    genusG (size 2) (intervalLengthDiff 2 (xFun 2) (wFun 2)) (cycleCount 2 (familyRelative 2)) = 0 := by
  decide

#print axioms finite2_family_hypotheses

end KLGenusZeroFamily

namespace KLGenusZeroFamily

/-- All finite structural hypotheses at level 3. -/
theorem finite3_family_hypotheses :
    IsPermutationAt 3 (xFun 3) ∧
    IsPermutationAt 3 (wFun 3) ∧
    BruhatLeAt 3 (xFun 3) (wFun 3) ∧
    intervalLengthDiff 3 (xFun 3) (wFun 3) = 19 ∧
    oddLengthDiff 3 (xFun 3) (wFun 3) ∧
    cycleCount 3 (familyRelative 3) = 5 ∧
    UncompressibleAt 3 (xFun 3) (wFun 3) ∧
    IsSaturatedChainToAt 3 (wFun 3) (xFun 3) (displayedTranspositions 3) ∧
    (∀ i : Pos 3, ((displayedChainEnd 3) i).val = ((wFun 3) i).val) ∧
    TranspositionGraphConnectedAt 3 (displayedTranspositions 3) ∧
    genusG (size 3) (intervalLengthDiff 3 (xFun 3) (wFun 3)) (cycleCount 3 (familyRelative 3)) = 0 := by
  decide

#print axioms finite3_family_hypotheses

end KLGenusZeroFamily

namespace KLGenusZeroFamily

/-- All finite structural hypotheses at level 4. -/
theorem finite4_family_hypotheses :
    IsPermutationAt 4 (xFun 4) ∧
    IsPermutationAt 4 (wFun 4) ∧
    BruhatLeAt 4 (xFun 4) (wFun 4) ∧
    intervalLengthDiff 4 (xFun 4) (wFun 4) = 23 ∧
    oddLengthDiff 4 (xFun 4) (wFun 4) ∧
    cycleCount 4 (familyRelative 4) = 6 ∧
    UncompressibleAt 4 (xFun 4) (wFun 4) ∧
    IsSaturatedChainToAt 4 (wFun 4) (xFun 4) (displayedTranspositions 4) ∧
    (∀ i : Pos 4, ((displayedChainEnd 4) i).val = ((wFun 4) i).val) ∧
    TranspositionGraphConnectedAt 4 (displayedTranspositions 4) ∧
    genusG (size 4) (intervalLengthDiff 4 (xFun 4) (wFun 4)) (cycleCount 4 (familyRelative 4)) = 0 := by
  decide

#print axioms finite4_family_hypotheses

end KLGenusZeroFamily

namespace KLGenusZeroFamily

/-- All finite structural hypotheses at level 5. -/
theorem finite5_family_hypotheses :
    IsPermutationAt 5 (xFun 5) ∧
    IsPermutationAt 5 (wFun 5) ∧
    BruhatLeAt 5 (xFun 5) (wFun 5) ∧
    intervalLengthDiff 5 (xFun 5) (wFun 5) = 27 ∧
    oddLengthDiff 5 (xFun 5) (wFun 5) ∧
    cycleCount 5 (familyRelative 5) = 7 ∧
    UncompressibleAt 5 (xFun 5) (wFun 5) ∧
    IsSaturatedChainToAt 5 (wFun 5) (xFun 5) (displayedTranspositions 5) ∧
    (∀ i : Pos 5, ((displayedChainEnd 5) i).val = ((wFun 5) i).val) ∧
    TranspositionGraphConnectedAt 5 (displayedTranspositions 5) ∧
    genusG (size 5) (intervalLengthDiff 5 (xFun 5) (wFun 5)) (cycleCount 5 (familyRelative 5)) = 0 := by
  decide

#print axioms finite5_family_hypotheses

end KLGenusZeroFamily
