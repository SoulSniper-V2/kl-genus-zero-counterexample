import Mathlib.Tactic
import KLGenusZeroFamily.ChainModels2
import KLGenusZeroFamily.FamilyAssembly

/-!
# Assembly of the displayed positive-level chain

This file concatenates the verified phase blocks and identifies their final
state with the displayed target endpoint.
-/

namespace KLGenusZeroFamily

/-- Congruence for a pair of positions, exposed for the finite arithmetic
normalization of the nine suffix edges. -/
theorem posPair_congr {t a b c d : Nat} (hac : a = c) (hbd : b = d) :
    posPair t a b = posPair t c d := by
  rw [hac, hbd]

/-- The symbolic suffix edge list is literally the nine-edge tail displayed in
`Basic.lean`. -/
theorem suffixEdges_eq_displayed_tail (t : Nat) (ht : t ≠ 0) :
    suffixEdges t =
      [posPair t ((3*t+1)-2) (3*t+1), posPair t ((3*t+1)-2) ((3*t+1)+3),
       posPair t ((3*t+1)-1) (3*t+1), posPair t ((3*t+1)-1) ((3*t+1)+2),
       posPair t (3*t+1) ((3*t+1)+1), posPair t ((3*t+1)+1) ((3*t+1)+2),
       posPair t ((3*t+1)+1) ((3*t+1)+3), posPair t ((3*t+1)+1) ((3*t+1)+4),
       posPair t ((3*t+1)+1) ((3*t+1)+5)] := by
  unfold suffixEdges intervalMap
  rw [show List.range 9 = [0,1,2,3,4,5,6,7,8] from rfl]
  simp [suffixEdgeA, suffixEdgeB, suffixAOffset, suffixBOffset]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact posPair_congr rfl (by omega)
  · exact posPair_congr rfl (by omega)
  · exact posPair_congr (by omega) (by omega)
  · exact posPair_congr (by omega) (by omega)
  · exact posPair_congr (by omega) (by omega)
  · exact posPair_congr (by omega) (by omega)
  · exact posPair_congr (by omega) (by omega)
  · exact posPair_congr (by omega) (by omega)
  · exact posPair_congr (by omega) (by omega)

#print axioms suffixEdges_eq_displayed_tail

/-- All positive-level edge blocks, in the displayed order. -/
def positiveEdges (t : Nat) : List (TranspositionAt t) :=
  phase1Edges t ++ (phase2Edges t ++ (phase3Edges t ++ (phase3HMEdge t ++
    (phase4Edges t ++ (phase4RMEdge t ++ suffixEdges t)))))

/-- The positive-level displayed chain is exactly the concatenation of the
verified phase blocks. -/
theorem displayedTranspositions_eq_positiveEdges (t : Nat) (ht : t ≠ 0) :
    displayedTranspositions t = positiveEdges t := by
  simp [displayedTranspositions, ht, positiveEdges, phase1Edges, phase2Edges, phase3Edges,
    phase3HMEdge, phase4Edges, phase4RMEdge, suffixEdges_eq_displayed_tail t ht]
  exact ⟨rfl, rfl⟩

#print axioms displayedTranspositions_eq_positiveEdges

/-- After the nine suffix swaps, the symbolic state agrees pointwise with
`wNatEntry` at every valid position. -/
theorem suffixVal_nine_eq_wNatEntry (t pos : Nat) (ht : t ≠ 0)
    (hpos : pos < size t) :
    suffixVal t 9 pos = wNatEntry t pos := by
  by_cases hpref : pos < 3*t - 1
  · unfold suffixVal wNatEntry
    split_ifs <;> omega
  · let q := pos - (3*t - 1)
    have hq : q < 8 := by
      dsimp [q]
      unfold size at hpos
      omega
    have hpq : pos = 3*t - 1 + q := by
      dsimp [q]
      omega
    rw [hpq]
    have hnotpref : ¬ 3*t - 1 + q < 3*t - 1 := by omega
    have hnotsmall : ¬ 3*t - 1 + q < 2*t - 1 := by omega
    rw [suffixVal_at_offset t 9 q]
    unfold suffixVals wNatEntry
    interval_cases q <;> simp [ht, nthD] <;> (try split_ifs) <;> omega

#print axioms suffixVal_nine_eq_wNatEntry

/-- Finite verification of the seven-step level-zero chain. -/
theorem zero_chain_correctness :
    ChainCovers 0 (xFun 0) (displayedTranspositions 0) ∧
    displayedChainEnd 0 = wFun 0 := by
  constructor
  · repeat' constructor
    all_goals decide
  · decide

#print axioms zero_chain_correctness


/-- Concatenated cover correctness of all positive-level phase blocks. -/
theorem positiveEdges_covers (t : Nat) (ht : t ≠ 0) :
    ChainCovers t (xFun t) (positiveEdges t) := by
  unfold positiveEdges
  rw [chainCovers_append]
  constructor
  · exact (phase1_correct t ht).2
  · rw [chainCovers_append]
    constructor
    · exact (phase2_correct t ht).2
    · rw [chainCovers_append]
      constructor
      · exact (phase3_correct t ht).2
      · rw [chainCovers_append]
        constructor
        · exact (phase3HM_correct t ht).2
        · rw [chainCovers_append]
          constructor
          · exact (phase4_correct t ht).2
          · rw [chainCovers_append]
            constructor
            · exact (phase4RM_correct t ht).2
            · exact (suffix_correct t ht).2

/-- Pointwise final state after all positive-level phase blocks. -/
theorem positiveEdges_end_state (t : Nat) (ht : t ≠ 0) :
    ∀ i : Pos t,
      ((applyTranspositions t (xFun t) (positiveEdges t)) i).val =
        suffixVal t 9 i.val := by
  intro i
  unfold positiveEdges
  repeat rw [applyTranspositions_append]
  exact (suffix_correct t ht).1 i

/-- The two chain-correctness inputs for positive levels. -/
theorem positive_chain_correctness (t : Nat) (ht : t ≠ 0) :
    ChainCovers t (xFun t) (displayedTranspositions t) ∧
    displayedChainEnd t = wFun t := by
  constructor
  · rw [displayedTranspositions_eq_positiveEdges t ht]
    exact positiveEdges_covers t ht
  · apply funext
    intro i
    apply Fin.ext
    have hstate : ((applyTranspositions t (xFun t) (positiveEdges t)) i).val =
        suffixVal t 9 i.val := positiveEdges_end_state t ht i
    have htarget : suffixVal t 9 i.val = wNatEntry t i.val :=
      suffixVal_nine_eq_wNatEntry t i.val ht i.isLt
    change ((applyTranspositions t (xFun t) (displayedTranspositions t)) i).val =
      wNatEntry t i.val
    rw [displayedTranspositions_eq_positiveEdges t ht]
    exact hstate.trans htarget

#print axioms positiveEdges_covers
#print axioms positiveEdges_end_state
#print axioms positive_chain_correctness

/-- Chain correctness at every level. -/
theorem chain_correctness_all (t : Nat) :
    ChainCovers t (xFun t) (displayedTranspositions t) ∧
    displayedChainEnd t = wFun t := by
  by_cases ht : t = 0
  · subst t
    exact zero_chain_correctness
  · exact positive_chain_correctness t ht

#print axioms chain_correctness_all

/-- The unconditional family theorem: all requested family hypotheses hold at
every level. -/
theorem family_hypotheses_all (t : Nat) :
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
  exact family_hypotheses_of_chain_correctness t
    (chain_correctness_all t).1 (chain_correctness_all t).2

#print axioms family_hypotheses_all


end KLGenusZeroFamily
