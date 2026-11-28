import Mathlib.Tactic
import KLGenusZeroFamily.Uncompressibility

/-!
# Universal permutation property of the family endpoints

The proofs use the piecewise block formulas.  Away from the lower endpoint's
fixed suffix, `split_ifs` and `omega` handle the arithmetic.  In the eight-entry
suffix, the bounded suffix offsets are enumerated explicitly.
-/

namespace KLGenusZeroFamily

/-- Injectivity of the lower endpoint away from its fixed suffix. -/
theorem xNatEntry_injective_nonsuffix (t i j : Nat) (ht : t ≠ 0)
    (hi : i < size t) (hj : j < size t)
    (his : i < 3*t - 1) (hjs : j < 3*t - 1)
    (h : xNatEntry t i = xNatEntry t j) : i = j := by
  unfold size at hi hj
  simp only [xNatEntry, ht, ↓reduceIte] at h
  split_ifs at h <;> omega

/-- No suffix value agrees with a non-suffix value of the lower endpoint. -/
theorem xNatEntry_injective_cross (t i j : Nat) (ht : t ≠ 0)
    (hi : i < size t) (hj : j < size t)
    (his : ¬ i < 3*t - 1) (hjs : j < 3*t - 1)
    (h : xNatEntry t i = xNatEntry t j) : i = j := by
  unfold size at hi hj
  have htpos : 1 ≤ t := Nat.pos_of_ne_zero ht
  have hi1 : ¬ i < t := by omega
  have hi2 : ¬ i < 2*t - 1 := by omega
  have hi3 : ¬ i = 2*t - 1 := by omega
  have hx := xNatEntry_eq_suffix ht hi1 hi2 hi3 his
  rw [hx] at h
  let k := i - (3*t - 1)
  have hk : k < 8 := by dsimp [k]; omega
  have hpk : i = (3*t - 1) + k := by dsimp [k]; omega
  interval_cases k <;>
    rw [hpk] at h <;>
    simp [nthD] at h <;>
    simp only [xNatEntry, ht, ↓reduceIte] at h <;>
    split_ifs at h <;> omega

/-- Injectivity inside the fixed eight-entry suffix. -/
theorem xNatEntry_injective_suffix (t i j : Nat) (ht : t ≠ 0)
    (hi : i < size t) (hj : j < size t)
    (his : ¬ i < 3*t - 1) (hjs : ¬ j < 3*t - 1)
    (h : xNatEntry t i = xNatEntry t j) : i = j := by
  unfold size at hi hj
  have htpos : 1 ≤ t := Nat.pos_of_ne_zero ht
  have hi1 : ¬ i < t := by omega
  have hi2 : ¬ i < 2*t - 1 := by omega
  have hi3 : ¬ i = 2*t - 1 := by omega
  have hj1 : ¬ j < t := by omega
  have hj2 : ¬ j < 2*t - 1 := by omega
  have hj3 : ¬ j = 2*t - 1 := by omega
  have hxi := xNatEntry_eq_suffix ht hi1 hi2 hi3 his
  have hxj := xNatEntry_eq_suffix ht hj1 hj2 hj3 hjs
  rw [hxi, hxj] at h
  let ki := i - (3*t - 1)
  let kj := j - (3*t - 1)
  have hki : ki < 8 := by dsimp [ki]; omega
  have hkj : kj < 8 := by dsimp [kj]; omega
  have hpki : i = (3*t - 1) + ki := by dsimp [ki]; omega
  have hpkj : j = (3*t - 1) + kj := by dsimp [kj]; omega
  interval_cases ki <;>
    interval_cases kj <;>
    rw [hpki, hpkj] at h <;>
    simp [nthD] at h <;>
    omega

/-- Injectivity of the lower endpoint entries at positive level. -/
theorem xNatEntry_injective_positive (t i j : Nat) (ht : t ≠ 0)
    (hi : i < size t) (hj : j < size t)
    (h : xNatEntry t i = xNatEntry t j) : i = j := by
  by_cases his : i < 3*t - 1
  · by_cases hjs : j < 3*t - 1
    · exact xNatEntry_injective_nonsuffix t i j ht hi hj his hjs h
    · have hjpos : j = i :=
        xNatEntry_injective_cross t j i ht hj hi hjs his h.symm
      exact hjpos.symm
  · by_cases hjs : j < 3*t - 1
    · exact xNatEntry_injective_cross t i j ht hi hj his hjs h
    · exact xNatEntry_injective_suffix t i j ht hi hj his hjs h

/-- Injectivity of the upper endpoint entries at positive level. -/
theorem wNatEntry_injective_positive (t i j : Nat) (ht : t ≠ 0)
    (hi : i < size t) (hj : j < size t)
    (h : wNatEntry t i = wNatEntry t j) : i = j := by
  unfold size at hi hj
  simp only [wNatEntry, ht, ↓reduceIte] at h
  split_ifs at h <;> omega

/-- The lower endpoint is a permutation at every level. -/
theorem x_isPermutation_all (t : Nat) :
    IsPermutationAt t (xFun t) := by
  intro i j h
  cases t with
  | zero =>
    fin_cases i <;> fin_cases j <;> simp [xFun, xNatEntry, nthD] at h ⊢
  | succ s =>
    exact xNatEntry_injective_positive (s+1) i.val j.val (by omega) i.isLt j.isLt h

/-- The upper endpoint is a permutation at every level. -/
theorem w_isPermutation_all (t : Nat) :
    IsPermutationAt t (wFun t) := by
  intro i j h
  cases t with
  | zero =>
    fin_cases i <;> fin_cases j <;> simp [wFun, wNatEntry, nthD] at h ⊢
  | succ s =>
    exact wNatEntry_injective_positive (s+1) i.val j.val (by omega) i.isLt j.isLt h

#print axioms x_isPermutation_all
#print axioms w_isPermutation_all

end KLGenusZeroFamily
