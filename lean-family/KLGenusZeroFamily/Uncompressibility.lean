import Mathlib.Tactic
import KLGenusZeroFamily.Basic

/-!
# Universal uncompressibility of the family endpoints

The endpoints have no agreement in any coordinate.  Hence the premise of the
uncompressibility implication is impossible at every level.
-/

namespace KLGenusZeroFamily

/-- Direct suffix-branch expansion of the lower endpoint. -/
theorem xNatEntry_eq_suffix {t pos : Nat} (ht : t ≠ 0)
    (h1 : ¬ pos < t) (h2 : ¬ pos < 2*t - 1) (h3 : ¬ pos = 2*t - 1)
    (h4 : ¬ pos < 3*t - 1) :
    xNatEntry t pos =
      nthD [1,0,3*t+6,t+6,t+5,t+4,3,t+7] (pos - (3*t - 1)) 0 := by
  simp [xNatEntry, ht, h1, h2, h3, h4]

/-- Coordinatewise endpoint inequality outside the fixed suffix. -/
theorem xNatEntry_ne_wNatEntry_nonsuffix (t pos : Nat) (ht : t ≠ 0)
    (hpos : pos < size t) (hs : pos < 3*t - 1) :
    xNatEntry t pos ≠ wNatEntry t pos := by
  unfold size at hpos
  simp only [xNatEntry, wNatEntry, ht, ↓reduceIte]
  split_ifs <;> omega

/-- Coordinatewise endpoint inequality in the fixed eight-entry suffix. -/
theorem xNatEntry_ne_wNatEntry_suffix (t pos : Nat) (ht : t ≠ 0)
    (hpos : pos < size t) (hs : ¬ pos < 3*t - 1) :
    xNatEntry t pos ≠ wNatEntry t pos := by
  unfold size at hpos
  have htpos : 1 ≤ t := Nat.pos_of_ne_zero ht
  have h1 : ¬ pos < t := by omega
  have h2 : ¬ pos < 2*t - 1 := by omega
  have h3 : ¬ pos = 2*t - 1 := by omega
  have hx := xNatEntry_eq_suffix ht h1 h2 h3 hs
  let k := pos - (3*t - 1)
  have hk : k < 8 := by
    dsimp [k]
    omega
  have hpk : pos = (3*t - 1) + k := by
    dsimp [k]
    omega
  rw [hx]
  have hsub : (3*t - 1) + k - (3*t - 1) = k := by omega
  interval_cases k
  all_goals
    subst pos
    rw [hsub]
    simp [wNatEntry, ht, nthD]
    split_ifs <;> omega

/-- At positive level, the endpoints never agree in a coordinate. -/
theorem xNatEntry_ne_wNatEntry_positive (t pos : Nat) (ht : t ≠ 0)
    (hpos : pos < size t) :
    xNatEntry t pos ≠ wNatEntry t pos := by
  by_cases hs : pos < 3*t - 1
  · exact xNatEntry_ne_wNatEntry_nonsuffix t pos ht hpos hs
  · exact xNatEntry_ne_wNatEntry_suffix t pos ht hpos hs

/-- At every level, the endpoints never agree in a coordinate. -/
theorem x_ne_w_entry_all (t : Nat) (i : Pos t) :
    (xFun t i).val ≠ (wFun t i).val := by
  cases t with
  | zero =>
    fin_cases i <;> decide
  | succ s =>
    exact xNatEntry_ne_wNatEntry_positive (s+1) i.val (by omega) i.isLt

/-- Universal uncompressibility: since there are no common entries, the implication
required by `UncompressibleAt` holds vacuously at every level. -/
theorem uncompressible_all (t : Nat) :
    UncompressibleAt t (xFun t) (wFun t) := by
  intro i hcommon
  exact False.elim (x_ne_w_entry_all t i hcommon)

#print axioms x_ne_w_entry_all
#print axioms uncompressible_all

end KLGenusZeroFamily
