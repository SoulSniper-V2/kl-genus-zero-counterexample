import Mathlib.Tactic
import KLGenusZeroFamily.Universal

/-!
# Bridge between recursive word inversion counts and finite-position inversion length

The position encoding in `Basic.lean` counts inversion pairs by nested folds over
`List.finRange`.  The symbolic calculation in `Inversions.lean` uses the ordinary
recursive inversion count of a list.  This module identifies the two counts and
then identifies the one-line words of `xFun` and `wFun` with `xWord` and `wWord`.
-/

namespace KLGenusZeroFamily

/-- Natural-valued analogue of the nested finite-position inversion count. -/
def inversionLengthNat (n : Nat) (f : Fin n → Nat) : Nat :=
  (List.finRange n).foldl (fun acc i =>
    acc + (List.finRange n).foldl (fun acc2 j =>
      if i.val < j.val && f j < f i then acc2 + 1 else acc2) 0) 0

theorem inversionLength_eq_inversionLengthNat (t : Nat) (p : PermutationData t) :
    inversionLength t p = inversionLengthNat (size t) (fun i => (p i).val) := by
  rfl

theorem foldl_add_eq_add_sum (l : List α) (f : α → Nat) (a : Nat) :
    l.foldl (fun acc x => acc + f x) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp [ih]
    omega

/-- One row of the nested inversion count, for natural-valued one-line data. -/
def inversionRowNat (n : Nat) (f : Fin n → Nat) (i : Fin n) : Nat :=
  (List.finRange n).foldl (fun acc2 j =>
    if i.val < j.val && f j < f i then acc2 + 1 else acc2) 0

theorem foldl_count_if_eq_add_sum (l : List α) (c : α → Prop) [∀ x, Decidable (c x)]
    (a : Nat) :
    l.foldl (fun acc x => if c x then acc + 1 else acc) a =
      a + (l.map (fun x => if c x then 1 else 0)).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : c x
    · simp [hx, ih]
      omega
    · simp [hx, ih]

theorem inversionRowNat_eq_sum (n : Nat) (f : Fin n → Nat) (i : Fin n) :
    inversionRowNat n f i =
      ((List.finRange n).map (fun j =>
        if i.val < j.val && f j < f i then 1 else 0)).sum := by
  unfold inversionRowNat
  rw [foldl_count_if_eq_add_sum]
  simp

theorem inversionLengthNat_eq_sum_rows (n : Nat) (f : Fin n → Nat) :
    inversionLengthNat n f =
      ((List.finRange n).map (fun i => inversionRowNat n f i)).sum := by
  unfold inversionLengthNat
  rw [foldl_add_eq_add_sum]
  simp [inversionRowNat]


theorem countLess_eq_sum (ys : List Nat) (a : Nat) :
    countLess ys a = (ys.map (fun b => if b < a then 1 else 0)).sum := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases hy : y < a
    · simp [countLess, hy, ih]
    · simp [countLess, hy, ih]

/-- Values after the first position. -/
abbrev tailValues (n : Nat) (f : Fin (n+1) → Nat) : List Nat :=
  (List.finRange n).map (fun j => f (Fin.succ j))

theorem inversionRowNat_zero_succ (n : Nat) (f : Fin (n+1) → Nat) :
    inversionRowNat (n+1) f 0 = countLess (tailValues n f) (f 0) := by
  rw [inversionRowNat_eq_sum, countLess_eq_sum]
  rw [List.finRange_succ]
  simp only [List.map_cons, List.sum_cons, List.map_map]
  simp
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  simp [Fin.succ_pos]

theorem inversionRowNat_succ_succ (n : Nat) (f : Fin (n+1) → Nat) (i : Fin n) :
    inversionRowNat (n+1) f (Fin.succ i) =
      inversionRowNat n (fun j => f (Fin.succ j)) i := by
  rw [inversionRowNat_eq_sum, inversionRowNat_eq_sum]
  rw [List.finRange_succ]
  simp only [List.map_cons, List.sum_cons, List.map_map]
  simp
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  simp

theorem inversionLengthNat_succ (n : Nat) (f : Fin (n+1) → Nat) :
    inversionLengthNat (n+1) f =
      countLess (tailValues n f) (f 0) +
        inversionLengthNat n (fun j => f (Fin.succ j)) := by
  rw [inversionLengthNat_eq_sum_rows, inversionLengthNat_eq_sum_rows]
  rw [List.finRange_succ]
  simp only [List.map_cons, List.sum_cons, List.map_map, inversionRowNat_zero_succ]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  exact inversionRowNat_succ_succ n f i

theorem inversionLengthNat_eq_invCount_map (n : Nat) (f : Fin n → Nat) :
    inversionLengthNat n f = invCount ((List.finRange n).map f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [inversionLengthNat_succ]
    rw [List.finRange_succ]
    simp [invCount, ih, tailValues, Function.comp_def]


theorem getElem?_upFrom (s n k : Nat) :
    (upFrom s n)[k]? = if k < n then some (s + k) else none := by
  induction n generalizing s k with
  | zero => simp [upFrom]
  | succ n ih =>
    cases k with
    | zero => simp [upFrom]
    | succ k =>
      simp [upFrom, ih]
      by_cases hk : k < n
      · simp [hk]
        omega
      · simp [hk]

theorem getElem?_downFrom (s n k : Nat) :
    (downFrom s n)[k]? = if k < n then some (s - k) else none := by
  induction n generalizing s k with
  | zero => simp [downFrom]
  | succ n ih =>
    cases k with
    | zero => simp [downFrom]
    | succ k =>
      simp [downFrom, ih]
      by_cases hk : k < n
      · simp [hk]
        omega
      · simp [hk]

theorem xWordPos_length (T : Nat) (hT : 1 ≤ T) : (xWordPos T).length = size T := by
  simp [xWordPos, xA, xB, xD, xS, upFrom_length, downFrom_length, size]
  omega



theorem getElem?_append_right_of_length {α : Type*} (l₁ l₂ : List α) (i n : Nat)
    (hl : l₁.length = n) (hi : n ≤ i) :
    (l₁ ++ l₂)[i]? = l₂[i - n]? := by
  rw [← hl] at hi
  rw [List.getElem?_append_right hi, hl]

theorem getElem?_eq_some_nthD (l : List Nat) (k d : Nat) (hk : k < l.length) :
    l[k]? = some (nthD l k d) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [List.getElem?_cons_succ]
      exact ih k (by simpa using hk)

theorem xWordPos_getElem? (T i : Nat) (hT : 1 ≤ T) :
    (xWordPos T)[i]? = if hi : i < size T then some (xNatEntry T i) else none := by
  have hT0 : T ≠ 0 := by omega
  have hLA : (xA T).length = T := by simp [xA, downFrom_length]
  have hLB : (xB T).length = T - 1 := by simp [xB, upFrom_length]
  have hLD : (xD T).length = T - 1 := by simp [xD, downFrom_length]
  by_cases h1 : i < T
  · have hi : i < size T := by unfold size; omega
    calc (xWordPos T)[i]? = (xA T)[i]? := by
          unfold xWordPos
          exact List.getElem?_append_left (by simpa [hLA] using h1)
      _ = some (T + 3 - i) := by
          unfold xA
          rw [getElem?_downFrom]
          simp [h1]
      _ = if hi : i < size T then some (xNatEntry T i) else none := by
          simp [hi, xNatEntry, hT0, h1]
  · by_cases h2 : i < 2*T - 1
    · have hi : i < size T := by unfold size; omega
      have hidx : i - T < T - 1 := by omega
      calc (xWordPos T)[i]? = (xB T ++ ([2] ++ (xD T ++ xS T)))[i - T]? := by
            unfold xWordPos
            exact getElem?_append_right_of_length _ _ _ _ hLA (show T ≤ i by omega)
        _ = (xB T)[i - T]? := by
            exact List.getElem?_append_left (by simpa [hLB] using hidx)
        _ = some (2*T + 7 + (i - T)) := by
            unfold xB
            rw [getElem?_upFrom]
            simp [hidx]
        _ = if hi : i < size T then some (xNatEntry T i) else none := by
            simp [hi, xNatEntry, hT0, h1, h2]
            omega
    · by_cases h3 : i = 2*T - 1
      · subst i
        have hi : 2*T - 1 < size T := by unfold size; omega
        have hge : T ≤ 2*T - 1 := by omega
        have hnot : ¬ 2*T - 1 - T < T - 1 := by omega
        have hzero : 2*T - 1 - T - (T - 1) = 0 := by omega
        calc (xWordPos T)[2*T - 1]? =
              (xB T ++ ([2] ++ (xD T ++ xS T)))[2*T - 1 - T]? := by
                unfold xWordPos
                exact getElem?_append_right_of_length _ _ _ _ hLA hge
          _ = ([2] ++ (xD T ++ xS T))[2*T - 1 - T - (T - 1)]? := by
            exact getElem?_append_right_of_length _ _ _ _ hLB (by omega : T - 1 ≤ 2*T - 1 - T)
          _ = some 2 := by
            simp [hzero]
          _ = if hi : 2*T - 1 < size T then some (xNatEntry T (2*T - 1)) else none := by
            simp [hi, xNatEntry, hT0, h1]
      · by_cases h4 : i < 3*T - 1
        · have hi : i < size T := by unfold size; omega
          have hidx : i - (2*T) < T - 1 := by omega
          have hge1 : T ≤ i := by omega
          have hge2 : T - 1 ≤ i - T := by omega
          have hnotcons : i - T - (T - 1) ≠ 0 := by omega
          have hshift : i - T - (T - 1) - 1 = i - 2*T := by omega
          calc (xWordPos T)[i]? =
                (xB T ++ ([2] ++ (xD T ++ xS T)))[i - T]? := by
                  unfold xWordPos
                  exact getElem?_append_right_of_length _ _ _ _ hLA hge1
            _ = ([2] ++ (xD T ++ xS T))[i - T - (T - 1)]? := by
              exact getElem?_append_right_of_length _ _ _ _ hLB hge2
            _ = (xD T ++ xS T)[i - 2*T]? := by
              simp only [List.cons_append, List.nil_append]
              rw [List.getElem?_cons]
              simp [hnotcons, hshift]
            _ = (xD T)[i - 2*T]? := by
              exact List.getElem?_append_left (by simpa [hLD] using hidx)
            _ = some (2*T + 6 - (i - 2*T)) := by
              unfold xD
              rw [getElem?_downFrom]
              simp [hidx]
            _ = if hi : i < size T then some (xNatEntry T i) else none := by
              simp [hi, xNatEntry, hT0, h1, h2, h3, h4]
              omega
        · by_cases hi : i < size T
          · have hidx : i - (3*T - 1) < 8 := by unfold size at hi; omega
            have hge1 : T ≤ i := by omega
            have hge2 : T - 1 ≤ i - T := by omega
            have hnotcons : i - T - (T - 1) ≠ 0 := by omega
            have hshift : i - T - (T - 1) - 1 = i - 2*T := by omega
            have hgeD : T - 1 ≤ i - 2*T := by omega
            have hsub : i - 2*T - (T - 1) = i - (3*T - 1) := by omega
            calc (xWordPos T)[i]? =
                  (xB T ++ ([2] ++ (xD T ++ xS T)))[i - T]? := by
                    unfold xWordPos
                    exact getElem?_append_right_of_length _ _ _ _ hLA hge1
              _ = ([2] ++ (xD T ++ xS T))[i - T - (T - 1)]? := by
                exact getElem?_append_right_of_length _ _ _ _ hLB hge2
              _ = (xD T ++ xS T)[i - 2*T]? := by
                simp only [List.cons_append, List.nil_append]
                rw [List.getElem?_cons]
                simp [hnotcons, hshift]
              _ = (xS T)[i - (3*T - 1)]? := by
                rw [getElem?_append_right_of_length _ _ _ _ hLD hgeD]
                congr 1
              _ = some (nthD [1,0,3*T+6,T+6,T+5,T+4,3,T+7] (i - (3*T - 1)) 0) := by
                unfold xS
                exact getElem?_eq_some_nthD _ _ _ (by simp; omega)
              _ = if hi : i < size T then some (xNatEntry T i) else none := by
                simp [hi, xNatEntry, hT0, h1, h2, h3, h4]
          · have hle : size T ≤ i := by omega
            calc (xWordPos T)[i]? = none := by
                  exact List.getElem?_eq_none (by simpa [xWordPos_length T hT] using hle)
              _ = if hi : i < size T then some (xNatEntry T i) else none := by
                  simp [hi]

theorem wWordPos_length (T : Nat) (hT : 1 ≤ T) : (wWordPos T).length = size T := by
  simp [wWordPos, wF, wG, wH, upFrom_length, size]
  omega


theorem wH_getElem? (k : Nat) (hk : k < 4) :
    (wH)[k]? = some k := by
  unfold wH
  interval_cases k <;> rfl

theorem wWordPos_getElem? (T i : Nat) (hT : 1 ≤ T) :
    (wWordPos T)[i]? = if hi : i < size T then some (wNatEntry T i) else none := by
  have hT0 : T ≠ 0 := by omega
  have hLF : (wF T).length = 2*T - 1 := by simp [wF, upFrom_length]
  have hLG : (wG T).length = T + 4 := by simp [wG, upFrom_length]
  by_cases h1 : i < 2*T - 1
  · have hi : i < size T := by unfold size; omega
    calc (wWordPos T)[i]? = (wF T)[i]? := by
          unfold wWordPos
          exact List.getElem?_append_left (by simpa [hLF] using h1)
      _ = some (T + 8 + i) := by
          unfold wF
          rw [getElem?_upFrom]
          simp [h1]
      _ = if hi : i < size T then some (wNatEntry T i) else none := by
          simp [hi, wNatEntry, hT0, h1]
          omega
  · by_cases h2 : i < 3*T + 3
    · have hi : i < size T := by unfold size; omega
      have hge : 2*T - 1 ≤ i := by omega
      have hidx : i - (2*T - 1) < T + 4 := by omega
      calc (wWordPos T)[i]? = (wG T ++ wH)[i - (2*T - 1)]? := by
            unfold wWordPos
            exact getElem?_append_right_of_length _ _ _ _ hLF hge
        _ = (wG T)[i - (2*T - 1)]? := by
            exact List.getElem?_append_left (by simpa [hLG] using hidx)
        _ = some (4 + (i - (2*T - 1))) := by
            unfold wG
            rw [getElem?_upFrom]
            simp [hidx]
        _ = if hi : i < size T then some (wNatEntry T i) else none := by
            simp [hi, wNatEntry, hT0, h1, h2]
            omega
    · by_cases hi : i < size T
      · have hge : 2*T - 1 ≤ i := by omega
        have hgeG : T + 4 ≤ i - (2*T - 1) := by omega
        have hidx : i - (3*T + 3) < 4 := by unfold size at hi; omega
        have hsub : i - (2*T - 1) - (T + 4) = i - (3*T + 3) := by omega
        calc (wWordPos T)[i]? = (wG T ++ wH)[i - (2*T - 1)]? := by
              unfold wWordPos
              exact getElem?_append_right_of_length _ _ _ _ hLF hge
          _ = wH[i - (3*T + 3)]? := by
              rw [getElem?_append_right_of_length _ _ _ _ hLG hgeG]
              congr 1
          _ = some (i - (3*T + 3)) := by
              exact wH_getElem? _ hidx
          _ = if hi : i < size T then some (wNatEntry T i) else none := by
              simp [hi, wNatEntry, hT0, h1, h2]
      · have hle : size T ≤ i := by omega
        calc (wWordPos T)[i]? = none := by
              exact List.getElem?_eq_none (by simpa [wWordPos_length T hT] using hle)
          _ = if hi : i < size T then some (wNatEntry T i) else none := by
              simp [hi]


theorem positions_map_getElem? (t : Nat) (p : PermutationData t) (i : Nat) :
    ((positions t).map (fun j => (p j).val))[i]? =
      if h : i < size t then some ((p ⟨i, h⟩).val) else none := by
  simp [positions, List.finRange]

theorem xWord_eq_positions_map (t : Nat) :
    xWord t = (positions t).map (fun i => ((xFun t) i).val) := by
  by_cases ht : t = 0
  · subst t
    decide
  · have htpos : 1 ≤ t := Nat.pos_of_ne_zero ht
    apply List.ext_getElem?
    intro i
    have hxw : xWord t = xWordPos t := by simp [xWord, ht]
    rw [hxw, xWordPos_getElem? t i htpos]
    rw [positions_map_getElem?]
    rfl

theorem wWord_eq_positions_map (t : Nat) :
    wWord t = (positions t).map (fun i => ((wFun t) i).val) := by
  by_cases ht : t = 0
  · subst t
    decide
  · have htpos : 1 ≤ t := Nat.pos_of_ne_zero ht
    apply List.ext_getElem?
    intro i
    have hww : wWord t = wWordPos t := by simp [wWord, ht]
    rw [hww, wWordPos_getElem? t i htpos]
    rw [positions_map_getElem?]
    rfl

theorem inversionLength_eq_invCount_positionsMap (t : Nat) (p : PermutationData t) :
    inversionLength t p = invCount ((positions t).map (fun i => (p i).val)) := by
  rw [inversionLength_eq_inversionLengthNat, inversionLengthNat_eq_invCount_map]
  rfl

theorem inversionLength_x_eq_invCount_xWord (t : Nat) :
    inversionLength t (xFun t) = invCount (xWord t) := by
  rw [inversionLength_eq_invCount_positionsMap, ← xWord_eq_positions_map]

theorem inversionLength_w_eq_invCount_wWord (t : Nat) :
    inversionLength t (wFun t) = invCount (wWord t) := by
  rw [inversionLength_eq_invCount_positionsMap, ← wWord_eq_positions_map]

/-- The universal length gap in the original finite-position encoding. -/
theorem intervalLengthDiff_family_all (t : Nat) :
    intervalLengthDiff t (xFun t) (wFun t) = 7 + 4*t := by
  unfold intervalLengthDiff
  rw [inversionLength_x_eq_invCount_xWord, inversionLength_w_eq_invCount_wWord]
  exact length_gap_word_all t

/-- The finite-position interval length difference is odd at every level. -/
theorem oddLengthDiff_family_all (t : Nat) :
    oddLengthDiff t (xFun t) (wFun t) := by
  unfold oddLengthDiff
  rw [intervalLengthDiff_family_all]
  omega

#print axioms inversionLengthNat_eq_invCount_map
#print axioms xWord_eq_positions_map
#print axioms wWord_eq_positions_map
#print axioms intervalLengthDiff_family_all
#print axioms oddLengthDiff_family_all

end KLGenusZeroFamily
