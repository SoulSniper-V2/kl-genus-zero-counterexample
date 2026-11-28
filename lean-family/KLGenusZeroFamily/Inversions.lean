import Mathlib.Tactic
import KLGenusZeroFamily.Basic

/-!
# Inversion-count calculation for the block family

This module uses a recursive list inversion count.  It counts the same finite
object as the nested pair loop in `Basic.lean`: pairs of positions `i<j` whose
values are in decreasing order.  The block decomposition is what makes the
symbolic calculation practical.
-/

namespace KLGenusZeroFamily

/-- Number of entries of `ys` strictly below `a`. -/
def countLess : List Nat → Nat → Nat
  | [], _ => 0
  | b :: bs, a => (if b < a then 1 else 0) + countLess bs a

/-- Number of inversions of a one-line word. -/
def invCount : List Nat → Nat
  | [] => 0
  | a :: as => countLess as a + invCount as

/-- Inversions with the first element in `xs` and the second in `ys`. -/
def crossCount : List Nat → List Nat → Nat
  | [], _ => 0
  | a :: xs, ys => countLess ys a + crossCount xs ys

/-- Ascending consecutive block `[s,s+1,...,s+n-1]`. -/
def upFrom : Nat → Nat → List Nat
  | _, 0 => []
  | s, n+1 => s :: upFrom (s+1) n

/-- Descending consecutive block `[s,s-1,...,s-n+1]`. -/
def downFrom : Nat → Nat → List Nat
  | _, 0 => []
  | s, n+1 => s :: downFrom (s-1) n

/-- `tri2 n = 0+1+...+(n-1)`. -/
def tri2 : Nat → Nat
  | 0 => 0
  | n+1 => n + tri2 n

theorem countLess_append (xs ys : List Nat) (a : Nat) :
    countLess (xs ++ ys) a = countLess xs a + countLess ys a := by
  induction xs with
  | nil => simp [countLess]
  | cons x xs ih =>
    simp [countLess, ih]
    by_cases hx : x < a <;> simp [hx] <;> omega

theorem invCount_append (xs ys : List Nat) :
    invCount (xs ++ ys) = invCount xs + crossCount xs ys + invCount ys := by
  induction xs with
  | nil => simp [invCount, crossCount]
  | cons x xs ih =>
    simp [invCount, crossCount, countLess_append, ih]
    omega

theorem crossCount_append_right (xs ys zs : List Nat) :
    crossCount xs (ys ++ zs) = crossCount xs ys + crossCount xs zs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [crossCount, countLess_append, ih]
    omega

theorem countLess_eq_zero (ys : List Nat) (a : Nat) (h : ∀ b ∈ ys, ¬ b < a) :
    countLess ys a = 0 := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have hy : ¬ y < a := h y (by simp)
    have ht : ∀ b ∈ ys, ¬ b < a := fun b hb => h b (by simp only [List.mem_cons]; exact Or.inr hb)
    simp [countLess, hy, ih ht]

theorem countLess_eq_length (ys : List Nat) (a : Nat) (h : ∀ b ∈ ys, b < a) :
    countLess ys a = ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have hy : y < a := h y (by simp)
    have ht : ∀ b ∈ ys, b < a := fun b hb => h b (by simp only [List.mem_cons]; exact Or.inr hb)
    simp [countLess, hy, ih ht]
    omega

theorem crossCount_eq_zero (xs ys : List Nat)
    (h : ∀ a ∈ xs, ∀ b ∈ ys, ¬ b < a) : crossCount xs ys = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha : countLess ys a = 0 := countLess_eq_zero ys a (fun b hb => h a (by simp) b hb)
    have ht : crossCount xs ys = 0 := ih (fun a ha b hb => h a (by simp only [List.mem_cons]; exact Or.inr ha) b hb)
    simp [crossCount, ha, ht]

theorem crossCount_eq_product (xs ys : List Nat)
    (h : ∀ a ∈ xs, ∀ b ∈ ys, b < a) : crossCount xs ys = xs.length * ys.length := by
  induction xs with
  | nil => simp [crossCount]
  | cons a xs ih =>
    have ha : countLess ys a = ys.length := countLess_eq_length ys a (fun b hb => h a (by simp) b hb)
    have ht : crossCount xs ys = xs.length * ys.length := ih (fun a ha b hb => h a (by simp only [List.mem_cons]; exact Or.inr ha) b hb)
    simp [crossCount, ha, ht, Nat.add_mul]
    omega

theorem crossCount_eq_const_mul (xs ys : List Nat) (k : Nat)
    (h : ∀ a ∈ xs, countLess ys a = k) : crossCount xs ys = xs.length * k := by
  induction xs with
  | nil => simp [crossCount]
  | cons a xs ih =>
    have ha : countLess ys a = k := h a (by simp)
    have ht : crossCount xs ys = xs.length * k :=
      ih (fun a ha' => h a (by simp only [List.mem_cons]; exact Or.inr ha'))
    simp [crossCount, ha, ht, Nat.add_mul]
    omega

theorem upFrom_length (s n : Nat) : (upFrom s n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [upFrom, ih]

theorem downFrom_length (s n : Nat) : (downFrom s n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [downFrom, ih]

theorem mem_upFrom (a s n : Nat) :
    a ∈ upFrom s n ↔ s ≤ a ∧ a < s + n := by
  induction n generalizing s with
  | zero => simp [upFrom]
  | succ n ih =>
    simp [upFrom, ih]
    constructor
    · intro h
      cases h with
      | inl h =>
        subst a
        omega
      | inr h =>
        omega
    · intro h
      by_cases has : a = s
      · exact Or.inl has
      · exact Or.inr (by omega)

theorem mem_downFrom (a s n : Nat) (hn : n ≤ s+1) :
    a ∈ downFrom s n ↔ a ≤ s ∧ s < a + n := by
  induction n generalizing s with
  | zero => simp [downFrom]
  | succ n ih =>
    have hn' : n ≤ (s-1)+1 := by omega
    simp [downFrom, ih (s-1) hn']
    constructor
    · intro h
      cases h with
      | inl h =>
        subst a
        omega
      | inr h =>
        omega
    · intro h
      by_cases has : a = s
      · exact Or.inl has
      · exact Or.inr (by omega)

theorem invCount_upFrom (s n : Nat) : invCount (upFrom s n) = 0 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have hc : countLess (upFrom (s+1) n) s = 0 := by
      apply countLess_eq_zero
      intro b hb
      have hb' := (mem_upFrom b (s+1) n).mp hb
      omega
    simp [invCount, upFrom, hc, ih]

theorem invCount_downFrom (s n : Nat) (hs : n ≤ s) :
    invCount (downFrom s n) = tri2 n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have hs' : n ≤ s - 1 := by omega
    have hc : countLess (downFrom (s-1) n) s = n := by
      calc countLess (downFrom (s-1) n) s
          = (downFrom (s-1) n).length := by
            apply countLess_eq_length
            intro b hb
            have hb' := (mem_downFrom b (s-1) n (by omega)).mp hb
            omega
        _ = n := downFrom_length (s-1) n
    simp [invCount, downFrom, hc, ih (s-1) hs', tri2]

theorem tri2_spec_add (n : Nat) : 2 * tri2 n + n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [tri2]
    nlinarith

/-- First lower block `[T+3 down to 4]`. -/
def xA (T : Nat) := downFrom (T+3) T
/-- Second lower block `[2T+7 up to 3T+5]`. -/
def xB (T : Nat) := upFrom (2*T+7) (T-1)
/-- Third lower block `[2T+6 down to T+8]`. -/
def xD (T : Nat) := downFrom (2*T+6) (T-1)
/-- Fixed eight-entry lower suffix. -/
def xS (T : Nat) : List Nat := [1,0,3*T+6,T+6,T+5,T+4,3,T+7]

/-- The lower one-line word at positive level `T≥1`. -/
def xWordPos (T : Nat) : List Nat :=
  xA T ++ (xB T ++ ([2] ++ (xD T ++ xS T)))

/-- First upper block `[T+8 up to 3T+6]`. -/
def wF (T : Nat) := upFrom (T+8) (2*T-1)
/-- Second upper block `[4 up to T+7]`. -/
def wG (T : Nat) := upFrom 4 (T+4)
/-- Final upper block `[0,1,2,3]`. -/
def wH : List Nat := [0,1,2,3]

/-- The upper one-line word at positive level `T≥1`. -/
def wWordPos (T : Nat) : List Nat :=
  wF T ++ (wG T ++ wH)

theorem inv_xA (T : Nat) : invCount (xA T) = tri2 T := by
  exact invCount_downFrom (T+3) T (by omega)

theorem inv_xB (T : Nat) : invCount (xB T) = 0 := by
  exact invCount_upFrom (2*T+7) (T-1)

theorem inv_xC : invCount [2] = 0 := rfl

theorem inv_xD (T : Nat) : invCount (xD T) = tri2 (T-1) := by
  exact invCount_downFrom (2*T+6) (T-1) (by omega)

theorem inv_xS (T : Nat) (hT : 1 ≤ T) : invCount (xS T) = 12 := by
  simp [xS, invCount, countLess]
  split_ifs <;> omega

theorem cross_xA_xB (T : Nat) : crossCount (xA T) (xB T) = 0 := by
  apply crossCount_eq_zero
  intro a ha b hb
  have ha' := (mem_downFrom a (T+3) T (by omega)).mp ha
  have hb' := (mem_upFrom b (2*T+7) (T-1)).mp hb
  omega

theorem cross_xA_C (T : Nat) : crossCount (xA T) [2] = T := by
  calc crossCount (xA T) [2]
      = (xA T).length * [2].length := by
        apply crossCount_eq_product
        intro a ha b hb
        have ha' := (mem_downFrom a (T+3) T (by omega)).mp ha
        simp at hb
        subst b
        omega
    _ = T := by simp [xA, downFrom_length]

theorem cross_xA_xD (T : Nat) : crossCount (xA T) (xD T) = 0 := by
  apply crossCount_eq_zero
  intro a ha b hb
  have ha' := (mem_downFrom a (T+3) T (by omega)).mp ha
  have hb' := (mem_downFrom b (2*T+6) (T-1) (by omega)).mp hb
  omega

theorem cross_xA_xS (T : Nat) (hT : 1 ≤ T) : crossCount (xA T) (xS T) = T * 3 := by
  calc crossCount (xA T) (xS T)
      = (xA T).length * 3 := by
        apply crossCount_eq_const_mul
        intro a ha
        have ha' := (mem_downFrom a (T+3) T (by omega)).mp ha
        simp [xS, countLess]
        split_ifs <;> omega
    _ = T * 3 := by simp [xA, downFrom_length]

theorem cross_xB_C (T : Nat) : crossCount (xB T) [2] = T-1 := by
  calc crossCount (xB T) [2]
      = (xB T).length * [2].length := by
        apply crossCount_eq_product
        intro a ha b hb
        have ha' := (mem_upFrom a (2*T+7) (T-1)).mp ha
        simp at hb
        subst b
        omega
    _ = T-1 := by simp [xB, upFrom_length]

theorem cross_xB_xD (T : Nat) : crossCount (xB T) (xD T) = (T-1)*(T-1) := by
  calc crossCount (xB T) (xD T)
      = (xB T).length * (xD T).length := by
        apply crossCount_eq_product
        intro a ha b hb
        have ha' := (mem_upFrom a (2*T+7) (T-1)).mp ha
        have hb' := (mem_downFrom b (2*T+6) (T-1) (by omega)).mp hb
        omega
    _ = (T-1)*(T-1) := by simp [xB, xD, upFrom_length, downFrom_length]

theorem cross_xB_xS (T : Nat) (hT : 1 ≤ T) : crossCount (xB T) (xS T) = (T-1) * 7 := by
  calc crossCount (xB T) (xS T)
      = (xB T).length * 7 := by
        apply crossCount_eq_const_mul
        intro a ha
        have ha' := (mem_upFrom a (2*T+7) (T-1)).mp ha
        simp [xS, countLess]
        split_ifs <;> omega
    _ = (T-1) * 7 := by simp [xB, upFrom_length]

theorem cross_C_xD (T : Nat) : crossCount [2] (xD T) = 0 := by
  apply crossCount_eq_zero
  intro a ha b hb
  simp at ha
  subst a
  have hb' := (mem_downFrom b (2*T+6) (T-1) (by omega)).mp hb
  omega

theorem cross_C_xS (T : Nat) (hT : 1 ≤ T) : crossCount [2] (xS T) = 2 := by
  simp [crossCount, xS, countLess]

theorem cross_xD_xS (T : Nat) (hT : 1 ≤ T) : crossCount (xD T) (xS T) = (T-1) * 7 := by
  calc crossCount (xD T) (xS T)
      = (xD T).length * 7 := by
        apply crossCount_eq_const_mul
        intro a ha
        have ha' := (mem_downFrom a (2*T+6) (T-1) (by omega)).mp ha
        simp [xS, countLess]
        split_ifs <;> omega
    _ = (T-1) * 7 := by simp [xD, downFrom_length]

theorem invCount_five_blocks (A B C D E : List Nat) :
    invCount (A ++ (B ++ (C ++ (D ++ E)))) =
    invCount A + crossCount A B + crossCount A C + crossCount A D + crossCount A E +
    invCount B + crossCount B C + crossCount B D + crossCount B E +
    invCount C + crossCount C D + crossCount C E +
    invCount D + crossCount D E + invCount E := by
  simp [invCount_append, crossCount_append_right]
  omega

/-- Inversion count of the lower endpoint at positive level `s+1`. -/
theorem invCount_xWord_succ (s : Nat) :
    invCount (xWordPos (s+1)) = 2*(s+1)*(s+1) + 15*(s+1) + 1 := by
  calc invCount (xWordPos (s+1))
      = invCount (xA (s+1) ++ (xB (s+1) ++ ([2] ++ (xD (s+1) ++ xS (s+1))))) := rfl
    _ = invCount (xA (s+1)) + crossCount (xA (s+1)) (xB (s+1)) +
        crossCount (xA (s+1)) [2] + crossCount (xA (s+1)) (xD (s+1)) +
        crossCount (xA (s+1)) (xS (s+1)) +
        invCount (xB (s+1)) + crossCount (xB (s+1)) [2] +
        crossCount (xB (s+1)) (xD (s+1)) + crossCount (xB (s+1)) (xS (s+1)) +
        invCount [2] + crossCount [2] (xD (s+1)) + crossCount [2] (xS (s+1)) +
        invCount (xD (s+1)) + crossCount (xD (s+1)) (xS (s+1)) + invCount (xS (s+1)) :=
        invCount_five_blocks _ _ _ _ _
    _ = 2*(s+1)*(s+1) + 15*(s+1) + 1 := by
      have hxS := inv_xS (s+1) (by omega)
      have cxAS := cross_xA_xS (s+1) (by omega)
      have cxBS := cross_xB_xS (s+1) (by omega)
      have cCS := cross_C_xS (s+1) (by omega)
      have cxDS := cross_xD_xS (s+1) (by omega)
      rw [inv_xA, inv_xB, inv_xC, inv_xD, hxS,
        cross_xA_xB, cross_xA_C, cross_xA_xD, cxAS,
        cross_xB_C, cross_xB_xD, cxBS,
        cross_C_xD, cCS, cxDS]
      have h1 := tri2_spec_add (s+1)
      have h0 := tri2_spec_add s
      norm_num
      nlinarith

theorem inv_wF (T : Nat) : invCount (wF T) = 0 := by
  exact invCount_upFrom (T+8) (2*T-1)

theorem inv_wG (T : Nat) : invCount (wG T) = 0 := by
  exact invCount_upFrom 4 (T+4)

theorem inv_wH : invCount wH = 0 := rfl

theorem cross_wF_wG (T : Nat) : crossCount (wF T) (wG T) = (2*T-1)*(T+4) := by
  calc crossCount (wF T) (wG T)
      = (wF T).length * (wG T).length := by
        apply crossCount_eq_product
        intro a ha b hb
        have ha' := (mem_upFrom a (T+8) (2*T-1)).mp ha
        have hb' := (mem_upFrom b 4 (T+4)).mp hb
        omega
    _ = (2*T-1)*(T+4) := by simp [wF, wG, upFrom_length]

theorem cross_wF_wH (T : Nat) : crossCount (wF T) wH = (2*T-1)*4 := by
  calc crossCount (wF T) wH
      = (wF T).length * wH.length := by
        apply crossCount_eq_product
        intro a ha b hb
        have ha' := (mem_upFrom a (T+8) (2*T-1)).mp ha
        simp [wH] at hb
        omega
    _ = (2*T-1)*4 := by simp [wF, wH, upFrom_length]

theorem cross_wG_wH (T : Nat) : crossCount (wG T) wH = (T+4)*4 := by
  calc crossCount (wG T) wH
      = (wG T).length * wH.length := by
        apply crossCount_eq_product
        intro a ha b hb
        have ha' := (mem_upFrom a 4 (T+4)).mp ha
        simp [wH] at hb
        omega
    _ = (T+4)*4 := by simp [wG, wH, upFrom_length]

theorem invCount_three_blocks (A B C : List Nat) :
    invCount (A ++ (B ++ C)) =
    invCount A + crossCount A B + crossCount A C +
    invCount B + crossCount B C + invCount C := by
  simp [invCount_append, crossCount_append_right]
  omega

/-- Inversion count of the upper endpoint at positive level `s+1`. -/
theorem invCount_wWord_succ (s : Nat) :
    invCount (wWordPos (s+1)) = 2*(s+1)*(s+1) + 19*(s+1) + 8 := by
  calc invCount (wWordPos (s+1))
      = invCount (wF (s+1) ++ (wG (s+1) ++ wH)) := rfl
    _ = invCount (wF (s+1)) + crossCount (wF (s+1)) (wG (s+1)) +
        crossCount (wF (s+1)) wH +
        invCount (wG (s+1)) + crossCount (wG (s+1)) wH + invCount wH :=
        invCount_three_blocks _ _ _
    _ = 2*(s+1)*(s+1) + 19*(s+1) + 8 := by
      rw [inv_wF, inv_wG, inv_wH, cross_wF_wG, cross_wF_wH, cross_wG_wH]
      have hsub : 2*(s+1) - 1 = 2*s + 1 := by omega
      rw [hsub]
      nlinarith

theorem invCount_w_eq_x_add_gap_succ (s : Nat) :
    invCount (wWordPos (s+1)) = invCount (xWordPos (s+1)) + (7 + 4*(s+1)) := by
  rw [invCount_wWord_succ, invCount_xWord_succ]
  nlinarith

/-- The proved length gap at positive level `s+1`. -/
theorem length_gap_word_succ (s : Nat) :
    invCount (wWordPos (s+1)) - invCount (xWordPos (s+1)) = 7 + 4*(s+1) := by
  have h := invCount_w_eq_x_add_gap_succ s
  omega

#print axioms invCount_xWord_succ
#print axioms invCount_wWord_succ
#print axioms length_gap_word_succ

end KLGenusZeroFamily
