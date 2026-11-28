import Mathlib.Tactic
import KLGenusZeroFamily.WordBridge

/-!
# Bruhat-cover infrastructure for position transpositions

This module contains the generic combinatorial facts needed by the explicit
chain.  The inversion calculation is list-based: a long upward transposition is
a cover when every strictly intervening entry lies either below both endpoints
or above both endpoints.
-/

namespace KLGenusZeroFamily

/-- Number of entries of `ys` strictly above `a`. -/
def countGreater : List Nat → Nat → Nat
  | [], _ => 0
  | b :: bs, a => (if a < b then 1 else 0) + countGreater bs a

theorem countGreater_append (xs ys : List Nat) (a : Nat) :
    countGreater (xs ++ ys) a = countGreater xs a + countGreater ys a := by
  induction xs with
  | nil => simp [countGreater]
  | cons x xs ih =>
    simp [countGreater, ih]
    by_cases hx : a < x <;> simp [hx] <;> omega

theorem crossCount_singleton_right_eq_countGreater (xs : List Nat) (a : Nat) :
    crossCount xs [a] = countGreater xs a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [crossCount, countLess, countGreater, ih]

theorem countLess_congr (ys : List Nat) (x y : Nat)
    (h : ∀ b ∈ ys, (b < x ↔ b < y)) :
    countLess ys x = countLess ys y := by
  induction ys with
  | nil => rfl
  | cons b bs ih =>
    have hb : (b < x ↔ b < y) := h b (by simp)
    have ht : countLess bs x = countLess bs y := by
      apply ih
      intro c hc
      exact h c (by simp only [List.mem_cons]; exact Or.inr hc)
    simp [countLess, ht, hb]

theorem countGreater_congr (ys : List Nat) (x y : Nat)
    (h : ∀ b ∈ ys, (x < b ↔ y < b)) :
    countGreater ys x = countGreater ys y := by
  induction ys with
  | nil => rfl
  | cons b bs ih =>
    have hb : (x < b ↔ y < b) := h b (by simp)
    have ht : countGreater bs x = countGreater bs y := by
      apply ih
      intro c hc
      exact h c (by simp only [List.mem_cons]; exact Or.inr hc)
    simp [countGreater, ht, hb]

/-- If every entry is outside the closed interval between `A` and `B`, the two
possible lower-endpoint counts agree. -/
theorem countLess_eq_of_separated (Q : List Nat) (A B : Nat) (hAB : A < B)
    (hsep : ∀ C ∈ Q, C < A ∨ B < C) :
    countLess Q B = countLess Q A := by
  apply countLess_congr
  intro C hC
  have hs := hsep C hC
  constructor <;> intro hlt <;> rcases hs with hlo | hhi <;> omega

/-- If every entry is outside the closed interval between `A` and `B`, the two
possible upper-endpoint counts agree. -/
theorem countGreater_eq_of_separated (Q : List Nat) (A B : Nat) (hAB : A < B)
    (hsep : ∀ C ∈ Q, C < A ∨ B < C) :
    countGreater Q A = countGreater Q B := by
  apply countGreater_congr
  intro C hC
  have hs := hsep C hC
  constructor <;> intro hlt <;> rcases hs with hlo | hhi <;> omega

theorem crossCount_append_left (xs ys zs : List Nat) :
    crossCount (xs ++ ys) zs = crossCount xs zs + crossCount ys zs := by
  induction xs with
  | nil => simp [crossCount]
  | cons x xs ih =>
    simp [crossCount, ih]
    omega

/-- Inversions of the core word `A :: (Q ++ [B])`. -/
theorem invCount_core_low (Q : List Nat) (A B : Nat) (hAB : A < B) :
    invCount (A :: (Q ++ [B])) =
      invCount Q + countLess Q A + countGreater Q B := by
  have hle : A ≤ B := by omega
  calc invCount (A :: (Q ++ [B]))
      = countLess (Q ++ [B]) A + invCount (Q ++ [B]) := rfl
    _ = countLess Q A + (invCount Q + crossCount Q [B] + invCount [B]) := by
        simp [countLess_append, hle, invCount_append, invCount, countLess]
    _ = invCount Q + countLess Q A + countGreater Q B := by
        rw [crossCount_singleton_right_eq_countGreater]
        simp [invCount, countLess]
        omega

/-- Inversions of the endpoint-swapped core word `B :: (Q ++ [A])`. -/
theorem invCount_core_high (Q : List Nat) (A B : Nat) (hAB : A < B) :
    invCount (B :: (Q ++ [A])) =
      invCount Q + countLess Q B + countGreater Q A + 1 := by
  have hone : countLess [A] B = 1 := by
    simp [countLess, hAB]
  calc invCount (B :: (Q ++ [A]))
      = countLess (Q ++ [A]) B + invCount (Q ++ [A]) := rfl
    _ = (countLess Q B + 1) + (invCount Q + crossCount Q [A] + invCount [A]) := by
        simp [countLess_append, hAB, invCount_append, invCount, countLess]
    _ = invCount Q + countLess Q B + countGreater Q A + 1 := by
        rw [crossCount_singleton_right_eq_countGreater]
        simp [invCount, countLess]
        omega

/-- Endpoint-swapping the core increases its inversion count by exactly one
when all intervening entries lie outside the endpoint value interval. -/
theorem invCount_core_swap_add_one (Q : List Nat) (A B : Nat) (hAB : A < B)
    (hsep : ∀ C ∈ Q, C < A ∨ B < C) :
    invCount (B :: (Q ++ [A])) = invCount (A :: (Q ++ [B])) + 1 := by
  rw [invCount_core_low Q A B hAB, invCount_core_high Q A B hAB]
  rw [countLess_eq_of_separated Q A B hAB hsep,
    countGreater_eq_of_separated Q A B hAB hsep]

theorem countLess_core_low_high (Q : List Nat) (A B c : Nat) :
    countLess (A :: (Q ++ [B])) c = countLess (B :: (Q ++ [A])) c := by
  simp [countLess_append, countLess]
  omega

theorem crossCount_core_low_high (Q R : List Nat) (A B : Nat) :
    crossCount (A :: (Q ++ [B])) R = crossCount (B :: (Q ++ [A])) R := by
  simp [crossCount_append_left, crossCount]
  omega

theorem crossCount_left_eq_of_core (P Q : List Nat) (A B : Nat) :
    crossCount P (A :: (Q ++ [B])) = crossCount P (B :: (Q ++ [A])) := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    simp [crossCount]
    rw [countLess_core_low_high Q A B p, ih]

/-- The block form of the long-swap inversion theorem.  Prefixes and suffixes
cancel because the two endpoint values are only exchanged with one another. -/
theorem invCount_block_swap_add_one (P Q R : List Nat) (A B : Nat) (hAB : A < B)
    (hsep : ∀ C ∈ Q, C < A ∨ B < C) :
    invCount (P ++ ((B :: (Q ++ [A])) ++ R)) =
      invCount (P ++ ((A :: (Q ++ [B])) ++ R)) + 1 := by
  rw [invCount_three_blocks, invCount_three_blocks]
  rw [crossCount_left_eq_of_core P Q A B, crossCount_core_low_high Q R A B]
  have hcore := invCount_core_swap_add_one Q A B hAB hsep
  omega


theorem nthD_eq_getElem_nat (l : List Nat) (idx d : Nat) (h : idx < l.length) :
    nthD l idx d = l[idx]'h := by
  induction l generalizing idx with
  | nil => simp at h
  | cons x xs ih =>
    cases idx with
    | zero => rfl
    | succ k =>
      exact ih k (by simpa using h)


theorem nthD_cons_nat (x : Nat) (xs : List Nat) (i d : Nat) :
    nthD (x :: xs) i d = if i = 0 then x else nthD xs (i-1) d := by
  cases i <;> rfl

theorem nthD_append_nat (l₁ l₂ : List Nat) (i d : Nat) :
    nthD (l₁ ++ l₂) i d =
      if i < l₁.length then nthD l₁ i d else nthD l₂ (i - l₁.length) d := by
  induction l₁ generalizing i with
  | nil => simp [nthD]
  | cons x xs ih =>
    cases i with
    | zero => simp [nthD]
    | succ k =>
      simp [nthD, ih]


theorem nthD_eq_default_of_length_le (l : List Nat) (i d : Nat)
    (h : l.length ≤ i) : nthD l i d = d := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => simp at h
    | succ k =>
      simp [nthD]
      exact ih k (by simpa using h)

theorem nthD_drop_nat (l : List Nat) (s i d : Nat) :
    nthD (l.drop s) i d = nthD l (s+i) d := by
  by_cases hi : i < (l.drop s).length
  · have hl : s + i < l.length := by
      have hlen : (l.drop s).length = l.length - s := List.length_drop
      omega
    rw [nthD_eq_getElem_nat _ _ _ hi, nthD_eq_getElem_nat _ _ _ hl]
    exact List.getElem_drop
  · have hle : (l.drop s).length ≤ i := by omega
    rw [nthD_eq_default_of_length_le _ _ _ hle]
    have hlen : (l.drop s).length = l.length - s := List.length_drop
    have hlle : l.length ≤ s + i := by omega
    rw [nthD_eq_default_of_length_le _ _ _ hlle]

theorem nthD_take_nat (l : List Nat) (n i d : Nat) (hi : i < n) :
    nthD (l.take n) i d = nthD l i d := by
  induction l generalizing n i with
  | nil => simp [nthD]
  | cons x xs ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases i with
      | zero => rfl
      | succ k =>
        simp [List.take, nthD]
        exact ih n k (by omega)

theorem nthD_swap_nat (l : List Nat) (i j k : Nat) (hk : k < l.length) :
    nthD (l.swap i j) k 0 =
      if k = i ∧ j < l.length then nthD l j 0
      else if k = j ∧ i < l.length then nthD l i 0
      else nthD l k 0 := by
  have hks : k < (l.swap i j).length := by simpa [List.length_swap] using hk
  rw [nthD_eq_getElem_nat _ _ _ hks, List.getElem_swap]
  by_cases h₁ : k = i ∧ j < l.length
  · simp [h₁]
    have hj : j < l.length := h₁.2
    rw [nthD_eq_getElem_nat _ _ _ hj]
  · simp [h₁]
    by_cases h₂ : k = j ∧ i < l.length
    · simp [h₂]
      have hi : i < l.length := h₂.2
      rw [nthD_eq_getElem_nat _ _ _ hi]
    · simp [h₂]
      rw [nthD_eq_getElem_nat _ _ _ hk]


theorem nthD_swap_valid_nat (l : List Nat) (i j k : Nat)
    (hi : i < l.length) (hj : j < l.length) (hk : k < l.length) :
    nthD (l.swap i j) k 0 =
      if k = i then nthD l j 0
      else if k = j then nthD l i 0
      else nthD l k 0 := by
  rw [nthD_swap_nat l i j k hk]
  simp [hi, hj]

theorem list_ext_nthD_nat (l₁ l₂ : List Nat) (hlen : l₁.length = l₂.length)
    (h : ∀ i, i < l₁.length → nthD l₁ i 0 = nthD l₂ i 0) : l₁ = l₂ := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < l₁.length
  · have hi2 : i < l₂.length := by simpa [hlen] using hi
    have hiH := h i hi
    rw [nthD_eq_getElem_nat l₁ i 0 hi, nthD_eq_getElem_nat l₂ i 0 hi2] at hiH
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2]
    exact congrArg some hiH
  · have hi2 : ¬ i < l₂.length := by simpa [hlen] using hi
    have hn1 : l₁[i]? = none := List.getElem?_eq_none (by omega)
    have hn2 : l₂[i]? = none := List.getElem?_eq_none (by omega)
    rw [hn1, hn2]


/-- Lookup in the five-region decomposition `P ++ B?` used for a long swap.
The displayed head value is the first value after `P`; the final singleton is
the value at the end of `Q`. -/
theorem nthD_swap_block_nat (P Q R : List Nat) (A B i : Nat) :
    nthD (P ++ ((B :: (Q ++ [A])) ++ R)) i 0 =
      if i < P.length then nthD P i 0
      else if i = P.length then B
      else if i < P.length + 1 + Q.length then nthD Q (i - (P.length + 1)) 0
      else if i = P.length + 1 + Q.length then A
      else nthD R (i - (P.length + 1 + Q.length + 1)) 0 := by
  rw [nthD_append_nat]
  by_cases hiP : i < P.length
  · simp [hiP]
  · simp [hiP]
    rw [nthD_cons_nat]
    by_cases hoff0 : i - P.length = 0
    · have hiEq : i = P.length := by omega
      simp [hoff0, hiEq]
    · have hine : ¬ i = P.length := by omega
      simp [hoff0, hine]
      rw [nthD_append_nat]
      by_cases hiQ : i - P.length - 1 < Q.length
      · have hmid : i < P.length + 1 + Q.length := by omega
        simp [hiQ, hmid]
        apply congrArg (fun n => nthD Q n 0)
        omega
      · have hnmid : ¬ i < P.length + 1 + Q.length := by omega
        simp [hiQ, hnmid]
        rw [nthD_cons_nat]
        by_cases hA0 : i - P.length - 1 - Q.length = 0
        · have hiA : i = P.length + 1 + Q.length := by omega
          simp [hA0, hiA]
          have hzero : P.length + 1 + Q.length - P.length - 1 - Q.length = 0 := by omega
          simp [hzero]
        · have hneA : ¬ i = P.length + 1 + Q.length := by omega
          simp [hA0, hneA]
          apply congrArg (fun n => nthD R n 0)
          omega

/-- Decompose a list around two ordered positions.  The middle list contains
exactly the entries at positions strictly between them. -/
theorem list_decompose_two (l : List Nat) (a b : Nat)
    (hab : a < b) (hb : b < l.length) :
    l = l.take a ++ ((nthD l a 0 ::
      (((l.drop (a+1)).take (b-(a+1))) ++ [nthD l b 0])) ++ l.drop (b+1)) := by
  have ha : a < l.length := by omega
  have hda : l.drop a = l[a]'ha :: l.drop (a+1) :=
    List.drop_eq_getElem_cons ha
  have hdb : l.drop b = l[b]'hb :: l.drop (b+1) :=
    List.drop_eq_getElem_cons hb
  let d := b - (a+1)
  have hdropd : (l.drop (a+1)).drop d = l.drop b := by
    rw [List.drop_drop]
    congr 1
    omega
  have hsplit : l.drop (a+1) = (l.drop (a+1)).take d ++ l.drop b := by
    have htd := List.take_append_drop d (l.drop (a+1))
    rw [hdropd] at htd
    exact htd.symm
  have haD : nthD l a 0 = l[a]'ha := nthD_eq_getElem_nat l a 0 ha
  have hbD : nthD l b 0 = l[b]'hb := nthD_eq_getElem_nat l b 0 hb
  calc l = l.take a ++ l.drop a := (List.take_append_drop a l).symm
    _ = l.take a ++ (l[a]'ha :: l.drop (a+1)) := by rw [hda]
    _ = l.take a ++ (l[a]'ha :: ((l.drop (a+1)).take d ++ l.drop b)) :=
        congrArg (fun z => l.take a ++ (l[a]'ha :: z)) hsplit
    _ = l.take a ++ (l[a]'ha :: ((l.drop (a+1)).take d ++
        (l[b]'hb :: l.drop (b+1)))) :=
        congrArg (fun z => l.take a ++ (l[a]'ha ::
          ((l.drop (a+1)).take d ++ z))) hdb
    _ = l.take a ++ ((nthD l a 0 ::
      (((l.drop (a+1)).take (b-(a+1))) ++ [nthD l b 0])) ++ l.drop (b+1)) := by
        rw [haD, hbD]
        simp [d, List.append_assoc]


/-- The endpoint-swapped list has exactly the same five-region decomposition,
with the two endpoint values exchanged. -/
theorem list_swap_decompose_two (l : List Nat) (a b : Nat)
    (hab : a < b) (hb : b < l.length) :
    l.swap a b = l.take a ++ ((nthD l b 0 ::
      (((l.drop (a+1)).take (b-(a+1))) ++ [nthD l a 0])) ++ l.drop (b+1)) := by
  have ha : a < l.length := by omega
  let P : List Nat := l.take a
  let Q : List Nat := (l.drop (a+1)).take (b-(a+1))
  let R : List Nat := l.drop (b+1)
  let A : Nat := nthD l a 0
  let B : Nat := nthD l b 0
  have hP : P.length = a := by
    simp [P, List.length_take]
    omega
  have hQ : Q.length = b - (a+1) := by
    have hdle : b - (a+1) ≤ (l.drop (a+1)).length := by
      rw [List.length_drop]
      exact Nat.sub_le_sub_right (Nat.le_of_lt hb) (a+1)
    calc Q.length = min (b - (a+1)) ((l.drop (a+1)).length) := by
          simp [Q, List.length_take]
      _ = b - (a+1) := Nat.min_eq_left hdle
  have hR : R.length = l.length - (b+1) := by
    simp [R, List.length_drop]
  have hlen_rhs : (P ++ ((B :: (Q ++ [A])) ++ R)).length = l.length := by
    simp [List.length_append, hP, hQ, hR]
    omega
  have hlen : (l.swap a b).length = (P ++ ((B :: (Q ++ [A])) ++ R)).length := by
    rw [List.length_swap, hlen_rhs]
  apply list_ext_nthD_nat _ _ hlen
  intro i hi
  have hil : i < l.length := by
    have : i < (l.swap a b).length := hi
    simpa [List.length_swap] using this
  rw [nthD_swap_valid_nat l a b i ha hb hil]
  have hblock := nthD_swap_block_nat P Q R A B i
  rw [hP, hQ] at hblock
  rw [hblock]
  by_cases hia_lt : i < a
  · have hne_a : ¬ i = a := by omega
    have hne_b : ¬ i = b := by omega
    simp [hia_lt, hne_a, hne_b]
    exact (nthD_take_nat l a i 0 hia_lt).symm
  · by_cases hia : i = a
    · subst i
      have hnotlt : ¬ a < a := by omega
      have hneb : ¬ a = b := by omega
      simp [hnotlt, hneb, B]
    · have hgt_a : a < i := by omega
      by_cases hib_lt : i < b
      · have hne_b : ¬ i = b := by omega
        have hboundary : i < a + 1 + (b - (a+1)) := by omega
        simp [hia_lt, hia, hne_b, hboundary]
        have hqtake : i - (a+1) < b - (a+1) := by omega
        have hq : nthD Q (i - (a+1)) 0 = nthD l i 0 := by
          calc nthD Q (i - (a+1)) 0
              = nthD (l.drop (a+1)) (i - (a+1)) 0 := by
                simp [Q, nthD_take_nat (l.drop (a+1)) (b-(a+1)) (i-(a+1)) 0 hqtake]
            _ = nthD l ((a+1) + (i - (a+1))) 0 := nthD_drop_nat l (a+1) (i-(a+1)) 0
            _ = nthD l i 0 := by
                congr 1
                omega
        exact hq.symm
      · by_cases hib : i = b
        · subst i
          have hnotlt : ¬ b < a := by omega
          have hnba : ¬ b = a := by omega
          have hbself : b = a + 1 + (b - (a+1)) := by omega
          have hnotmid : ¬ b < a + 1 + (b - (a+1)) := by omega
          simp [hnotlt, hnba, hnotmid]
          rw [if_pos hbself]
        · have hgt_b : b < i := by omega
          have hne_a2 : ¬ i = a := by omega
          have hne_b2 : ¬ i = b := by omega
          have hnotfirst : ¬ i < a := by omega
          have hnotmid : ¬ i < a + 1 + (b - (a+1)) := by omega
          have hneend : ¬ i = a + 1 + (b - (a+1)) := by omega
          simp [hnotfirst, hne_a2, hne_b2, hnotmid, hneend]
          have hr : nthD R (i - (a + 1 + (b - (a+1)) + 1)) 0 = nthD l i 0 := by
            have hidx : a + 1 + (b - (a+1)) + 1 = b + 1 := by omega
            rw [hidx]
            calc nthD R (i - (b+1)) 0
                = nthD l ((b+1) + (i - (b+1))) 0 := by
                  simp [R, nthD_drop_nat l (b+1) (i-(b+1)) 0]
              _ = nthD l i 0 := by
                  congr 1
                  omega
          exact hr.symm


theorem mem_middle_take_drop_iff (l : List Nat) (a b C : Nat)
    (hab : a < b) (hb : b < l.length) :
    C ∈ ((l.drop (a+1)).take (b-(a+1))) ↔
      ∃ k, a < k ∧ k < b ∧ nthD l k 0 = C := by
  constructor
  · intro hC
    rw [List.mem_iff_getElem?] at hC
    rcases hC with ⟨q, hq⟩
    rw [List.getElem?_take] at hq
    by_cases hqbd : q < b - (a+1)
    · simp [hqbd] at hq
      have hsq : (a+1)+q < l.length := by
        have hqsome := hq
        rw [List.getElem?_eq_some_iff] at hqsome
        exact hqsome.1
      refine ⟨(a+1)+q, by omega, by omega, ?_⟩
      rw [nthD_eq_getElem_nat l ((a+1)+q) 0 hsq]
      rw [List.getElem?_eq_some_iff] at hq
      exact hq.2
    · simp [hqbd] at hq
  · rintro ⟨k, hka, hkb, hkC⟩
    let q := k - (a+1)
    have hqbd : q < b - (a+1) := by omega
    rw [List.mem_iff_getElem?]
    refine ⟨q, ?_⟩
    rw [List.getElem?_take]
    simp [hqbd]
    have hklen : k < l.length := by omega
    have hkval : l[k]? = some C := by
      rw [List.getElem?_eq_some_iff]
      refine ⟨hklen, ?_⟩
      rw [← hkC]
      exact (nthD_eq_getElem_nat l k 0 hklen).symm
    have hqshift : (a+1)+q = k := by omega
    simpa [q, hqshift] using hkval

theorem separated_middle_of_positions (l : List Nat) (a b : Nat)
    (hab : a < b) (hb : b < l.length)
    (hsep : ∀ k, a < k → k < b →
      nthD l k 0 < nthD l a 0 ∨ nthD l b 0 < nthD l k 0) :
    ∀ C ∈ ((l.drop (a+1)).take (b-(a+1))),
      C < nthD l a 0 ∨ nthD l b 0 < C := by
  intro C hC
  rcases (mem_middle_take_drop_iff l a b C hab hb).mp hC with ⟨k, hka, hkb, hkC⟩
  subst C
  exact hsep k hka hkb

/-- Inversion-count form of the cover criterion: an upward position swap whose
strictly intervening entries all lie outside the endpoint value interval raises
the inversion count by exactly one. -/
theorem invCount_swap_add_one (l : List Nat) (a b : Nat)
    (hab : a < b) (hb : b < l.length)
    (hup : nthD l a 0 < nthD l b 0)
    (hsep : ∀ k, a < k → k < b →
      nthD l k 0 < nthD l a 0 ∨ nthD l b 0 < nthD l k 0) :
    invCount (l.swap a b) = invCount l + 1 := by
  let P : List Nat := l.take a
  let Q : List Nat := (l.drop (a+1)).take (b-(a+1))
  let R : List Nat := l.drop (b+1)
  let A : Nat := nthD l a 0
  let B : Nat := nthD l b 0
  have hpre : l = P ++ ((A :: (Q ++ [B])) ++ R) :=
    list_decompose_two l a b hab hb
  have hpost : l.swap a b = P ++ ((B :: (Q ++ [A])) ++ R) :=
    list_swap_decompose_two l a b hab hb
  have hmid : ∀ C ∈ Q, C < A ∨ B < C := by
    intro C hC
    exact separated_middle_of_positions l a b hab hb hsep C (by simpa [Q] using hC)
  calc invCount (l.swap a b)
      = invCount (P ++ ((B :: (Q ++ [A])) ++ R)) := congrArg invCount hpost
    _ = invCount (P ++ ((A :: (Q ++ [B])) ++ R)) + 1 :=
        invCount_block_swap_add_one P Q R A B hup hmid
    _ = invCount l + 1 := by
        rw [← hpre]


theorem nthD_positions_map (t : Nat) (p : PermutationData t) (i : Nat)
    (hi : i < size t) :
    nthD ((positions t).map (fun j => (p j).val)) i 0 = (p ⟨i,hi⟩).val := by
  have hl : i < ((positions t).map (fun j => (p j).val)).length := by
    simp [positions, hi]
  rw [nthD_eq_getElem_nat _ _ _ hl]
  simp [positions, List.finRange]

theorem positionsMap_transposePositions (t : Nat) (p : PermutationData t)
    (a b : Pos t) :
    (positions t).map (fun i => ((transposePositions t p a b) i).val) =
      ((positions t).map (fun i => (p i).val)).swap a.val b.val := by
  let l : List Nat := (positions t).map (fun i => (p i).val)
  have hlen :
      ((positions t).map (fun i => ((transposePositions t p a b) i).val)).length =
        (l.swap a.val b.val).length := by
    simp [l, positions, List.length_swap]
  apply list_ext_nthD_nat _ _ hlen
  intro i hi
  have hil : i < size t := by
    have : i < ((positions t).map (fun i => ((transposePositions t p a b) i).val)).length := hi
    simpa [positions] using this
  have hlenl : l.length = size t := by simp [l, positions]
  have hai : a.val < l.length := by simpa [hlenl] using a.isLt
  have hbi : b.val < l.length := by simpa [hlenl] using b.isLt
  have hii : i < l.length := by simpa [hlenl] using hil
  rw [nthD_positions_map t (transposePositions t p a b) i hil]
  rw [nthD_swap_valid_nat l a.val b.val i hai hbi hii]
  by_cases hia : i = a.val
  · have hiapos : (⟨i,hil⟩ : Pos t) = a := by
      apply Fin.ext
      exact hia
    simp [hia, transposePositions, hiapos]
    exact (nthD_positions_map t p b.val b.isLt).symm
  · by_cases hib : i = b.val
    · have hibpos : (⟨i,hil⟩ : Pos t) = b := by
        apply Fin.ext
        exact hib
      have hba : b.val ≠ a.val := by omega
      simp [hia, hib, hba, transposePositions, hibpos]
      exact (nthD_positions_map t p a.val a.isLt).symm
    · have hne_a : (⟨i,hil⟩ : Pos t).val ≠ a.val := hia
      have hne_b : (⟨i,hil⟩ : Pos t).val ≠ b.val := hib
      simp [hia, hib, transposePositions, hne_a, hne_b]
      exact (nthD_positions_map t p i hil).symm


/-- Inversion-length form of the cover criterion for a permutation-valued
one-line state. -/
theorem inversionLength_transpose_add_one_of_cover (t : Nat) (u : PermutationData t)
    (a b : Pos t) (hpos : a.val < b.val)
    (hup : (u a).val < (u b).val)
    (hsep : ∀ k : Pos t, a.val < k.val → k.val < b.val →
      (u k).val < (u a).val ∨ (u b).val < (u k).val) :
    inversionLength t (transposePositions t u a b) = inversionLength t u + 1 := by
  let l : List Nat := (positions t).map (fun i => (u i).val)
  have hlen : l.length = size t := by simp [l, positions]
  have hb : b.val < l.length := by simpa [hlen] using b.isLt
  have hupL : nthD l a.val 0 < nthD l b.val 0 := by
    rw [nthD_positions_map t u a.val a.isLt, nthD_positions_map t u b.val b.isLt]
    exact hup
  have hsepL : ∀ k, a.val < k → k < b.val →
      nthD l k 0 < nthD l a.val 0 ∨ nthD l b.val 0 < nthD l k 0 := by
    intro k hka hkb
    have hklen : k < size t := by omega
    rw [nthD_positions_map t u k hklen,
      nthD_positions_map t u a.val a.isLt, nthD_positions_map t u b.val b.isLt]
    exact hsep ⟨k,hklen⟩ hka hkb
  have hswap := invCount_swap_add_one l a.val b.val hpos hb hupL hsepL
  have hmap := positionsMap_transposePositions t u a b
  calc inversionLength t (transposePositions t u a b)
      = invCount ((positions t).map (fun i => ((transposePositions t u a b) i).val)) :=
        inversionLength_eq_invCount_positionsMap t (transposePositions t u a b)
    _ = invCount (l.swap a.val b.val) := by rw [hmap]
    _ = invCount l + 1 := hswap
    _ = inversionLength t u + 1 := by
        rw [← inversionLength_eq_invCount_positionsMap t u]

theorem rankCount_eq_finset_card (t : Nat) (p : PermutationData t) (i j : Pos t) :
    rankCount t p i j =
      (Finset.univ.filter (fun k : Pos t => k.val < i.val ∧ j.val ≤ (p k).val)).card := by
  unfold rankCount positions
  have hnodup : ((List.finRange (size t)).filter (fun k =>
      k.val < i.val && j.val ≤ (p k).val)).Nodup :=
    (List.nodup_finRange (size t)).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  rw [List.toFinset_filter]
  have huniv : (List.finRange (size t)).toFinset = (Finset.univ : Finset (Pos t)) := by
    apply Finset.eq_univ_iff_forall.mpr
    intro x
    rw [List.mem_toFinset]
    exact List.mem_finRange x
  rw [huniv]
  apply congrArg Finset.card
  apply Finset.ext
  intro k
  simp [and_comm]

theorem rankCount_eq_sum (t : Nat) (p : PermutationData t) (i j : Pos t) :
    rankCount t p i j =
      ∑ k : Pos t, (if k.val < i.val ∧ j.val ≤ (p k).val then 1 else 0) := by
  rw [rankCount_eq_finset_card, Finset.card_filter]

theorem rankCount_transpose_le (t : Nat) (u : PermutationData t)
    (a b i j : Pos t) (hpos : a.val < b.val)
    (hup : (u a).val < (u b).val) :
    rankCount t u i j ≤ rankCount t (transposePositions t u a b) i j := by
  rw [rankCount_eq_sum, rankCount_eq_sum]
  let c : PermutationData t → Pos t → Nat := fun p k =>
    if k.val < i.val ∧ j.val ≤ (p k).val then 1 else 0
  change (∑ k : Pos t, c u k) ≤ ∑ k : Pos t, c (transposePositions t u a b) k
  have habne : a ≠ b := by
    intro h
    have : a.val = b.val := congrArg Fin.val h
    omega
  let ab : Finset (Pos t) := {a, b}
  have hsub : ab ⊆ (Finset.univ : Finset (Pos t)) := by
    intro x hx
    simp
  have hsplit_u := Finset.sum_sdiff (s₁ := ab) (s₂ := (Finset.univ : Finset (Pos t)))
    (f := c u) hsub
  have hsplit_v := Finset.sum_sdiff (s₁ := ab) (s₂ := (Finset.univ : Finset (Pos t)))
    (f := c (transposePositions t u a b)) hsub
  have hrest : (∑ x ∈ (Finset.univ : Finset (Pos t)) \ ab, c u x) =
      ∑ x ∈ (Finset.univ : Finset (Pos t)) \ ab, c (transposePositions t u a b) x := by
    apply Finset.sum_congr rfl
    intro x hx
    have hxnot : x ∉ ab := by
      simpa using hx
    have hxne_a : x ≠ a := by
      simp [ab] at hxnot
      exact hxnot.1
    have hxne_b : x ≠ b := by
      simp [ab] at hxnot
      exact hxnot.2
    have hxvne_a : x.val ≠ a.val := by
      intro hv
      exact hxne_a (Fin.ext hv)
    have hxvne_b : x.val ≠ b.val := by
      intro hv
      exact hxne_b (Fin.ext hv)
    have hval : transposePositions t u a b x = u x := by
      simp [transposePositions, hxvne_a, hxvne_b]
    simp [c, hval]
  have hpair_u : (∑ x ∈ ab, c u x) = c u a + c u b := by
    simp [ab, Finset.sum_pair habne]
  have hpair_v : (∑ x ∈ ab, c (transposePositions t u a b) x) =
      c (transposePositions t u a b) a + c (transposePositions t u a b) b := by
    simp [ab, Finset.sum_pair habne]
  have hends : c u a + c u b ≤
      c (transposePositions t u a b) a + c (transposePositions t u a b) b := by
    have hva : transposePositions t u a b a = u b := by
      simp [transposePositions]
    have hvb : transposePositions t u a b b = u a := by
      have hba : b.val ≠ a.val := by omega
      simp [transposePositions, hba]
    by_cases hbpre : b.val < i.val
    · have hapre : a.val < i.val := by omega
      simp [c, hva, hvb, hapre, hbpre]
      split_ifs <;> omega
    · have hbnot : ¬ b.val < i.val := hbpre
      by_cases hapre : a.val < i.val
      · simp [c, hva, hvb, hapre, hbnot]
        split_ifs <;> omega
      · have hanot : ¬ a.val < i.val := hapre
        simp [c, hva, hvb, hanot, hbnot]
        split_ifs <;> omega
  rw [← hsplit_u, ← hsplit_v, hpair_u, hpair_v, hrest]
  exact Nat.add_le_add_left hends _


/-- An upward position transposition whose intervening entries are separated
from the open endpoint-value interval.  The final conjunct is the usual
no-intervening-value cover criterion. -/
abbrev IsSeparatedCover (t : Nat) (u : PermutationData t) (a b : Pos t) : Prop :=
  a.val < b.val ∧
  (u a).val < (u b).val ∧
  (∀ k : Pos t, a.val < k.val → k.val < b.val →
    (u k).val < (u a).val ∨ (u b).val < (u k).val)

theorem no_intervening_value_of_separatedCover {t : Nat} {u : PermutationData t}
    {a b : Pos t} (h : IsSeparatedCover t u a b) :
    ∀ k : Pos t, a.val < k.val → k.val < b.val →
      ¬ ((u a).val < (u k).val ∧ (u k).val < (u b).val) := by
  intro k hka hkb hbet
  rcases h.2.2 k hka hkb with hlo | hhi <;> omega

/-- Recursive correctness predicate: every edge of a chain is a separated
upward cover when applied to the state reached at that point. -/
def ChainCovers (t : Nat) : PermutationData t → List (TranspositionAt t) → Prop
  | _, [] => True
  | u, (a,b) :: ts =>
      IsSeparatedCover t u a b ∧ ChainCovers t (transposePositions t u a b) ts

theorem applyTranspositions_append (t : Nat) (u : PermutationData t)
    (xs ys : List (TranspositionAt t)) :
    applyTranspositions t u (xs ++ ys) =
      applyTranspositions t (applyTranspositions t u xs) ys := by
  induction xs generalizing u with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨a,b⟩
    simp [applyTranspositions, ih]

theorem chainCovers_append (t : Nat) (u : PermutationData t)
    (xs ys : List (TranspositionAt t)) :
    ChainCovers t u (xs ++ ys) ↔
      ChainCovers t u xs ∧ ChainCovers t (applyTranspositions t u xs) ys := by
  induction xs generalizing u with
  | nil => simp [ChainCovers, applyTranspositions]
  | cons e xs ih =>
    rcases e with ⟨a,b⟩
    simp [ChainCovers, applyTranspositions, ih]
    tauto

theorem bruhatLe_refl (t : Nat) (u : PermutationData t) : BruhatLeAt t u u := by
  intro i j
  exact Nat.le_refl _

theorem bruhatLe_trans {t : Nat} {u v w : PermutationData t}
    (huv : BruhatLeAt t u v) (hvw : BruhatLeAt t v w) : BruhatLeAt t u w := by
  intro i j
  exact Nat.le_trans (huv i j) (hvw i j)

theorem bruhatLe_of_upward_transpose (t : Nat) (u : PermutationData t) (a b : Pos t)
    (hpos : a.val < b.val) (hup : (u a).val < (u b).val) :
    BruhatLeAt t u (transposePositions t u a b) := by
  intro i j
  exact rankCount_transpose_le t u a b i j hpos hup

theorem bruhatLe_of_chainCovers (t : Nat) (u w : PermutationData t)
    (edges : List (TranspositionAt t)) (hcov : ChainCovers t u edges)
    (hend : applyTranspositions t u edges = w) : BruhatLeAt t u w := by
  induction edges generalizing u with
  | nil =>
    have huw : u = w := by simpa [applyTranspositions] using hend
    subst w
    exact bruhatLe_refl t u
  | cons e ts ih =>
    rcases e with ⟨a,b⟩
    have hstep : BruhatLeAt t u (transposePositions t u a b) :=
      bruhatLe_of_upward_transpose t u a b hcov.1.1 hcov.1.2.1
    have htail : BruhatLeAt t (transposePositions t u a b) w := by
      apply ih (transposePositions t u a b) hcov.2
      simpa [applyTranspositions] using hend
    exact bruhatLe_trans hstep htail

theorem bruhatLeB_eq_true_iff (t : Nat) (u w : PermutationData t) :
    bruhatLeB t u w = true ↔ BruhatLeAt t u w := by
  unfold bruhatLeB BruhatLeAt positions
  constructor
  · intro h i j
    have hi := (List.all_eq_true.mp h) i (List.mem_finRange i)
    have hj := (List.all_eq_true.mp hi) j (List.mem_finRange j)
    exact Nat.ble_eq.mp hj
  · intro h
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    exact Nat.ble_eq.mpr (h i j)

theorem saturatedChainCorrectB_of_chainCovers (t : Nat) (u w : PermutationData t)
    (edges : List (TranspositionAt t)) (hcov : ChainCovers t u edges)
    (hend : applyTranspositions t u edges = w) :
    saturatedChainCorrectB t w u edges = true := by
  induction edges generalizing u with
  | nil => rfl
  | cons e ts ih =>
    rcases e with ⟨a,b⟩
    let v := transposePositions t u a b
    have hlen : inversionLength t v = inversionLength t u + 1 :=
      inversionLength_transpose_add_one_of_cover t u a b hcov.1.1 hcov.1.2.1 hcov.1.2.2
    have htailend : applyTranspositions t v ts = w := by
      simpa [v, applyTranspositions] using hend
    have hbrprop : BruhatLeAt t v w :=
      bruhatLe_of_chainCovers t v w ts hcov.2 htailend
    have hbr : bruhatLeB t v w = true :=
      (bruhatLeB_eq_true_iff t v w).mpr hbrprop
    have hrec : saturatedChainCorrectB t w v ts = true :=
      ih (transposePositions t u a b) hcov.2 htailend
    simp [saturatedChainCorrectB, v, hlen, hbr, hrec]

theorem isSaturatedChainToAt_of_chainCovers (t : Nat) (u w : PermutationData t)
    (edges : List (TranspositionAt t)) (hcov : ChainCovers t u edges)
    (hend : applyTranspositions t u edges = w) :
    IsSaturatedChainToAt t w u edges :=
  saturatedChainCorrectB_of_chainCovers t u w edges hcov hend

theorem posOf_val_of_lt (t n : Nat) (h : n < size t) : (posOf t n).val = n := by
  unfold posOf
  exact Nat.mod_eq_of_lt h

theorem intervalMap_succ_append (t count start : Nat) (f : Nat → TranspositionAt t) :
    intervalMap (count+1) start f = intervalMap count start f ++ [f (start+count)] := by
  unfold intervalMap
  rw [List.range_succ]
  rw [List.map_append]
  simp [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem applyTranspositions_intervalMap_model
    (t : Nat) (u : PermutationData t) (model : Nat → Nat → Nat)
    (a b : Nat → Nat) (count start : Nat)
    (ha : ∀ k < count, a (start+k) < size t)
    (hb : ∀ k < count, b (start+k) < size t)
    (hpos : ∀ k < count, a (start+k) < b (start+k))
    (hinit : ∀ i : Pos t, (u i).val = model 0 i.val)
    (hstep : ∀ k < count, ∀ pos < size t,
      model (k+1) pos =
        (if pos = a (start+k) then model k (b (start+k))
        else if pos = b (start+k) then model k (a (start+k))
        else model k pos)) :
    ∀ k ≤ count, ∀ i : Pos t,
      ((applyTranspositions t u
        (intervalMap k start (fun j => posPair t (a j) (b j)))) i).val =
        model k i.val := by
  intro k hk
  induction k with
  | zero =>
    intro i
    simp [intervalMap, applyTranspositions, hinit i]
  | succ k ih =>
    intro i
    have hkc : k < count := by omega
    have hpre := ih (Nat.le_of_lt hkc)
    rw [intervalMap_succ_append, applyTranspositions_append]
    simp [applyTranspositions]
    have hs := hstep k hkc i.val i.isLt
    have haval : (posOf t (a (start+k))).val = a (start+k) :=
      posOf_val_of_lt t _ (ha k hkc)
    have hbval : (posOf t (b (start+k))).val = b (start+k) :=
      posOf_val_of_lt t _ (hb k hkc)
    rw [hs]
    have hpab : a (start+k) < b (start+k) := hpos k hkc
    have hne : a (start+k) ≠ b (start+k) := by omega
    have hneBA : b (start+k) ≠ a (start+k) := by omega
    by_cases hia : i.val = a (start+k)
    · simp [transposePositions, posPair, haval, hbval, hia]
      have hp := hpre (posOf t (b (start+k)))
      rw [hbval] at hp
      exact hp
    · by_cases hib : i.val = b (start+k)
      · simp [transposePositions, posPair, haval, hbval, hia, hib, hneBA]
        have hp := hpre (posOf t (a (start+k)))
        rw [haval] at hp
        exact hp
      · simp [transposePositions, posPair, haval, hbval, hia, hib]
        exact hpre i


theorem chainCovers_intervalMap_model
    (t : Nat) (u : PermutationData t) (model : Nat → Nat → Nat)
    (a b : Nat → Nat) (count start : Nat)
    (ha : ∀ k < count, a (start+k) < size t)
    (hb : ∀ k < count, b (start+k) < size t)
    (hpos : ∀ k < count, a (start+k) < b (start+k))
    (hinit : ∀ i : Pos t, (u i).val = model 0 i.val)
    (hstep : ∀ k < count, ∀ pos < size t,
      model (k+1) pos =
        (if pos = a (start+k) then model k (b (start+k))
        else if pos = b (start+k) then model k (a (start+k))
        else model k pos))
    (hcover : ∀ k < count,
      model k (a (start+k)) < model k (b (start+k)) ∧
      (∀ q, a (start+k) < q → q < b (start+k) →
        model k q < model k (a (start+k)) ∨
        model k (b (start+k)) < model k q)) :
    ∀ k ≤ count, ChainCovers t u
      (intervalMap k start (fun j => posPair t (a j) (b j))) := by
  have hstate : ∀ k ≤ count, ∀ i : Pos t,
      ((applyTranspositions t u
        (intervalMap k start (fun j => posPair t (a j) (b j)))) i).val =
        model k i.val :=
    applyTranspositions_intervalMap_model t u model a b count start ha hb hpos hinit hstep
  intro k hk
  induction k with
  | zero => simp [intervalMap, ChainCovers]
  | succ k ih =>
    have hkc : k < count := by omega
    rw [intervalMap_succ_append, chainCovers_append]
    constructor
    · exact ih (Nat.le_of_lt hkc)
    · let uk : PermutationData t := applyTranspositions t u
        (intervalMap k start (fun j => posPair t (a j) (b j)))
      have hstatek : ∀ i : Pos t, (uk i).val = model k i.val := hstate k (Nat.le_of_lt hkc)
      have haval : (posOf t (a (start+k))).val = a (start+k) :=
        posOf_val_of_lt t _ (ha k hkc)
      have hbval : (posOf t (b (start+k))).val = b (start+k) :=
        posOf_val_of_lt t _ (hb k hkc)
      have hc := hcover k hkc
      have hsingle : ChainCovers t uk [posPair t (a (start+k)) (b (start+k))] := by
        constructor
        · constructor
          · rw [haval, hbval]
            exact hpos k hkc
          · constructor
            · rw [hstatek, hstatek, haval, hbval]
              exact hc.1
            · intro q hqa hqb
              rw [haval] at hqa
              rw [hbval] at hqb
              rw [hstatek q, hstatek (posOf t (a (start+k))),
                hstatek (posOf t (b (start+k))), haval, hbval]
              exact hc.2 q.val hqa hqb
        · trivial
      simpa [uk, applyTranspositions] using hsingle

end KLGenusZeroFamily
