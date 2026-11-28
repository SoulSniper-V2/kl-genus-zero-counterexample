import Mathlib.Tactic
import KLGenusZeroFamily.Connectivity
import KLGenusZeroFamily.Permutations

/-!
# Universal relative cycle count

This module proves correctness of the executable inverse permutation scan and
then analyzes the explicit cycles of `familyRelative`.
-/

namespace KLGenusZeroFamily

theorem permutationData_injective {t : Nat} {p : PermutationData t}
    (hp : IsPermutationAt t p) : Function.Injective p := by
  intro i j hij
  apply Fin.ext
  exact hp i j (congrArg Fin.val hij)

theorem permutationData_surjective {t : Nat} {p : PermutationData t}
    (hp : IsPermutationAt t p) : Function.Surjective p :=
  Finite.injective_iff_surjective.mp (permutationData_injective hp)

theorem findPosition_spec {t : Nat} {p : PermutationData t}
    (hp : IsPermutationAt t p) (v : Pos t) :
    (p (findPosition t p v)).val = v.val := by
  obtain ⟨u, hu⟩ := permutationData_surjective hp v
  have hex : ∃ i, i ∈ positions t ∧ ((p i).val == v.val) := by
    refine ⟨u, List.mem_finRange u, ?_⟩
    simp [hu]
  have hsom : ((positions t).find? (fun i => (p i).val == v.val)).isSome :=
    List.find?_isSome.mpr hex
  unfold findPosition
  cases hfind : (positions t).find? (fun i => (p i).val == v.val) with
  | none =>
    rw [hfind] at hsom
    simp at hsom
  | some z =>
    have hz := List.find?_some hfind
    simpa using hz

theorem inversePerm_spec {t : Nat} {p : PermutationData t}
    (hp : IsPermutationAt t p) (v : Pos t) :
    (p (inversePerm t p v)).val = v.val :=
  findPosition_spec hp v

theorem inversePerm_eq_of_maps_to {t : Nat} {p : PermutationData t}
    (hp : IsPermutationAt t p) (v q : Pos t)
    (h : (p q).val = v.val) :
    inversePerm t p v = q := by
  have hq : (p (inversePerm t p v)).val = (p q).val := by
    rw [inversePerm_spec hp v, h]
  have hinj := permutationData_injective hp
  exact hinj (Fin.ext hq)

theorem familyRelative_eq_of_x_eq_w {t : Nat} (i q : Pos t)
    (h : ((xFun t) q).val = ((wFun t) i).val) :
    familyRelative t i = q := by
  unfold familyRelative relativePerm composePerm
  exact inversePerm_eq_of_maps_to (x_isPermutation_all t) ((wFun t) i) q h


theorem posOf_val_of_lt (t k : Nat) (hk : k < size t) :
    (posOf t k).val = k := by
  simp [posOf, Nat.mod_eq_of_lt hk]

theorem familyRelative_posOf_eq {t i q : Nat}
    (hi : i < size t) (hq : q < size t)
    (h : xNatEntry t q = wNatEntry t i) :
    familyRelative t (posOf t i) = posOf t q := by
  apply familyRelative_eq_of_x_eq_w
  simp [xFun, wFun, posOf_val_of_lt t i hi, posOf_val_of_lt t q hq, h]

/-- Forward small transposition in the relative permutation. -/
theorem familyRelative_small_forward (t i : Nat) (ht : t ≠ 0) (hi : i < t - 1) :
    familyRelative t (posOf t i) = posOf t (3*t-2-i) := by
  have hiS : i < size t := by unfold size; omega
  have hqS : 3*t-2-i < size t := by unfold size; omega
  apply familyRelative_posOf_eq hiS hqS
  unfold size at hiS hqS
  simp only [xNatEntry, wNatEntry, ht, ↓reduceIte]
  split_ifs <;> omega


/-- Reverse small transposition in the relative permutation. -/
theorem familyRelative_small_reverse (t i : Nat) (ht : t ≠ 0) (hi : i < t - 1) :
    familyRelative t (posOf t (3*t-2-i)) = posOf t i := by
  have hiS : 3*t-2-i < size t := by unfold size; omega
  have hqS : i < size t := by unfold size; omega
  apply familyRelative_posOf_eq hiS hqS
  unfold size at hiS hqS
  simp only [xNatEntry, wNatEntry, ht, ↓reduceIte]
  split_ifs <;> omega

/-- Successor step along the long relative cycle. -/
theorem familyRelative_big_step (t i : Nat) (ht : t ≠ 0)
    (hi1 : t - 1 ≤ i) (hi2 : i < 2*t - 2) :
    familyRelative t (posOf t i) = posOf t (i+1) := by
  have hiS : i < size t := by unfold size; omega
  have hqS : i+1 < size t := by unfold size; omega
  apply familyRelative_posOf_eq hiS hqS
  unfold size at hiS hqS
  simp only [xNatEntry, wNatEntry, ht, ↓reduceIte]
  split_ifs <;> omega

/-- The last variable-block point of the long cycle returns to `t-1`. -/
theorem familyRelative_central_to_bigstart (t : Nat) (ht : t ≠ 0) :
    familyRelative t (posOf t (2*t-1)) = posOf t (t-1) := by
  have hiS : 2*t-1 < size t := by unfold size; omega
  have hqS : t-1 < size t := by unfold size; omega
  apply familyRelative_posOf_eq hiS hqS
  unfold size at hiS hqS
  simp only [xNatEntry, wNatEntry, ht, ↓reduceIte]
  split_ifs <;> omega

/-- The `M+4` point of the long cycle moves to the central position. -/
theorem familyRelative_Mp4_to_center (t : Nat) (ht : t ≠ 0) :
    familyRelative t (posOf t (3*t+5)) = posOf t (2*t-1) := by
  have hiS : 3*t+5 < size t := by unfold size; omega
  have hqS : 2*t-1 < size t := by unfold size; omega
  apply familyRelative_posOf_eq hiS hqS
  unfold size at hiS hqS
  simp only [xNatEntry, wNatEntry, ht, ↓reduceIte]
  split_ifs <;> omega



/-- Lower endpoint value in the fixed suffix, expressed by its suffix offset. -/
theorem xNatEntry_suffix_offset (t k : Nat) (ht : t ≠ 0) (hk : k < 8) :
    xNatEntry t (3*t-1+k) = nthD [1,0,3*t+6,t+6,t+5,t+4,3,t+7] k 0 := by
  have h1 : ¬ 3*t-1+k < t := by omega
  have h2 : ¬ 3*t-1+k < 2*t - 1 := by omega
  have h3 : ¬ 3*t-1+k = 2*t - 1 := by omega
  have h4 : ¬ 3*t-1+k < 3*t - 1 := by omega
  rw [xNatEntry_eq_suffix ht h1 h2 h3 h4]
  have hsub : 3*t-1+k - (3*t - 1) = k := by omega
  rw [hsub]

theorem xNatEntry_M (t : Nat) (ht : t ≠ 0) :
    xNatEntry t (3*t+1) = 3*t+6 := by
  have heq : 3*t+1 = 3*t-1+2 := by omega
  rw [heq, xNatEntry_suffix_offset t 2 ht (by omega)]
  simp [nthD]

theorem xNatEntry_Mp1 (t : Nat) (ht : t ≠ 0) :
    xNatEntry t (3*t+2) = t+6 := by
  have heq : 3*t+2 = 3*t-1+3 := by omega
  rw [heq, xNatEntry_suffix_offset t 3 ht (by omega)]
  simp [nthD]

theorem xNatEntry_Mp2 (t : Nat) (ht : t ≠ 0) :
    xNatEntry t (3*t+3) = t+5 := by
  have heq : 3*t+3 = 3*t-1+4 := by omega
  rw [heq, xNatEntry_suffix_offset t 4 ht (by omega)]
  simp [nthD]

theorem xNatEntry_Mp3 (t : Nat) (ht : t ≠ 0) :
    xNatEntry t (3*t+4) = t+4 := by
  have heq : 3*t+4 = 3*t-1+5 := by omega
  rw [heq, xNatEntry_suffix_offset t 5 ht (by omega)]
  simp [nthD]

theorem xNatEntry_Mp4 (t : Nat) (ht : t ≠ 0) :
    xNatEntry t (3*t+5) = 3 := by
  have heq : 3*t+5 = 3*t-1+6 := by omega
  rw [heq, xNatEntry_suffix_offset t 6 ht (by omega)]
  simp [nthD]

theorem xNatEntry_Mp5 (t : Nat) (ht : t ≠ 0) :
    xNatEntry t (3*t+6) = t+7 := by
  have heq : 3*t+6 = 3*t-1+7 := by omega
  rw [heq, xNatEntry_suffix_offset t 7 ht (by omega)]
  simp [nthD]

theorem xNatEntry_Mm2 (t : Nat) (ht : t ≠ 0) :
    xNatEntry t (3*t-1) = 1 := by
  have heq : 3*t-1 = 3*t-1+0 := by omega
  rw [heq, xNatEntry_suffix_offset t 0 ht (by omega)]
  simp [nthD]

theorem xNatEntry_Mm1 (t : Nat) (ht : t ≠ 0) :
    xNatEntry t (3*t) = 0 := by
  have heq : 3*t = 3*t-1+1 := by omega
  rw [heq, xNatEntry_suffix_offset t 1 ht (by omega)]
  simp [nthD]



/-- The central variable-block point enters the fixed suffix. -/
theorem familyRelative_h_to_M (t : Nat) (ht : t ≠ 0) :
    familyRelative t (posOf t (2*t-2)) = posOf t (3*t+1) := by
  have hiS : 2*t-2 < size t := by unfold size; omega
  have hqS : 3*t+1 < size t := by unfold size; omega
  apply familyRelative_posOf_eq hiS hqS
  rw [xNatEntry_M t ht]
  simp only [wNatEntry, ht, ↓reduceIte]
  split_ifs <;> omega

/-- `M` advances to `M+1` in the long relative cycle. -/
theorem familyRelative_M_to_Mp1 (t : Nat) (ht : t ≠ 0) :
    familyRelative t (posOf t (3*t+1)) = posOf t (3*t+2) := by
  have hiS : 3*t+1 < size t := by unfold size; omega
  have hqS : 3*t+2 < size t := by unfold size; omega
  apply familyRelative_posOf_eq hiS hqS
  rw [xNatEntry_Mp1 t ht]
  simp only [wNatEntry, ht, ↓reduceIte]
  split_ifs <;> omega

/-- `M+1` jumps to `M+5` in the long relative cycle. -/
theorem familyRelative_Mp1_to_Mp5 (t : Nat) (ht : t ≠ 0) :
    familyRelative t (posOf t (3*t+2)) = posOf t (3*t+6) := by
  have hiS : 3*t+2 < size t := by unfold size; omega
  have hqS : 3*t+6 < size t := by unfold size; omega
  apply familyRelative_posOf_eq hiS hqS
  rw [xNatEntry_Mp5 t ht]
  simp only [wNatEntry, ht, ↓reduceIte]
  split_ifs <;> omega

/-- `M+5` falls back to `M+4` in the long relative cycle. -/
theorem familyRelative_Mp5_to_Mp4 (t : Nat) (ht : t ≠ 0) :
    familyRelative t (posOf t (3*t+6)) = posOf t (3*t+5) := by
  have hiS : 3*t+6 < size t := by unfold size; omega
  have hqS : 3*t+5 < size t := by unfold size; omega
  apply familyRelative_posOf_eq hiS hqS
  rw [xNatEntry_Mp4 t ht]
  simp only [wNatEntry, ht, ↓reduceIte]
  split_ifs <;> omega

/-- First fixed suffix transposition, forward direction. -/
theorem familyRelative_suffixA_forward (t : Nat) (ht : t ≠ 0) :
    familyRelative t (posOf t (3*t-1)) = posOf t (3*t+4) := by
  have hiS : 3*t-1 < size t := by unfold size; omega
  have hqS : 3*t+4 < size t := by unfold size; omega
  apply familyRelative_posOf_eq hiS hqS
  rw [xNatEntry_Mp3 t ht]
  simp only [wNatEntry, ht, ↓reduceIte]
  split_ifs <;> omega

/-- First fixed suffix transposition, reverse direction. -/
theorem familyRelative_suffixA_reverse (t : Nat) (ht : t ≠ 0) :
    familyRelative t (posOf t (3*t+4)) = posOf t (3*t-1) := by
  have hiS : 3*t+4 < size t := by unfold size; omega
  have hqS : 3*t-1 < size t := by unfold size; omega
  apply familyRelative_posOf_eq hiS hqS
  rw [xNatEntry_Mm2 t ht]
  simp only [wNatEntry, ht, ↓reduceIte]
  split_ifs <;> omega

/-- Second fixed suffix transposition, forward direction. -/
theorem familyRelative_suffixB_forward (t : Nat) (ht : t ≠ 0) :
    familyRelative t (posOf t (3*t)) = posOf t (3*t+3) := by
  have hiS : 3*t < size t := by unfold size; omega
  have hqS : 3*t+3 < size t := by unfold size; omega
  apply familyRelative_posOf_eq hiS hqS
  rw [xNatEntry_Mp2 t ht]
  simp only [wNatEntry, ht, ↓reduceIte]
  split_ifs <;> omega

/-- Second fixed suffix transposition, reverse direction. -/
theorem familyRelative_suffixB_reverse (t : Nat) (ht : t ≠ 0) :
    familyRelative t (posOf t (3*t+3)) = posOf t (3*t) := by
  have hiS : 3*t+3 < size t := by unfold size; omega
  have hqS : 3*t < size t := by unfold size; omega
  apply familyRelative_posOf_eq hiS hqS
  rw [xNatEntry_Mm1 t ht]
  simp only [wNatEntry, ht, ↓reduceIte]
  split_ifs <;> omega



/-- The numeric scan order agrees with the finite-position scan order. -/
theorem range_map_posOf_eq_positions (t : Nat) :
    (List.range (size t)).map (posOf t) = positions t := by
  apply List.ext_getElem
  · simp [positions]
  · intro i hi1 hi2
    apply Fin.ext
    simp [positions, posOf, Nat.mod_eq_of_lt (by simpa using hi1)]



/-- Once the orbit scan returns to its start with a nonempty accumulator,
it stops, independently of the remaining fuel. -/
theorem orbitListAux_at_start {t : Nat} (p : PermutationData t) (start : Pos t)
    (fuel : Nat) (acc : List (Pos t)) (hacc : acc ≠ []) :
    orbitListAux t p start fuel start acc = acc.reverse := by
  cases fuel with
  | zero => simp [orbitListAux]
  | succ m =>
    simp [orbitListAux, hacc]

/-- The executable orbit scan on a two-cycle. -/
theorem orbitList_two_cycle {t : Nat} (p : PermutationData t) (a b : Pos t)
    (hab : a ≠ b) (hpa : p a = b) (hpb : p b = a) (hn : 2 ≤ size t) :
    orbitList t p a = [a,b] := by
  unfold orbitList
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have hm' : size t = (m+1)+1 := by omega
  rw [hm']
  have hbaval : ¬ b.val = a.val := by
    intro hv
    exact hab (Fin.ext hv).symm
  simp [orbitListAux, hpa, hpb, hbaval]
  rw [orbitListAux_at_start p a m [b,a] (by simp)]
  simp



/-- A finite forward path whose final edge returns to `start`. -/
def IsOrbitPath {t : Nat} (p : PermutationData t) (start : Pos t) :
    List (Pos t) → Prop
  | [] => True
  | [z] => p z = start
  | z :: y :: zs => p z = y ∧ IsOrbitPath p start (y :: zs)

/-- Correctness of the executable orbit scan on a finite forward path.
The accumulator is already reversed, so the final output is the previously
scanned prefix followed by the remaining path. -/
theorem orbitListAux_scan_path {t : Nat} (p : PermutationData t) (start : Pos t) :
    ∀ (rem : List (Pos t)) (acc : List (Pos t)) (fuel : Nat),
      IsOrbitPath p start rem →
      rem ≠ [] →
      start ∉ rem.tail →
      (rem.head? = some start → acc = []) →
      rem.length ≤ fuel →
      orbitListAux t p start fuel ((rem.head?).getD start) acc = acc.reverse ++ rem
  | [], acc, fuel, hpath, hne, hnotail, hhead, hfuel => by
      exact False.elim (hne rfl)
  | [z], acc, fuel, hpath, hne, hnotail, hhead, hfuel => by
      have hfuelpos : 0 < fuel := by
        have hlen : 1 ≤ fuel := by simpa using hfuel
        omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hfuelpos)
      have hcond : ¬ (z.val = start.val ∧ ¬acc = []) := by
        rintro ⟨hzv, haccne⟩
        by_cases hzs : z = start
        · subst z
          have hacc : acc = [] := hhead rfl
          exact haccne hacc
        · exact hzs (Fin.ext hzv)
      change p z = start at hpath
      simp [orbitListAux, hcond, hpath]
      rw [orbitListAux_at_start p start m (z :: acc) (by simp)]
      simp
  | z :: y :: zs, acc, fuel, hpath, hne, hnotail, hhead, hfuel => by
      have hfuelpos : 0 < fuel := by
        have hlen := hfuel
        simp at hlen
        omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hfuelpos)
      obtain ⟨hznext, hpath_tail⟩ := hpath
      have hcond : ¬ (z.val = start.val ∧ ¬acc = []) := by
        rintro ⟨hzv, haccne⟩
        by_cases hzs : z = start
        · subst z
          have hacc : acc = [] := hhead rfl
          exact haccne hacc
        · exact hzs (Fin.ext hzv)
      simp [orbitListAux, hcond, hznext]
      have hnotail_tail : start ∉ (y :: zs).tail := by
        have hnot : start ∉ y :: zs := hnotail
        simp at hnot
        exact hnot.2
      have hhead_tail : (y :: zs).head? = some start → z :: acc = [] := by
        intro hy
        have hyne : y ≠ start := by
          have hnot : start ∉ y :: zs := hnotail
          simp at hnot
          exact fun hy => hnot.1 hy.symm
        exact False.elim (hyne (by simpa using hy))
      have hfuel_tail : (y :: zs).length ≤ m := by
        have hlen := hfuel
        simp at hlen ⊢
        omega
      have hrec := orbitListAux_scan_path p start (y :: zs) (z :: acc) m
        hpath_tail (by simp) hnotail_tail hhead_tail hfuel_tail
      simpa [List.reverse_cons, List.append_assoc] using hrec

/-- Correctness of the executable orbit scan on a full simple cycle. -/
theorem orbitList_scan_path {t : Nat} (p : PermutationData t) (start : Pos t)
    (cyc : List (Pos t)) (hheadcyc : cyc.head? = some start)
    (hpath : IsOrbitPath p start cyc) (hnotail : start ∉ cyc.tail)
    (hfuel : cyc.length ≤ size t) :
    orbitList t p start = cyc := by
  unfold orbitList
  cases cyc with
  | nil => simp at hheadcyc
  | cons z zs =>
    have hz : z = start := by simpa using hheadcyc
    subst z
    simpa using orbitListAux_scan_path p start (start :: zs) [] (size t)
      hpath (by simp) hnotail (by intro; rfl) hfuel



theorem posOf_ne_of_nat_ne {t a b : Nat} (ha : a < size t) (hb : b < size t)
    (hab : a ≠ b) : posOf t a ≠ posOf t b := by
  intro h
  apply hab
  have hv := congrArg Fin.val h
  simpa [posOf_val_of_lt t a ha, posOf_val_of_lt t b hb] using hv

/-- Orbit scan of a small transposition. -/
theorem orbitList_familyRelative_small (t i : Nat) (ht : t ≠ 0) (hi : i < t - 1) :
    orbitList t (familyRelative t) (posOf t i) =
      [posOf t i, posOf t (3*t-2-i)] := by
  have hiS : i < size t := by unfold size; omega
  have hqS : 3*t-2-i < size t := by unfold size; omega
  apply orbitList_two_cycle
  · exact posOf_ne_of_nat_ne hiS hqS (by omega)
  · exact familyRelative_small_forward t i ht hi
  · exact familyRelative_small_reverse t i ht hi
  · unfold size; omega

/-- Orbit scan of the first fixed suffix transposition. -/
theorem orbitList_familyRelative_suffixA (t : Nat) (ht : t ≠ 0) :
    orbitList t (familyRelative t) (posOf t (3*t-1)) =
      [posOf t (3*t-1), posOf t (3*t+4)] := by
  have haS : 3*t-1 < size t := by unfold size; omega
  have hbS : 3*t+4 < size t := by unfold size; omega
  apply orbitList_two_cycle
  · exact posOf_ne_of_nat_ne haS hbS (by omega)
  · exact familyRelative_suffixA_forward t ht
  · exact familyRelative_suffixA_reverse t ht
  · unfold size; omega

/-- Orbit scan of the second fixed suffix transposition. -/
theorem orbitList_familyRelative_suffixB (t : Nat) (ht : t ≠ 0) :
    orbitList t (familyRelative t) (posOf t (3*t)) =
      [posOf t (3*t), posOf t (3*t+3)] := by
  have haS : 3*t < size t := by unfold size; omega
  have hbS : 3*t+3 < size t := by unfold size; omega
  apply orbitList_two_cycle
  · exact posOf_ne_of_nat_ne haS hbS (by omega)
  · exact familyRelative_suffixB_forward t ht
  · exact familyRelative_suffixB_reverse t ht
  · unfold size; omega



/-- Variable-length initial segment of the long relative cycle. -/
def bigVariableAux (t cur : Nat) : Nat → List (Pos t)
  | 0 => []
  | k+1 => posOf t cur :: bigVariableAux t (cur+1) k

/-- Fixed tail of the long relative cycle. -/
def bigFixedTail (t : Nat) : List (Pos t) :=
  [posOf t (3*t+1), posOf t (3*t+2), posOf t (3*t+6),
   posOf t (3*t+5), posOf t (2*t-1)]

/-- Explicit long relative cycle in forward iteration order. -/
def bigCyclePositions (t : Nat) : List (Pos t) :=
  bigVariableAux t (t-1) t ++ bigFixedTail t

theorem isOrbitPath_bigFixedTail (t : Nat) (ht : t ≠ 0) :
    IsOrbitPath (familyRelative t) (posOf t (t-1)) (bigFixedTail t) := by
  unfold bigFixedTail IsOrbitPath
  refine ⟨familyRelative_M_to_Mp1 t ht,
    ⟨familyRelative_Mp1_to_Mp5 t ht,
    ⟨familyRelative_Mp5_to_Mp4 t ht,
    ⟨familyRelative_Mp4_to_center t ht,
      familyRelative_central_to_bigstart t ht⟩⟩⟩⟩

theorem isOrbitPath_bigVariableAux_append (t : Nat) (ht : t ≠ 0) :
    ∀ (count cur : Nat), cur + count = 2*t - 1 → t - 1 ≤ cur →
      IsOrbitPath (familyRelative t) (posOf t (t-1))
        (bigVariableAux t cur count ++ bigFixedTail t)
  | 0, cur, hsum, hlo => by
      simp [bigVariableAux, isOrbitPath_bigFixedTail t ht]
  | count+1, cur, hsum, hlo => by
      cases count with
      | zero =>
        have hcur : cur = 2*t - 2 := by omega
        subst cur
        simp [bigVariableAux]
        constructor
        · exact familyRelative_h_to_M t ht
        · exact isOrbitPath_bigFixedTail t ht
      | succ count' =>
        have hstep : familyRelative t (posOf t cur) = posOf t (cur+1) := by
          apply familyRelative_big_step t cur ht
          · omega
          · omega
        have hnextsum : cur + 1 + (count'+1) = 2*t - 1 := by omega
        have ih := isOrbitPath_bigVariableAux_append t ht (count'+1) (cur+1) hnextsum (by omega)
        simp [bigVariableAux]
        constructor
        · exact hstep
        · exact ih

theorem isOrbitPath_bigCycle (t : Nat) (ht : t ≠ 0) :
    IsOrbitPath (familyRelative t) (posOf t (t-1)) (bigCyclePositions t) := by
  unfold bigCyclePositions
  exact isOrbitPath_bigVariableAux_append t ht t (t-1) (by omega) (by omega)



theorem length_bigVariableAux (t cur count : Nat) :
    (bigVariableAux t cur count).length = count := by
  induction count generalizing cur with
  | zero => simp [bigVariableAux]
  | succ k ih => simp [bigVariableAux, ih]

theorem length_bigCyclePositions (t : Nat) :
    (bigCyclePositions t).length = t + 5 := by
  simp [bigCyclePositions, bigFixedTail, length_bigVariableAux]

theorem mem_bigVariableAux {t cur count : Nat} {z : Pos t} :
    z ∈ bigVariableAux t cur count →
      ∃ k, k < count ∧ z = posOf t (cur+k) := by
  induction count generalizing cur with
  | zero =>
      simp [bigVariableAux]
  | succ n ih =>
      simp only [bigVariableAux, List.mem_cons]
      intro hz
      cases hz with
      | inl hz0 =>
          exact ⟨0, Nat.succ_pos n, hz0⟩
      | inr hztail =>
          obtain ⟨k, hk, hzpos⟩ := ih hztail
          refine ⟨k+1, by omega, ?_⟩
          rw [hzpos]
          congr 1
          omega

theorem bigCyclePositions_eq_cons (t : Nat) (ht : t ≠ 0) :
    bigCyclePositions t =
      posOf t (t-1) :: (bigVariableAux t t (t-1) ++ bigFixedTail t) := by
  cases t with
  | zero => contradiction
  | succ u =>
      simp [bigCyclePositions, bigVariableAux]

theorem posOf_start_not_mem_bigVariable_tail (t : Nat) (ht : t ≠ 0) :
    posOf t (t-1) ∉ bigVariableAux t t (t-1) := by
  intro hz
  obtain ⟨k, hk, hzpos⟩ := mem_bigVariableAux hz
  have hkS : t+k < size t := by unfold size; omega
  have hstartS : t-1 < size t := by unfold size; omega
  have hne : posOf t (t-1) ≠ posOf t (t+k) :=
    posOf_ne_of_nat_ne hstartS hkS (by omega)
  exact hne (by rw [hzpos])

theorem posOf_start_not_mem_bigFixedTail (t : Nat) (ht : t ≠ 0) :
    posOf t (t-1) ∉ bigFixedTail t := by
  have hstartS : t-1 < size t := by unfold size; omega
  have h1 : 3*t+1 < size t := by unfold size; omega
  have h2 : 3*t+2 < size t := by unfold size; omega
  have h3 : 3*t+6 < size t := by unfold size; omega
  have h4 : 3*t+5 < size t := by unfold size; omega
  have h5 : 2*t-1 < size t := by unfold size; omega
  simp [bigFixedTail]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact posOf_ne_of_nat_ne hstartS h1 (by omega)
  · exact posOf_ne_of_nat_ne hstartS h2 (by omega)
  · exact posOf_ne_of_nat_ne hstartS h3 (by omega)
  · exact posOf_ne_of_nat_ne hstartS h4 (by omega)
  · exact posOf_ne_of_nat_ne hstartS h5 (by omega)

theorem posOf_start_not_mem_bigCycle_tail (t : Nat) (ht : t ≠ 0) :
    posOf t (t-1) ∉ (bigCyclePositions t).tail := by
  rw [bigCyclePositions_eq_cons t ht]
  simp
  exact ⟨posOf_start_not_mem_bigVariable_tail t ht,
    posOf_start_not_mem_bigFixedTail t ht⟩

/-- Orbit scan of the explicit long relative cycle. -/
theorem orbitList_familyRelative_big (t : Nat) (ht : t ≠ 0) :
    orbitList t (familyRelative t) (posOf t (t-1)) = bigCyclePositions t := by
  apply orbitList_scan_path
  · rw [bigCyclePositions_eq_cons t ht]
    simp
  · exact isOrbitPath_bigCycle t ht
  · exact posOf_start_not_mem_bigCycle_tail t ht
  · rw [length_bigCyclePositions]
    unfold size
    omega



theorem nthD_set_true {t : Nat} (visited : List Bool) (a v : Pos t)
    (hl : visited.length = size t) :
    nthD (visited.set a.val true) v.val false = true ↔
      a = v ∨ nthD visited v.val false = true := by
  have hv : v.val < visited.length := by simp [hl, v.isLt]
  have hvs : v.val < (visited.set a.val true).length := by simp [hv]
  rw [nthD_eq_getElem _ _ _ hvs, nthD_eq_getElem _ _ _ hv]
  rw [List.getElem_set]
  by_cases h : a = v
  · subst a
    simp
  · have hval : ¬ a.val = v.val := by
      intro hvaleq
      exact h (Fin.ext hvaleq)
    simp [hval, h, or_comm]

theorem markMany_length {t : Nat} (visited : List Bool) (orb : List (Pos t)) :
    (markMany visited orb).length = visited.length := by
  induction orb generalizing visited with
  | nil => simp [markMany]
  | cons a is ih => simp [markMany, ih]

theorem markMany_correct {t : Nat} (visited : List Bool) (orb : List (Pos t))
    (hl : visited.length = size t) (v : Pos t) :
    nthD (markMany visited orb) v.val false = true ↔
      nthD visited v.val false = true ∨ ∃ i, i ∈ orb ∧ i = v := by
  induction orb generalizing visited with
  | nil =>
      simp [markMany]
  | cons a is ih =>
      simp only [markMany, List.mem_cons]
      have hlen : (visited.set a.val true).length = size t := by simp [hl]
      rw [ih (visited.set a.val true) hlen]
      rw [nthD_set_true visited a v hl]
      constructor
      · intro h
        cases h with
        | inl hv =>
            cases hv with
            | inl hav =>
                subst a
                exact Or.inr ⟨v, Or.inl rfl, rfl⟩
            | inr hold => exact Or.inl hold
        | inr ht =>
            obtain ⟨i, hi, hiv⟩ := ht
            exact Or.inr ⟨i, Or.inr hi, hiv⟩
      · intro h
        cases h with
        | inl hold =>
            exact Or.inl (Or.inr hold)
        | inr hex =>
            obtain ⟨i, hi, hiv⟩ := hex
            cases hi with
            | inl hia =>
                subst i
                subst a
                exact Or.inl (Or.inl rfl)
            | inr hiis =>
                exact Or.inr ⟨i, hiis, hiv⟩



/-- The small transposition cycle indexed by `i`. -/
def smallCycle (t i : Nat) : List (Pos t) :=
  [posOf t i, posOf t (3*t-2-i)]

/-- Supports of the first `m` small transpositions. -/
def smallSupport (t m : Nat) : List (Pos t) :=
  (List.range m).flatMap (smallCycle t)

/-- The first `m` small transposition cycles in scan order. -/
def smallCycles (t m : Nat) : List (List (Pos t)) :=
  (List.range m).map (smallCycle t)

theorem posOf_mem_bigVariableAux (t cur count k : Nat) (hk : k < count) :
    posOf t (cur+k) ∈ bigVariableAux t cur count := by
  induction count generalizing cur k with
  | zero => omega
  | succ n ih =>
      simp only [bigVariableAux, List.mem_cons]
      cases k with
      | zero => exact Or.inl rfl
      | succ k' =>
          right
          have hk' : k' < n := by omega
          have hmem := ih (cur+1) k' hk'
          convert hmem using 2
          omega

theorem posOf_mem_bigCycle_low (t v : Nat) (ht : t ≠ 0)
    (hv1 : t - 1 ≤ v) (hv2 : v < 2*t) :
    posOf t v ∈ bigCyclePositions t := by
  unfold bigCyclePositions
  by_cases hv : v < 2*t - 1
  · apply List.mem_append_left
    let k := v - (t-1)
    have hk : k < t := by dsimp [k]; omega
    have hvEq : v = (t-1) + k := by dsimp [k]; omega
    rw [hvEq]
    exact posOf_mem_bigVariableAux t (t-1) t k hk
  · apply List.mem_append_right
    have hvEq : v = 2*t - 1 := by omega
    subst v
    simp [bigFixedTail]

theorem posOf_mem_bigCycle_fixed (t v : Nat)
    (hv : v = 3*t+1 ∨ v = 3*t+2 ∨ v = 3*t+6 ∨ v = 3*t+5 ∨ v = 2*t-1) :
    posOf t v ∈ bigCyclePositions t := by
  unfold bigCyclePositions
  apply List.mem_append_right
  simp [bigFixedTail]
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem mem_smallSupport_iff (t m v : Nat) (hm : m ≤ t - 1) (hv : v < size t) :
    posOf t v ∈ smallSupport t m ↔
      ∃ i, i < m ∧ (v = i ∨ v = 3*t-2-i) := by
  unfold smallSupport smallCycle
  rw [List.mem_flatMap]
  constructor
  · intro h
    obtain ⟨i, hi, hmem⟩ := h
    have him : i < m := by simpa using hi
    simp at hmem
    refine ⟨i, him, ?_⟩
    cases hmem with
    | inl h0 =>
        left
        have hvval := congrArg Fin.val h0
        have hiS : i < size t := by unfold size; omega
        simpa [posOf_val_of_lt t v hv, posOf_val_of_lt t i hiS] using hvval
    | inr h1 =>
        right
        have hqS : 3*t-2-i < size t := by unfold size; omega
        have hvval := congrArg Fin.val h1
        simpa [posOf_val_of_lt t v hv, posOf_val_of_lt t (3*t-2-i) hqS] using hvval
  · intro h
    obtain ⟨i, him, hvcase⟩ := h
    refine ⟨i, by simpa using him, ?_⟩
    cases hvcase with
    | inl hvi =>
        subst v
        simp
    | inr hvi =>
        subst v
        simp



/-- One step of the executable cycle scan. -/
def cycleScanStep (t : Nat) (p : PermutationData t)
    (state : List Bool × List (List (Pos t))) (i : Pos t) :
    List Bool × List (List (Pos t)) :=
  let visited := state.1
  let cycles := state.2
  if nthD visited i.val false then state
  else
    let orb := orbitList t p i
    (markMany visited orb, cycles ++ [orb])

/-- One scan step indexed numerically. -/
def cycleScanStepNat (t : Nat) (p : PermutationData t)
    (state : List Bool × List (List (Pos t))) (k : Nat) :
    List Bool × List (List (Pos t)) :=
  cycleScanStep t p state (posOf t k)

/-- Correctness invariant for the Boolean visited list relative to an explicit support list. -/
def VisitedInvariant (t : Nat) (visited : List Bool) (support : List (Pos t)) : Prop :=
  visited.length = size t ∧
    ∀ v : Pos t, nthD visited v.val false = true ↔ v ∈ support

theorem initial_visitedInvariant (t : Nat) :
    VisitedInvariant t (List.replicate (size t) false) [] := by
  constructor
  · simp
  · intro v
    constructor
    · intro hv
      have hl : v.val < (List.replicate (size t) false).length := by simp [v.isLt]
      rw [nthD_eq_getElem _ _ _ hl] at hv
      simp at hv
    · intro h
      simp at h

theorem cycleScanStep_skip {t : Nat} {p : PermutationData t}
    {state : List Bool × List (List (Pos t))} {support : List (Pos t)} {i : Pos t}
    (hinv : VisitedInvariant t state.1 support) (hi : i ∈ support) :
    cycleScanStep t p state i = state := by
  have htrue : nthD state.1 i.val false = true := (hinv.2 i).mpr hi
  simp [cycleScanStep, htrue]

theorem cycleScanStep_add_orbit {t : Nat} {p : PermutationData t}
    {state : List Bool × List (List (Pos t))} {support : List (Pos t)} {i : Pos t}
    {orb : List (Pos t)}
    (hinv : VisitedInvariant t state.1 support) (hi : i ∉ support)
    (horb : orbitList t p i = orb) :
    cycleScanStep t p state i = (markMany state.1 orb, state.2 ++ [orb]) ∧
      VisitedInvariant t (markMany state.1 orb) (support ++ orb) := by
  have hfalse : nthD state.1 i.val false = false := by
    cases hv : nthD state.1 i.val false with
    | true =>
        have : i ∈ support := (hinv.2 i).mp (by simpa using hv)
        exact False.elim (hi this)
    | false => rfl
  constructor
  · simp [cycleScanStep, hfalse, horb]
  · constructor
    · rw [markMany_length]
      exact hinv.1
    · intro v
      rw [markMany_correct state.1 orb hinv.1 v]
      constructor
      · intro h
        cases h with
        | inl hold =>
            have hvold : v ∈ support := (hinv.2 v).mp hold
            exact List.mem_append_left _ hvold
        | inr hnew =>
            obtain ⟨j, hj, hjv⟩ := hnew
            subst j
            exact List.mem_append_right _ hj
      · intro hmem
        cases List.mem_append.mp hmem with
        | inl hold =>
            exact Or.inl ((hinv.2 v).mpr hold)
        | inr hnew =>
            exact Or.inr ⟨v, hnew, rfl⟩

/-- Scanning a numeric interval whose positions are all already supported changes nothing. -/
theorem foldl_range'_skip {t : Nat} {p : PermutationData t}
    (state : List Bool × List (List (Pos t))) (support : List (Pos t))
    (hinv : VisitedInvariant t state.1 support) :
    ∀ (len a : Nat),
      (∀ k, k < len → posOf t (a+k) ∈ support) →
      (List.range' a len).foldl (cycleScanStepNat t p) state = state
  | 0, a => by
      intro hskip
      rfl
  | len+1, a => by
      intro hskip
      have h0 : posOf t a ∈ support := by
        simpa using hskip 0 (Nat.succ_pos len)
      rw [List.range'_succ]
      simp only [List.foldl_cons]
      change List.foldl (cycleScanStepNat t p) (cycleScanStep t p state (posOf t a)) (List.range' (a + 1) len) = state
      rw [cycleScanStep_skip hinv h0]
      apply foldl_range'_skip state support hinv len (a+1)
      intro k hk
      have hk' : k+1 < len+1 := by omega
      have hs := hskip (k+1) hk'
      convert hs using 2
      omega



theorem smallCycles_succ (t m : Nat) :
    smallCycles t (m+1) = smallCycles t m ++ [smallCycle t m] := by
  simp [smallCycles, List.range_succ]

theorem smallSupport_succ (t m : Nat) :
    smallSupport t (m+1) = smallSupport t m ++ smallCycle t m := by
  simp [smallSupport, List.range_succ]

theorem posOf_not_mem_smallSupport_rep (t m : Nat) (ht : t ≠ 0) (hm : m < t - 1) :
    posOf t m ∉ smallSupport t m := by
  intro hmem
  have hmle : m ≤ t - 1 := by omega
  have hv : m < size t := by unfold size; omega
  have hiff := (mem_smallSupport_iff t m m hmle hv).mp hmem
  obtain ⟨i, him, hcase⟩ := hiff
  omega

/-- Result of scanning the initial small-transposition representatives. -/
theorem foldl_small_phase (t : Nat) (ht : t ≠ 0) :
    ∀ m, m ≤ t - 1 →
      ∃ V,
        (List.range' 0 m).foldl (cycleScanStepNat t (familyRelative t))
          (List.replicate (size t) false, []) = (V, smallCycles t m) ∧
        VisitedInvariant t V (smallSupport t m)
  | 0, hm => by
      refine ⟨List.replicate (size t) false, ?_, initial_visitedInvariant t⟩
      simp [smallCycles]
  | m+1, hm => by
      have hmm : m ≤ t - 1 := by omega
      obtain ⟨V, hfold, hinv⟩ := foldl_small_phase t ht m hmm
      have hsplit : List.range' 0 (m+1) = List.range' 0 m ++ [m] := by
        have h := (List.range'_append_1 (s := 0) (m := m) (n := 1)).symm
        simpa using h
      rw [hsplit, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [hfold]
      have hm_lt : m < t - 1 := by omega
      have hnotmem := posOf_not_mem_smallSupport_rep t m ht hm_lt
      have horb := orbitList_familyRelative_small t m ht hm_lt
      have hstep := cycleScanStep_add_orbit (t:=t) (p:=familyRelative t)
        (state:=(V, smallCycles t m)) (support:=smallSupport t m)
        (i:=posOf t m) (orb:=smallCycle t m) hinv hnotmem horb
      refine ⟨markMany V (smallCycle t m), ?_, ?_⟩
      · change cycleScanStep t (familyRelative t) (V, smallCycles t m) (posOf t m) =
          (markMany V (smallCycle t m), smallCycles t (m+1))
        rw [hstep.1]
        simp [smallCycles_succ]
      · simpa [smallSupport_succ] using hstep.2



theorem posOf_nat_eq_of_eq {t a b : Nat} (ha : a < size t) (hb : b < size t)
    (h : posOf t a = posOf t b) : a = b := by
  have hv := congrArg Fin.val h
  simpa [posOf_val_of_lt t a ha, posOf_val_of_lt t b hb] using hv

theorem posOf_high_not_mem_bigVariable (t v : Nat) (ht : t ≠ 0)
    (hv : v < size t) (hhigh : 2*t - 1 < v) :
    posOf t v ∉ bigVariableAux t (t-1) t := by
  intro hmem
  obtain ⟨k, hk, hzpos⟩ := mem_bigVariableAux hmem
  have hkS : (t-1)+k < size t := by unfold size; omega
  have heq := posOf_nat_eq_of_eq hv hkS hzpos
  omega

theorem posOf_Mm2_not_mem_bigCycle (t : Nat) (ht : t ≠ 0) :
    posOf t (3*t-1) ∉ bigCyclePositions t := by
  have hv : 3*t-1 < size t := by unfold size; omega
  intro hmem
  unfold bigCyclePositions at hmem
  cases List.mem_append.mp hmem with
  | inl hvary =>
      exact posOf_high_not_mem_bigVariable t (3*t-1) ht hv (by omega) hvary
  | inr hfix =>
      simp [bigFixedTail] at hfix
      have hs : 3*t-1 < size t := by unfold size; omega
      rcases hfix with h | h | h | h | h
      · have hq : 3*t+1 < size t := by unfold size; omega
        exact (posOf_ne_of_nat_ne hs hq (by omega)) h
      · have hq : 3*t+2 < size t := by unfold size; omega
        exact (posOf_ne_of_nat_ne hs hq (by omega)) h
      · have hq : 3*t+6 < size t := by unfold size; omega
        exact (posOf_ne_of_nat_ne hs hq (by omega)) h
      · have hq : 3*t+5 < size t := by unfold size; omega
        exact (posOf_ne_of_nat_ne hs hq (by omega)) h
      · have hq : 2*t-1 < size t := by unfold size; omega
        exact (posOf_ne_of_nat_ne hs hq (by omega)) h

theorem posOf_Mm1_not_mem_bigCycle (t : Nat) (ht : t ≠ 0) :
    posOf t (3*t) ∉ bigCyclePositions t := by
  have hv : 3*t < size t := by unfold size; omega
  intro hmem
  unfold bigCyclePositions at hmem
  cases List.mem_append.mp hmem with
  | inl hvary =>
      exact posOf_high_not_mem_bigVariable t (3*t) ht hv (by omega) hvary
  | inr hfix =>
      simp [bigFixedTail] at hfix
      have hs : 3*t < size t := by unfold size; omega
      rcases hfix with h | h | h | h | h
      · have hq : 3*t+1 < size t := by unfold size; omega
        exact (posOf_ne_of_nat_ne hs hq (by omega)) h
      · have hq : 3*t+2 < size t := by unfold size; omega
        exact (posOf_ne_of_nat_ne hs hq (by omega)) h
      · have hq : 3*t+6 < size t := by unfold size; omega
        exact (posOf_ne_of_nat_ne hs hq (by omega)) h
      · have hq : 3*t+5 < size t := by unfold size; omega
        exact (posOf_ne_of_nat_ne hs hq (by omega)) h
      · have hq : 2*t-1 < size t := by unfold size; omega
        exact (posOf_ne_of_nat_ne hs hq (by omega)) h

theorem posOf_not_mem_smallSupport_high (t v m : Nat) (hm : m ≤ t - 1)
    (hv : v < size t) (hhigh : 3*t-2 < v) :
    posOf t v ∉ smallSupport t m := by
  intro hmem
  obtain ⟨i, him, hcase⟩ := (mem_smallSupport_iff t m v hm hv).mp hmem
  omega

theorem posOf_start_not_mem_smallSupport (t : Nat) (ht : t ≠ 0) :
    posOf t (t-1) ∉ smallSupport t (t-1) := by
  intro hmem
  have hv : t-1 < size t := by unfold size; omega
  obtain ⟨i, him, hcase⟩ :=
    (mem_smallSupport_iff t (t-1) (t-1) (by omega) hv).mp hmem
  omega



/-- Positions in the long middle interval are already supported after the
small cycles and the long cycle have been scanned. -/
theorem posOf_mem_smallbig_middle (t v : Nat) (ht : t ≠ 0)
    (hv1 : t ≤ v) (hv2 : v < 3*t - 1) :
    posOf t v ∈ smallSupport t (t-1) ++ bigCyclePositions t := by
  by_cases hlow : v < 2*t
  · apply List.mem_append_right
    exact posOf_mem_bigCycle_low t v ht (by omega) hlow
  · apply List.mem_append_left
    have hvS : v < size t := by unfold size; omega
    rw [mem_smallSupport_iff t (t-1) v (by omega) hvS]
    let i := 3*t - 2 - v
    refine ⟨i, ?_, Or.inr ?_⟩
    · dsimp [i]; omega
    · dsimp [i]; omega



/-- First fixed suffix transposition as a list in scan order. -/
def suffixCycleA (t : Nat) : List (Pos t) :=
  [posOf t (3*t-1), posOf t (3*t+4)]

/-- Second fixed suffix transposition as a list in scan order. -/
def suffixCycleB (t : Nat) : List (Pos t) :=
  [posOf t (3*t), posOf t (3*t+3)]

theorem posOf_mem_final_high (t v : Nat) (ht : t ≠ 0)
    (hv1 : 3*t + 1 ≤ v) (hv2 : v < size t) :
    posOf t v ∈ ((smallSupport t (t-1) ++ bigCyclePositions t) ++
      suffixCycleA t) ++ suffixCycleB t := by
  have hvcase : v = 3*t+1 ∨ v = 3*t+2 ∨ v = 3*t+3 ∨
      v = 3*t+4 ∨ v = 3*t+5 ∨ v = 3*t+6 := by
    unfold size at hv2
    omega
  rcases hvcase with rfl | rfl | rfl | rfl | rfl | rfl
  · apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    exact posOf_mem_bigCycle_fixed t (3*t+1) (Or.inl rfl)
  · apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    exact posOf_mem_bigCycle_fixed t (3*t+2) (Or.inr (Or.inl rfl))
  · apply List.mem_append_right
    simp [suffixCycleB]
  · apply List.mem_append_left
    apply List.mem_append_right
    simp [suffixCycleA]
  · apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    exact posOf_mem_bigCycle_fixed t (3*t+5) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    exact posOf_mem_bigCycle_fixed t (3*t+6) (Or.inr (Or.inr (Or.inl rfl)))

theorem posOf_Mm1_not_mem_suffixA (t : Nat) (ht : t ≠ 0) :
    posOf t (3*t) ∉ suffixCycleA t := by
  have hv : 3*t < size t := by unfold size; omega
  have h1 : 3*t-1 < size t := by unfold size; omega
  have h2 : 3*t+4 < size t := by unfold size; omega
  simp [suffixCycleA]
  exact ⟨posOf_ne_of_nat_ne hv h1 (by omega),
    posOf_ne_of_nat_ne hv h2 (by omega)⟩

theorem orbitList_familyRelative_suffixA_list (t : Nat) (ht : t ≠ 0) :
    orbitList t (familyRelative t) (posOf t (3*t-1)) = suffixCycleA t := by
  rw [suffixCycleA]
  exact orbitList_familyRelative_suffixA t ht

theorem orbitList_familyRelative_suffixB_list (t : Nat) (ht : t ≠ 0) :
    orbitList t (familyRelative t) (posOf t (3*t)) = suffixCycleB t := by
  rw [suffixCycleB]
  exact orbitList_familyRelative_suffixB t ht



theorem cyclesOf_eq_numeric_fold (t : Nat) (p : PermutationData t) :
    cyclesOf t p =
      ((List.range (size t)).foldl (cycleScanStepNat t p)
        (List.replicate (size t) false, [])).2 := by
  unfold cyclesOf
  change (((positions t).foldl (cycleScanStep t p)
    (List.replicate (size t) false, [])).2) = _
  rw [← range_map_posOf_eq_positions t]
  rw [List.foldl_map]
  rfl



theorem scan_range_concat_eq (t : Nat) (ht : t ≠ 0) :
    ((((List.range' 0 (t-1) ++ List.range' (t-1) 1) ++
      List.range' t (2*t-1)) ++ List.range' (3*t-1) 1) ++
      List.range' (3*t) 1) ++ List.range' (3*t+1) 6 =
    List.range' 0 (size t) := by
  have h1 := (List.range'_append_1 (s := 0) (m := t-1) (n := 1))
  have h1' : List.range' 0 (t-1) ++ List.range' (t-1) 1 = List.range' 0 t := by
    have hs : t - 1 + 1 = t := by omega
    simpa [hs] using h1
  have h2 := (List.range'_append_1 (s := 0) (m := t) (n := 2*t-1))
  have h2' : List.range' 0 t ++ List.range' t (2*t-1) = List.range' 0 (3*t-1) := by
    have hs : t + (2*t-1) = 3*t-1 := by omega
    simpa [hs] using h2
  have h3 := (List.range'_append_1 (s := 0) (m := 3*t-1) (n := 1))
  have h3' : List.range' 0 (3*t-1) ++ List.range' (3*t-1) 1 = List.range' 0 (3*t) := by
    have hs : 3*t-1 + 1 = 3*t := by omega
    simpa [hs] using h3
  have h4 := (List.range'_append_1 (s := 0) (m := 3*t) (n := 1))
  have h4' : List.range' 0 (3*t) ++ List.range' (3*t) 1 = List.range' 0 (3*t+1) := by
    simpa using h4
  have h5 := (List.range'_append_1 (s := 0) (m := 3*t+1) (n := 6))
  have h5' : List.range' 0 (3*t+1) ++ List.range' (3*t+1) 6 = List.range' 0 (size t) := by
    have hs : 3*t+1 + 6 = size t := by unfold size; omega
    simpa [hs] using h5
  rw [h1', h2', h3', h4', h5']



theorem posOf_Mm2_not_mem_smallbig (t : Nat) (ht : t ≠ 0) :
    posOf t (3*t-1) ∉ smallSupport t (t-1) ++ bigCyclePositions t := by
  have hv : 3*t-1 < size t := by unfold size; omega
  have hs := posOf_not_mem_smallSupport_high t (3*t-1) (t-1) (by omega) hv (by omega)
  have hb := posOf_Mm2_not_mem_bigCycle t ht
  simpa [List.mem_append] using And.intro hs hb

theorem posOf_Mm1_not_mem_smallbig (t : Nat) (ht : t ≠ 0) :
    posOf t (3*t) ∉ smallSupport t (t-1) ++ bigCyclePositions t := by
  have hv : 3*t < size t := by unfold size; omega
  have hs := posOf_not_mem_smallSupport_high t (3*t) (t-1) (by omega) hv (by omega)
  have hb := posOf_Mm1_not_mem_bigCycle t ht
  simpa [List.mem_append] using And.intro hs hb

/-- Scan through the small representatives and the long-cycle representative. -/
theorem foldl_small_big_phase (t : Nat) (ht : t ≠ 0) :
    ∃ V,
      (List.range' 0 (t-1) ++ List.range' (t-1) 1).foldl
        (cycleScanStepNat t (familyRelative t))
        (List.replicate (size t) false, []) =
        (V, smallCycles t (t-1) ++ [bigCyclePositions t]) ∧
      VisitedInvariant t V (smallSupport t (t-1) ++ bigCyclePositions t) := by
  obtain ⟨V0, hfold0, hinv0⟩ := foldl_small_phase t ht (t-1) (by omega)
  rw [List.foldl_append, hfold0]
  have hsingle : List.range' (t-1) 1 = [t-1] := rfl
  rw [hsingle]
  simp only [List.foldl_cons, List.foldl_nil]
  have hnotmem : posOf t (t-1) ∉ smallSupport t (t-1) := by
    exact posOf_start_not_mem_smallSupport t ht
  have hnotmem_app : posOf t (t-1) ∉ smallSupport t (t-1) := hnotmem
  have horb := orbitList_familyRelative_big t ht
  have hstep := cycleScanStep_add_orbit (t:=t) (p:=familyRelative t)
    (state:=(V0, smallCycles t (t-1))) (support:=smallSupport t (t-1))
    (i:=posOf t (t-1)) (orb:=bigCyclePositions t) hinv0 hnotmem horb
  refine ⟨markMany V0 (bigCyclePositions t), ?_, ?_⟩
  · change cycleScanStep t (familyRelative t) (V0, smallCycles t (t-1)) (posOf t (t-1)) =
      (markMany V0 (bigCyclePositions t), smallCycles t (t-1) ++ [bigCyclePositions t])
    simpa using hstep.1
  · simpa using hstep.2

/-- The long middle interval is skipped once the small and long cycles are marked. -/
theorem foldl_small_big_middle_phase (t : Nat) (ht : t ≠ 0) :
    ∃ V,
      ((List.range' 0 (t-1) ++ List.range' (t-1) 1) ++ List.range' t (2*t-1)).foldl
        (cycleScanStepNat t (familyRelative t))
        (List.replicate (size t) false, []) =
        (V, smallCycles t (t-1) ++ [bigCyclePositions t]) ∧
      VisitedInvariant t V (smallSupport t (t-1) ++ bigCyclePositions t) := by
  obtain ⟨V, hfold, hinv⟩ := foldl_small_big_phase t ht
  rw [List.foldl_append, hfold]
  have hskip := foldl_range'_skip (t:=t) (p:=familyRelative t)
    (V, smallCycles t (t-1) ++ [bigCyclePositions t])
    (smallSupport t (t-1) ++ bigCyclePositions t) hinv (2*t-1) t (by
      intro k hk
      exact posOf_mem_smallbig_middle t (t+k) ht (by omega) (by omega))
  refine ⟨V, ?_, hinv⟩
  exact hskip



/-- Scan through the first fixed suffix transposition. -/
theorem foldl_suffixA_phase (t : Nat) (ht : t ≠ 0) :
    ∃ V,
      (((List.range' 0 (t-1) ++ List.range' (t-1) 1) ++ List.range' t (2*t-1)) ++
        List.range' (3*t-1) 1).foldl
        (cycleScanStepNat t (familyRelative t))
        (List.replicate (size t) false, []) =
        (V, (smallCycles t (t-1) ++ [bigCyclePositions t]) ++ [suffixCycleA t]) ∧
      VisitedInvariant t V ((smallSupport t (t-1) ++ bigCyclePositions t) ++ suffixCycleA t) := by
  obtain ⟨V0, hfold, hinv⟩ := foldl_small_big_middle_phase t ht
  rw [List.foldl_append, hfold]
  have hsingle : List.range' (3*t-1) 1 = [3*t-1] := rfl
  rw [hsingle]
  simp only [List.foldl_cons, List.foldl_nil]
  have hnotmem := posOf_Mm2_not_mem_smallbig t ht
  have horb := orbitList_familyRelative_suffixA_list t ht
  have hstep := cycleScanStep_add_orbit (t:=t) (p:=familyRelative t)
    (state:=(V0, smallCycles t (t-1) ++ [bigCyclePositions t]))
    (support:=smallSupport t (t-1) ++ bigCyclePositions t)
    (i:=posOf t (3*t-1)) (orb:=suffixCycleA t) hinv hnotmem horb
  refine ⟨markMany V0 (suffixCycleA t), ?_, ?_⟩
  · change cycleScanStep t (familyRelative t)
      (V0, smallCycles t (t-1) ++ [bigCyclePositions t]) (posOf t (3*t-1)) =
      (markMany V0 (suffixCycleA t),
        (smallCycles t (t-1) ++ [bigCyclePositions t]) ++ [suffixCycleA t])
    simpa using hstep.1
  · simpa using hstep.2

theorem posOf_Mm1_not_mem_smallbig_suffixA (t : Nat) (ht : t ≠ 0) :
    posOf t (3*t) ∉ (smallSupport t (t-1) ++ bigCyclePositions t) ++ suffixCycleA t := by
  have h1 := posOf_Mm1_not_mem_smallbig t ht
  have h2 := posOf_Mm1_not_mem_suffixA t ht
  intro hmem
  cases List.mem_append.mp hmem with
  | inl hsb => exact h1 hsb
  | inr ha => exact h2 ha

/-- Scan through both fixed suffix transpositions. -/
theorem foldl_suffixB_phase (t : Nat) (ht : t ≠ 0) :
    ∃ V,
      ((((List.range' 0 (t-1) ++ List.range' (t-1) 1) ++ List.range' t (2*t-1)) ++
        List.range' (3*t-1) 1) ++ List.range' (3*t) 1).foldl
        (cycleScanStepNat t (familyRelative t))
        (List.replicate (size t) false, []) =
        (V, ((smallCycles t (t-1) ++ [bigCyclePositions t]) ++ [suffixCycleA t]) ++
          [suffixCycleB t]) ∧
      VisitedInvariant t V (((smallSupport t (t-1) ++ bigCyclePositions t) ++
        suffixCycleA t) ++ suffixCycleB t) := by
  obtain ⟨V0, hfold, hinv⟩ := foldl_suffixA_phase t ht
  rw [List.foldl_append, hfold]
  have hsingle : List.range' (3*t) 1 = [3*t] := rfl
  rw [hsingle]
  simp only [List.foldl_cons, List.foldl_nil]
  have hnotmem := posOf_Mm1_not_mem_smallbig_suffixA t ht
  have horb := orbitList_familyRelative_suffixB_list t ht
  have hstep := cycleScanStep_add_orbit (t:=t) (p:=familyRelative t)
    (state:=(V0, (smallCycles t (t-1) ++ [bigCyclePositions t]) ++ [suffixCycleA t]))
    (support:=(smallSupport t (t-1) ++ bigCyclePositions t) ++ suffixCycleA t)
    (i:=posOf t (3*t)) (orb:=suffixCycleB t) hinv hnotmem horb
  refine ⟨markMany V0 (suffixCycleB t), ?_, ?_⟩
  · change cycleScanStep t (familyRelative t)
      (V0, (smallCycles t (t-1) ++ [bigCyclePositions t]) ++ [suffixCycleA t])
      (posOf t (3*t)) =
      (markMany V0 (suffixCycleB t),
        ((smallCycles t (t-1) ++ [bigCyclePositions t]) ++ [suffixCycleA t]) ++ [suffixCycleB t])
    simpa using hstep.1
  · simpa using hstep.2

/-- Scan the complete position range at positive level. -/
theorem foldl_full_cycle_scan_positive (t : Nat) (ht : t ≠ 0) :
    ∃ V,
      (List.range' 0 (size t)).foldl (cycleScanStepNat t (familyRelative t))
        (List.replicate (size t) false, []) =
        (V, ((smallCycles t (t-1) ++ [bigCyclePositions t]) ++ [suffixCycleA t]) ++
          [suffixCycleB t]) := by
  obtain ⟨V, hfold, hinv⟩ := foldl_suffixB_phase t ht
  rw [← scan_range_concat_eq t ht]
  rw [List.foldl_append]
  rw [hfold]
  have hskip := foldl_range'_skip (t:=t) (p:=familyRelative t)
    (V, ((smallCycles t (t-1) ++ [bigCyclePositions t]) ++ [suffixCycleA t]) ++ [suffixCycleB t])
    (((smallSupport t (t-1) ++ bigCyclePositions t) ++ suffixCycleA t) ++ suffixCycleB t)
    hinv 6 (3*t+1) (by
      intro k hk
      exact posOf_mem_final_high t (3*t+1+k) ht (by omega) (by unfold size; omega))
  refine ⟨V, ?_⟩
  exact hskip



/-- Exact executable cycle decomposition at positive level. -/
theorem cyclesOf_familyRelative_positive (t : Nat) (ht : t ≠ 0) :
    cyclesOf t (familyRelative t) =
      ((smallCycles t (t-1) ++ [bigCyclePositions t]) ++ [suffixCycleA t]) ++
        [suffixCycleB t] := by
  rw [cyclesOf_eq_numeric_fold, List.range_eq_range']
  obtain ⟨V, hfold⟩ := foldl_full_cycle_scan_positive t ht
  rw [hfold]

/-- Universal exact relative cycle count. -/
theorem cycleCount_familyRelative_all (t : Nat) :
    cycleCount t (familyRelative t) = t + 2 := by
  cases t with
  | zero =>
      decide
  | succ u =>
      have ht : u+1 ≠ 0 := by omega
      unfold cycleCount
      rw [cyclesOf_familyRelative_positive (u+1) ht]
      simp [smallCycles]

#print axioms cyclesOf_familyRelative_positive
#print axioms cycleCount_familyRelative_all



/-- Universal genus-zero consequence of the proved length gap and cycle count. -/
theorem genus_zero_family_all (t : Nat) :
    genusG (size t) (intervalLengthDiff t (xFun t) (wFun t))
      (cycleCount t (familyRelative t)) = 0 := by
  rw [intervalLengthDiff_family_all]
  exact genus_zero_of_length_and_cycle_count t (cycleCount t (familyRelative t))
    (cycleCount_familyRelative_all t)

#print axioms genus_zero_family_all


end KLGenusZeroFamily

