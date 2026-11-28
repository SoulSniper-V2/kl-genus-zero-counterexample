import Mathlib.Tactic
import KLGenusZeroFamily.WordBridge

/-!
# Universal connectivity of the displayed transposition graph

This module first proves a small correctness theorem for the bounded Boolean
reachability iteration in `Basic.lean`, and then constructs explicit paths in
the displayed transposition graph.
-/

namespace KLGenusZeroFamily

theorem nthD_eq_getElem (l : List α) (idx : Nat) (d : α) (h : idx < l.length) :
    nthD l idx d = l[idx]'h := by
  induction l generalizing idx with
  | nil => simp at h
  | cons x xs ih =>
    cases idx with
    | zero => rfl
    | succ k =>
      exact ih k (by simpa using h)

theorem nthD_map_positions (t : Nat) (f : Pos t → α) (i : Nat) (h : i < size t) :
    nthD ((positions t).map f) i (f ⟨i,h⟩) = f ⟨i,h⟩ := by
  have hl : i < ((positions t).map f).length := by simp [positions, h]
  rw [nthD_eq_getElem _ _ _ hl]
  simp [positions, List.finRange]

theorem iterateReach_length (t n : Nat) (edges : List (TranspositionAt t)) (reach : List Bool)
    (hr : reach.length = size t) :
    (iterateReach t n edges reach).length = size t := by
  induction n generalizing reach with
  | zero => exact hr
  | succ n ih =>
    simp [iterateReach]
    exact ih (reachStep t edges reach) (by simp [reachStep, positions])

theorem marked_preserve_reachStep (t : Nat) (edges : List (TranspositionAt t)) (reach : List Bool)
    (b : Pos t)
    (hb : nthD reach b.val false = true) :
    nthD (reachStep t edges reach) b.val false = true := by
  have hl : b.val < (reachStep t edges reach).length := by
    simp [reachStep, positions, b.isLt]
  rw [nthD_eq_getElem _ _ _ hl]
  simp [reachStep, positions]
  exact Or.inl hb

theorem marked_preserve_iterate (t n : Nat) (edges : List (TranspositionAt t)) (reach : List Bool)
    (b : Pos t)
    (hb : nthD reach b.val false = true) :
    nthD (iterateReach t n edges reach) b.val false = true := by
  induction n generalizing reach with
  | zero => exact hb
  | succ n ih =>
    simp [iterateReach]
    exact ih (reachStep t edges reach)
      (marked_preserve_reachStep t edges reach b hb)

theorem marked_expand_reachStep (t : Nat) (edges : List (TranspositionAt t)) (reach : List Bool)
    (a b : Pos t)
    (ha : nthD reach a.val false = true)
    (hab : transpositionAdjacent t edges a b = true) :
    nthD (reachStep t edges reach) b.val false = true := by
  have hl : b.val < (reachStep t edges reach).length := by
    simp [reachStep, positions, b.isLt]
  rw [nthD_eq_getElem _ _ _ hl]
  simp [reachStep, positions]
  exact Or.inr ⟨a, ha, hab⟩


/-- The initial reachability vector marks its source position. -/
theorem initialReach_marked (t : Nat) (a : Pos t) :
    nthD ((positions t).map (fun v => v.val == a.val)) a.val false = true := by
  have hl : a.val < ((positions t).map (fun v => v.val == a.val)).length := by
    simp [positions, a.isLt]
  rw [nthD_eq_getElem _ _ _ hl]
  simp [positions, List.finRange]

/-- Paths in the undirected transposition graph, indexed by exact edge count. -/
inductive TransPath (t : Nat) (edges : List (TranspositionAt t)) :
    Pos t → Pos t → Nat → Prop where
  | refl (a : Pos t) : TransPath t edges a a 0
  | step {a b c : Pos t} {l : Nat} :
      transpositionAdjacent t edges a b = true →
      TransPath t edges b c l →
      TransPath t edges a c (l+1)

theorem transPath_marked_iterate {t : Nat} {edges : List (TranspositionAt t)}
    {a c : Pos t} {l : Nat} (path : TransPath t edges a c l)
    (reach : List Bool) (ha : nthD reach a.val false = true) :
    nthD (iterateReach t l edges reach) c.val false = true := by
  induction path generalizing reach with
  | refl a => exact ha
  | step hab tail ih =>
    simp [iterateReach]
    exact ih (reachStep t edges reach)
      (marked_expand_reachStep t edges reach _ _ ha hab)

theorem transPath_append {t : Nat} {edges : List (TranspositionAt t)}
    {a b c : Pos t} {l₁ l₂ : Nat}
    (p₁ : TransPath t edges a b l₁) (p₂ : TransPath t edges b c l₂) :
    TransPath t edges a c (l₁ + l₂) := by
  induction p₁ with
  | refl a =>
    simpa using p₂
  | step hab tail ih =>
    rename_i x y z l
    have hp := ih p₂
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using TransPath.step hab hp

theorem iterateReach_add (t l m : Nat) (edges : List (TranspositionAt t)) (reach : List Bool) :
    iterateReach t (l+m) edges reach =
      iterateReach t m edges (iterateReach t l edges reach) := by
  induction l generalizing reach with
  | zero => simp [iterateReach]
  | succ l ih =>
    simp [Nat.succ_add, iterateReach, ih]

theorem transPath_reachable_le {t : Nat} {edges : List (TranspositionAt t)}
    {a b : Pos t} {l n : Nat} (path : TransPath t edges a b l) (hn : l ≤ n) :
    nthD (iterateReach t n edges ((positions t).map (fun v => v.val == a.val))) b.val false = true := by
  have hsplit : n = l + (n - l) := by omega
  rw [hsplit, iterateReach_add]
  exact marked_preserve_iterate t (n-l) edges _
    b (transPath_marked_iterate path _ (initialReach_marked t a))


theorem transpositionAdjacent_of_mem {t : Nat} {edges : List (TranspositionAt t)} {a b : Pos t}
    (h : (a,b) ∈ edges) :
    transpositionAdjacent t edges a b = true := by
  rw [transpositionAdjacent, List.any_eq_true]
  exact ⟨(a,b), h, by simp⟩

theorem transpositionAdjacent_symm (t : Nat) (edges : List (TranspositionAt t)) (a b : Pos t) :
    transpositionAdjacent t edges a b = transpositionAdjacent t edges b a := by
  unfold transpositionAdjacent
  apply List.any_congr rfl
  intro e
  exact Bool.or_comm _ _

theorem mem_intervalMap {t : Nat} (count start : Nat) (f : Nat → TranspositionAt t)
    (x : TranspositionAt t) :
    x ∈ intervalMap count start f ↔ ∃ k < count, x = f (start + k) := by
  simp [intervalMap, eq_comm]


theorem mem_displayed_phase1_index (t k : Nat) (ht : t ≠ 0) (hk : k < t - 1) :
    posPair t k (3*t-2-k) ∈ displayedTranspositions t := by
  have hm : posPair t k (3*t-2-k) ∈
      intervalMap (t-1) 0 (fun i => posPair t i ((3*t-2)-i)) := by
    exact (mem_intervalMap _ _ _ _).mpr ⟨k, hk, by simp⟩
  simp [displayedTranspositions, ht]
  tauto

theorem mem_displayed_phase2_index (t k : Nat) (ht : t ≠ 0) (hk : k < t - 1) :
    posPair t (t-1+k) (t-1+k+1) ∈ displayedTranspositions t := by
  have hm : posPair t (t-1+k) (t-1+k+1) ∈
      intervalMap (t-1) (t-1) (fun i => posPair t i (i+1)) := by
    exact (mem_intervalMap _ _ _ _).mpr ⟨k, hk, by simp⟩
  simp [displayedTranspositions, ht]
  tauto

theorem mem_displayed_phase3_index (t k : Nat) (ht : t ≠ 0) (hk : k < t - 1) :
    posPair t (2*t-2) (2*t+k) ∈ displayedTranspositions t := by
  have hm : posPair t (2*t-2) (2*t+k) ∈
      intervalMap (t-1) 0 (fun q => posPair t (2*t-2) (2*t+q)) := by
    exact (mem_intervalMap _ _ _ _).mpr ⟨k, hk, by simp⟩
  simp [displayedTranspositions, ht]
  tauto

theorem mem_displayed_hM (t : Nat) (ht : t ≠ 0) :
    posPair t (2*t-2) (3*t+1) ∈ displayedTranspositions t := by
  simp [displayedTranspositions, ht]

theorem mem_displayed_phase4_index (t k : Nat) (ht : t ≠ 0) (hk : k < t - 1) :
    posPair t (2*t-1+k) (2*t-1+k+1) ∈ displayedTranspositions t := by
  have hm : posPair t (2*t-1+k) (2*t-1+k+1) ∈
      intervalMap (t-1) (2*t-1) (fun i => posPair t i (i+1)) := by
    exact (mem_intervalMap _ _ _ _).mpr ⟨k, hk, by simp⟩
  simp [displayedTranspositions, ht]
  tauto

theorem mem_displayed_rM (t : Nat) (ht : t ≠ 0) :
    posPair t (3*t-2) (3*t+1) ∈ displayedTranspositions t := by
  simp [displayedTranspositions, ht]

theorem adj_displayed_phase1_index (t k : Nat) (ht : t ≠ 0) (hk : k < t - 1) :
    transpositionAdjacent t (displayedTranspositions t) (posOf t k) (posOf t (3*t-2-k)) = true :=
  transpositionAdjacent_of_mem (mem_displayed_phase1_index t k ht hk)

theorem adj_displayed_phase2_index (t k : Nat) (ht : t ≠ 0) (hk : k < t - 1) :
    transpositionAdjacent t (displayedTranspositions t) (posOf t (t-1+k)) (posOf t (t-1+k+1)) = true :=
  transpositionAdjacent_of_mem (mem_displayed_phase2_index t k ht hk)

theorem adj_displayed_phase3_index (t k : Nat) (ht : t ≠ 0) (hk : k < t - 1) :
    transpositionAdjacent t (displayedTranspositions t) (posOf t (2*t-2)) (posOf t (2*t+k)) = true :=
  transpositionAdjacent_of_mem (mem_displayed_phase3_index t k ht hk)

theorem adj_displayed_hM (t : Nat) (ht : t ≠ 0) :
    transpositionAdjacent t (displayedTranspositions t) (posOf t (2*t-2)) (posOf t (3*t+1)) = true :=
  transpositionAdjacent_of_mem (mem_displayed_hM t ht)

theorem adj_displayed_phase4_index (t k : Nat) (ht : t ≠ 0) (hk : k < t - 1) :
    transpositionAdjacent t (displayedTranspositions t) (posOf t (2*t-1+k)) (posOf t (2*t-1+k+1)) = true :=
  transpositionAdjacent_of_mem (mem_displayed_phase4_index t k ht hk)

theorem adj_displayed_rM (t : Nat) (ht : t ≠ 0) :
    transpositionAdjacent t (displayedTranspositions t) (posOf t (3*t-2)) (posOf t (3*t+1)) = true :=
  transpositionAdjacent_of_mem (mem_displayed_rM t ht)


theorem adj_displayed_phase2_at (t m : Nat) (ht : t ≠ 0)
    (hm1 : t - 1 ≤ m) (hm2 : m < 2*t - 2) :
    transpositionAdjacent t (displayedTranspositions t) (posOf t m) (posOf t (m+1)) = true := by
  have hk : m - (t - 1) < t - 1 := by omega
  have e := adj_displayed_phase2_index t (m - (t - 1)) ht hk
  have h0 : t - 1 + (m - (t - 1)) = m := by omega
  have h1 : t - 1 + (m - (t - 1)) + 1 = m + 1 := by omega
  simpa [h0, h1] using e

theorem adj_displayed_phase4_at (t m : Nat) (ht : t ≠ 0)
    (hm1 : 2*t - 1 ≤ m) (hm2 : m < 3*t - 2) :
    transpositionAdjacent t (displayedTranspositions t) (posOf t m) (posOf t (m+1)) = true := by
  have hk : m - (2*t - 1) < t - 1 := by omega
  have e := adj_displayed_phase4_index t (m - (2*t - 1)) ht hk
  have h0 : 2*t - 1 + (m - (2*t - 1)) = m := by omega
  have h1 : 2*t - 1 + (m - (2*t - 1)) + 1 = m + 1 := by omega
  simpa [h0, h1] using e

theorem adj_displayed_spoke_at (t j : Nat) (ht : t ≠ 0)
    (hj1 : 2*t ≤ j) (hj2 : j ≤ 3*t - 2) :
    transpositionAdjacent t (displayedTranspositions t) (posOf t (2*t-2)) (posOf t j) = true := by
  have hk : j - 2*t < t - 1 := by omega
  have e := adj_displayed_phase3_index t (j - 2*t) ht hk
  have h0 : 2*t + (j - 2*t) = j := by omega
  simpa [h0] using e


theorem adj_displayed_suffix_Mm2_M (t : Nat) (ht : t ≠ 0) :
    transpositionAdjacent t (displayedTranspositions t) (posOf t (3*t-1)) (posOf t (3*t+1)) = true := by
  have hm : posPair t ((3*t+1)-2) (3*t+1) ∈ displayedTranspositions t := by
    simp [displayedTranspositions, ht]
  have e := transpositionAdjacent_of_mem hm
  have hsub : (3*t+1)-2 = 3*t-1 := by omega
  simpa [hsub] using e

theorem adj_displayed_suffix_Mm2_Mp3 (t : Nat) (ht : t ≠ 0) :
    transpositionAdjacent t (displayedTranspositions t) (posOf t (3*t-1)) (posOf t (3*t+4)) = true := by
  have hm : posPair t ((3*t+1)-2) ((3*t+1)+3) ∈ displayedTranspositions t := by
    simp [displayedTranspositions, ht]
  have e := transpositionAdjacent_of_mem hm
  have hsub : (3*t+1)-2 = 3*t-1 := by omega
  have hadd : (3*t+1)+3 = 3*t+4 := by omega
  simpa [hsub, hadd] using e

theorem adj_displayed_suffix_Mm1_M (t : Nat) (ht : t ≠ 0) :
    transpositionAdjacent t (displayedTranspositions t) (posOf t (3*t)) (posOf t (3*t+1)) = true := by
  have hm : posPair t ((3*t+1)-1) (3*t+1) ∈ displayedTranspositions t := by
    simp [displayedTranspositions, ht]
  have e := transpositionAdjacent_of_mem hm
  have hsub : (3*t+1)-1 = 3*t := by omega
  simpa [hsub] using e

theorem adj_displayed_suffix_Mm1_Mp2 (t : Nat) (ht : t ≠ 0) :
    transpositionAdjacent t (displayedTranspositions t) (posOf t (3*t)) (posOf t (3*t+3)) = true := by
  have hm : posPair t ((3*t+1)-1) ((3*t+1)+2) ∈ displayedTranspositions t := by
    simp [displayedTranspositions, ht]
  have e := transpositionAdjacent_of_mem hm
  have hsub : (3*t+1)-1 = 3*t := by omega
  have hadd : (3*t+1)+2 = 3*t+3 := by omega
  simpa [hsub, hadd] using e

theorem adj_displayed_suffix_M_Mp1 (t : Nat) (ht : t ≠ 0) :
    transpositionAdjacent t (displayedTranspositions t) (posOf t (3*t+1)) (posOf t (3*t+2)) = true := by
  have hm : posPair t (3*t+1) ((3*t+1)+1) ∈ displayedTranspositions t := by
    simp [displayedTranspositions, ht]
  have e := transpositionAdjacent_of_mem hm
  have hadd : (3*t+1)+1 = 3*t+2 := by omega
  simpa [hadd] using e

theorem adj_displayed_suffix_Mp1_Mp2 (t : Nat) (ht : t ≠ 0) :
    transpositionAdjacent t (displayedTranspositions t) (posOf t (3*t+2)) (posOf t (3*t+3)) = true := by
  have hm : posPair t ((3*t+1)+1) ((3*t+1)+2) ∈ displayedTranspositions t := by
    simp [displayedTranspositions, ht]
  have e := transpositionAdjacent_of_mem hm
  have h1 : (3*t+1)+1 = 3*t+2 := by omega
  have h2 : (3*t+1)+2 = 3*t+3 := by omega
  simpa [h1, h2] using e

theorem adj_displayed_suffix_Mp1_Mp3 (t : Nat) (ht : t ≠ 0) :
    transpositionAdjacent t (displayedTranspositions t) (posOf t (3*t+2)) (posOf t (3*t+4)) = true := by
  have hm : posPair t ((3*t+1)+1) ((3*t+1)+3) ∈ displayedTranspositions t := by
    simp [displayedTranspositions, ht]
  have e := transpositionAdjacent_of_mem hm
  have h1 : (3*t+1)+1 = 3*t+2 := by omega
  have h2 : (3*t+1)+3 = 3*t+4 := by omega
  simpa [h1, h2] using e

theorem adj_displayed_suffix_Mp1_Mp4 (t : Nat) (ht : t ≠ 0) :
    transpositionAdjacent t (displayedTranspositions t) (posOf t (3*t+2)) (posOf t (3*t+5)) = true := by
  have hm : posPair t ((3*t+1)+1) ((3*t+1)+4) ∈ displayedTranspositions t := by
    simp [displayedTranspositions, ht]
  have e := transpositionAdjacent_of_mem hm
  have h1 : (3*t+1)+1 = 3*t+2 := by omega
  have h2 : (3*t+1)+4 = 3*t+5 := by omega
  simpa [h1, h2] using e

theorem adj_displayed_suffix_Mp1_Mp5 (t : Nat) (ht : t ≠ 0) :
    transpositionAdjacent t (displayedTranspositions t) (posOf t (3*t+2)) (posOf t (3*t+6)) = true := by
  have hm : posPair t ((3*t+1)+1) ((3*t+1)+5) ∈ displayedTranspositions t := by
    simp [displayedTranspositions, ht]
  have e := transpositionAdjacent_of_mem hm
  have h1 : (3*t+1)+1 = 3*t+2 := by omega
  have h2 : (3*t+1)+5 = 3*t+6 := by omega
  simpa [h1, h2] using e


theorem transPath_symm {t : Nat} {edges : List (TranspositionAt t)}
    {a b : Pos t} {l : Nat} (p : TransPath t edges a b l) :
    TransPath t edges b a l := by
  induction p with
  | refl a => exact TransPath.refl a
  | step hab tail ih =>
    rename_i x y z l
    have hsym : transpositionAdjacent t edges y x = true := by
      rw [← transpositionAdjacent_symm t edges x y]
      exact hab
    have last : TransPath t edges y x 1 :=
      TransPath.step hsym (TransPath.refl x)
    exact transPath_append ih last

theorem posOf_val (t : Nat) (i : Pos t) : posOf t i.val = i := by
  apply Fin.ext
  simp [posOf, Nat.mod_eq_of_lt i.isLt]

theorem consecutive_path_up {t : Nat} {edges : List (TranspositionAt t)}
    (a d : Nat)
    (hadj : ∀ q < d,
      transpositionAdjacent t edges (posOf t (a+q)) (posOf t (a+q+1)) = true) :
    TransPath t edges (posOf t a) (posOf t (a+d)) d := by
  induction d generalizing a with
  | zero =>
    exact TransPath.refl (posOf t a)
  | succ d ih =>
    have e0 : transpositionAdjacent t edges (posOf t a) (posOf t (a+1)) = true := by
      simpa using hadj 0 (Nat.succ_pos d)
    have tail : TransPath t edges (posOf t (a+1)) (posOf t ((a+1)+d)) d := by
      apply ih
      intro q hq
      have e := hadj (q+1) (by omega)
      have hqa : a + (q+1) = (a+1) + q := by omega
      have hqa1 : a + (q+1) + 1 = (a+1) + q + 1 := by omega
      simpa [hqa, hqa1] using e
    have hend : (a+1)+d = a+(d+1) := by omega
    simpa [hend] using TransPath.step e0 tail


theorem transPath_singleton {t : Nat} {edges : List (TranspositionAt t)} {a b : Pos t}
    (h : transpositionAdjacent t edges a b = true) :
    TransPath t edges a b 1 :=
  TransPath.step h (TransPath.refl b)

theorem reverse_adjacent {t : Nat} {edges : List (TranspositionAt t)} {a b : Pos t}
    (h : transpositionAdjacent t edges a b = true) :
    transpositionAdjacent t edges b a = true := by
  rw [← transpositionAdjacent_symm t edges a b]
  exact h

/-- Vertices in the middle consecutive interval reach the hub `h`. -/
theorem hub_path_mid (t m : Nat) (ht : t ≠ 0)
    (hm1 : t - 1 ≤ m) (hm2 : m ≤ 2*t - 2) :
    ∃ l ≤ t + 3, TransPath t (displayedTranspositions t)
      (posOf t m) (posOf t (2*t-2)) l := by
  let d := (2*t-2) - m
  have hadj : ∀ q < d,
      transpositionAdjacent t (displayedTranspositions t)
        (posOf t (m+q)) (posOf t (m+q+1)) = true := by
    intro q hq
    apply adj_displayed_phase2_at t (m+q) ht
    · omega
    · omega
  have p := consecutive_path_up (edges := displayedTranspositions t) m d hadj
  have hend : m + d = 2*t - 2 := by omega
  refine ⟨d, by omega, ?_⟩
  simpa [hend] using p

/-- Vertices in the high spoke interval reach the hub in one step. -/
theorem hub_path_high (t j : Nat) (ht : t ≠ 0)
    (hj1 : 2*t ≤ j) (hj2 : j ≤ 3*t - 2) :
    ∃ l ≤ t + 3, TransPath t (displayedTranspositions t)
      (posOf t j) (posOf t (2*t-2)) l := by
  refine ⟨1, by omega, ?_⟩
  exact transPath_singleton (reverse_adjacent (adj_displayed_spoke_at t j ht hj1 hj2))

/-- Low vertices reach the hub through their phase-one partner. -/
theorem hub_path_low (t i : Nat) (ht : t ≠ 0) (ht2 : 2 ≤ t) (hi : i < t - 1) :
    ∃ l ≤ t + 3, TransPath t (displayedTranspositions t)
      (posOf t i) (posOf t (2*t-2)) l := by
  have e1 := adj_displayed_phase1_index t i ht (by omega)
  have hj1 : 2*t ≤ 3*t - 2 - i := by omega
  have hj2 : 3*t - 2 - i ≤ 3*t - 2 := by omega
  have e2 := reverse_adjacent (adj_displayed_spoke_at t (3*t-2-i) ht hj1 hj2)
  refine ⟨2, by omega, ?_⟩
  exact TransPath.step e1 (transPath_singleton e2)

/-- The central vertex `2t-1` reaches the hub through position `2t`. -/
theorem hub_path_center (t : Nat) (ht : t ≠ 0) (ht2 : 2 ≤ t) :
    ∃ l ≤ t + 3, TransPath t (displayedTranspositions t)
      (posOf t (2*t-1)) (posOf t (2*t-2)) l := by
  have e1 : transpositionAdjacent t (displayedTranspositions t)
      (posOf t (2*t-1)) (posOf t (2*t)) = true := by
    have e := adj_displayed_phase4_at t (2*t-1) ht (by omega) (by omega)
    have h0 : 2*t - 1 + 1 = 2*t := by omega
    simpa [h0] using e
  have e2 := reverse_adjacent (adj_displayed_spoke_at t (2*t) ht (by omega) (by omega))
  refine ⟨2, by omega, ?_⟩
  exact TransPath.step e1 (transPath_singleton e2)

/-- The hub's partner `M` reaches the hub in one step. -/
theorem hub_path_M (t : Nat) (ht : t ≠ 0) :
    ∃ l ≤ t + 3, TransPath t (displayedTranspositions t)
      (posOf t (3*t+1)) (posOf t (2*t-2)) l := by
  refine ⟨1, by omega, ?_⟩
  exact transPath_singleton (reverse_adjacent (adj_displayed_hM t ht))

/-- Eight suffix positions reach the hub through `M` or `M+1`. -/
theorem hub_path_suffix (t m : Nat) (ht : t ≠ 0) (ht2 : 2 ≤ t)
    (hm1 : 3*t - 1 ≤ m) (hm2 : m < size t) :
    ∃ l ≤ t + 3, TransPath t (displayedTranspositions t)
      (posOf t m) (posOf t (2*t-2)) l := by
  have hsize : size t = 3*t + 7 := by unfold size; omega
  have hm_cases : m = 3*t - 1 ∨ m = 3*t ∨ m = 3*t + 1 ∨ m = 3*t + 2 ∨
      m = 3*t + 3 ∨ m = 3*t + 4 ∨ m = 3*t + 5 ∨ m = 3*t + 6 := by
    omega
  rcases hm_cases with h|h|h|h|h|h|h|h
  · subst m
    have e1 := adj_displayed_suffix_Mm2_M t ht
    have e2 := reverse_adjacent (adj_displayed_hM t ht)
    exact ⟨2, by omega, TransPath.step e1 (transPath_singleton e2)⟩
  · subst m
    have e1 := adj_displayed_suffix_Mm1_M t ht
    have e2 := reverse_adjacent (adj_displayed_hM t ht)
    exact ⟨2, by omega, TransPath.step e1 (transPath_singleton e2)⟩
  · subst m
    exact hub_path_M t ht
  · subst m
    have e1 := reverse_adjacent (adj_displayed_suffix_M_Mp1 t ht)
    have e2 := reverse_adjacent (adj_displayed_hM t ht)
    exact ⟨2, by omega, TransPath.step e1 (transPath_singleton e2)⟩
  · subst m
    have e1 := reverse_adjacent (adj_displayed_suffix_Mp1_Mp2 t ht)
    have e2 := reverse_adjacent (adj_displayed_suffix_M_Mp1 t ht)
    have e3 := reverse_adjacent (adj_displayed_hM t ht)
    exact ⟨3, by omega, TransPath.step e1 (TransPath.step e2 (transPath_singleton e3))⟩
  · subst m
    have e1 := reverse_adjacent (adj_displayed_suffix_Mp1_Mp3 t ht)
    have e2 := reverse_adjacent (adj_displayed_suffix_M_Mp1 t ht)
    have e3 := reverse_adjacent (adj_displayed_hM t ht)
    exact ⟨3, by omega, TransPath.step e1 (TransPath.step e2 (transPath_singleton e3))⟩
  · subst m
    have e1 := reverse_adjacent (adj_displayed_suffix_Mp1_Mp4 t ht)
    have e2 := reverse_adjacent (adj_displayed_suffix_M_Mp1 t ht)
    have e3 := reverse_adjacent (adj_displayed_hM t ht)
    exact ⟨3, by omega, TransPath.step e1 (TransPath.step e2 (transPath_singleton e3))⟩
  · subst m
    have e1 := reverse_adjacent (adj_displayed_suffix_Mp1_Mp5 t ht)
    have e2 := reverse_adjacent (adj_displayed_suffix_M_Mp1 t ht)
    have e3 := reverse_adjacent (adj_displayed_hM t ht)
    exact ⟨3, by omega, TransPath.step e1 (TransPath.step e2 (transPath_singleton e3))⟩


/-- Every position reaches the hub `h=2t-2` by a short explicit path. -/
theorem hub_path_any (t : Nat) (ht : t ≠ 0) (ht2 : 2 ≤ t) (a : Pos t) :
    ∃ l ≤ t + 3, TransPath t (displayedTranspositions t)
      a (posOf t (2*t-2)) l := by
  by_cases hlow : a.val < t - 1
  · have hp := hub_path_low t a.val ht ht2 hlow
    simpa [posOf_val] using hp
  · by_cases hmid : a.val ≤ 2*t - 2
    · have hp := hub_path_mid t a.val ht (by omega) hmid
      simpa [posOf_val] using hp
    · by_cases hcenter : a.val = 2*t - 1
      · have hp := hub_path_center t ht ht2
        have haval : posOf t (2*t-1) = a := by
          rw [← hcenter]
          exact posOf_val t a
        simpa [haval] using hp
      · by_cases hhigh : a.val ≤ 3*t - 2
        · have hp := hub_path_high t a.val ht (by omega) hhigh
          simpa [posOf_val] using hp
        · have hp := hub_path_suffix t a.val ht ht2 (by omega) a.isLt
          simpa [posOf_val] using hp

/-- Universal connectivity of the displayed transposition graph for `t ≥ 2`. -/
theorem transpositionGraphConnected_displayed_pos (t : Nat) (ht : t ≠ 0) (ht2 : 2 ≤ t) :
    TranspositionGraphConnectedAt t (displayedTranspositions t) := by
  intro a b
  unfold reachableInTranspositionGraph
  obtain ⟨la, hla, pa⟩ := hub_path_any t ht ht2 a
  obtain ⟨lb, hlb, pb⟩ := hub_path_any t ht ht2 b
  have pbrev := transPath_symm pb
  have pab := transPath_append pa pbrev
  have hlen : la + lb ≤ size t := by unfold size; omega
  exact transPath_reachable_le pab hlen

/-- Universal connectivity of the displayed transposition graph at every level. -/
theorem transpositionGraphConnected_displayed_all (t : Nat) :
    TranspositionGraphConnectedAt t (displayedTranspositions t) := by
  by_cases h0 : t = 0
  · subst t
    decide
  · by_cases h1 : t = 1
    · subst t
      decide
    · have ht2 : 2 ≤ t := by omega
      exact transpositionGraphConnected_displayed_pos t h0 ht2

#print axioms transpositionGraphConnected_displayed_pos
#print axioms transpositionGraphConnected_displayed_all

end KLGenusZeroFamily
