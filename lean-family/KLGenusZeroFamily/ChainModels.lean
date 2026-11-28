import Mathlib.Tactic
import KLGenusZeroFamily.Covers

/-!
# Closed-form models for the displayed chain

This file contains the phase-specific arithmetic state models used to lift the
generic separated-cover machinery of `Covers.lean` to the displayed chain.
-/

namespace KLGenusZeroFamily

/-- Value model during phase 1 after `k` swaps.  The first swaps move the
initial descending low block into the descending high block, leaving final high
entries behind at the left. -/
def phase1Val (t k pos : Nat) : Nat :=
  if pos < k then t + 8 + pos
  else if pos < t then t + 3 - pos
  else if pos < 2*t - 1 then pos + t + 7
  else if pos = 2*t - 1 then 2
  else if pos < 3*t - 1 - k then 4*t + 6 - pos
  else if pos < 3*t - 1 then pos - 2*t + 5
  else nthD [1,0,3*t+6,t+6,t+5,t+4,3,t+7] (pos - (3*t - 1)) 0

theorem phase1Val_zero (t pos : Nat) (ht : t ≠ 0) :
    phase1Val t 0 pos = xNatEntry t pos := by
  unfold phase1Val xNatEntry
  split_ifs <;> simp_all <;> omega

theorem phase1Val_left (t k : Nat) (hk : k < t - 1) :
    phase1Val t k k = t + 3 - k := by
  unfold phase1Val
  have h1 : ¬ k < k := by omega
  have h2 : k < t := by omega
  simp [h1,h2]

theorem phase1Val_right (t k : Nat) (hk : k < t - 1) :
    phase1Val t k (3*t-2-k) = t + 8 + k := by
  unfold phase1Val
  have h1 : ¬ 3*t-2-k < k := by omega
  have h2 : ¬ 3*t-2-k < t := by omega
  have h3 : ¬ 3*t-2-k < 2*t - 1 := by omega
  have h4 : ¬ 3*t-2-k = 2*t - 1 := by omega
  have h5 : 3*t-2-k < 3*t - 1 - k := by omega
  simp [h1,h2,h3,h4,h5]
  omega

theorem phase1Val_step_left (t k : Nat) (hk : k < t - 1) :
    phase1Val t (k+1) k = phase1Val t k (3*t-2-k) := by
  rw [phase1Val_right t k hk]
  unfold phase1Val
  have h1 : k < k+1 := by omega
  simp [h1]

theorem phase1Val_step_right (t k : Nat) (hk : k < t - 1) :
    phase1Val t (k+1) (3*t-2-k) = phase1Val t k k := by
  rw [phase1Val_left t k hk]
  unfold phase1Val
  have h1 : ¬ 3*t-2-k < k+1 := by omega
  have h2 : ¬ 3*t-2-k < t := by omega
  have h3 : ¬ 3*t-2-k < 2*t - 1 := by omega
  have h4 : ¬ 3*t-2-k = 2*t - 1 := by omega
  have h5 : ¬ 3*t-2-k < 3*t - 1 - (k+1) := by omega
  have h6 : 3*t-2-k < 3*t - 1 := by omega
  simp [h1,h2,h3,h4,h5,h6]
  omega

theorem phase1Val_frame (t k pos : Nat) (hk : k < t - 1)
    (hpk : pos ≠ k) (hpb : pos ≠ 3*t-2-k) :
    phase1Val t (k+1) pos = phase1Val t k pos := by
  unfold phase1Val
  split_ifs <;> simp_all <;> omega

theorem phase1Val_step (t k pos : Nat) (hk : k < t - 1) :
    phase1Val t (k+1) pos =
      (if pos = k then phase1Val t k (3*t-2-k)
      else if pos = 3*t-2-k then phase1Val t k k
      else phase1Val t k pos) := by
  by_cases hpa : pos = k
  · subst pos
    simp [phase1Val_step_left t k hk]
  · by_cases hpb : pos = 3*t-2-k
    · subst pos
      simp [hpa, phase1Val_step_right t k hk]
    · simp [hpa, hpb, phase1Val_frame t k pos hk hpa hpb]

theorem phase1Val_separated (t k pos : Nat) (hk : k < t - 1)
    (hka : k < pos) (hkb : pos < 3*t-2-k) :
    phase1Val t k pos < phase1Val t k k ∨
      phase1Val t k (3*t-2-k) < phase1Val t k pos := by
  rw [phase1Val_left t k hk, phase1Val_right t k hk]
  unfold phase1Val
  split_ifs <;> simp_all <;> omega

def phase1Edges (t : Nat) : List (TranspositionAt t) :=
  intervalMap (t-1) 0 (fun i => posPair t i (3*t-2-i))

/-- Phase 1 is correct: the intermediate states are the closed-form model and
every swap is a separated upward cover. -/
theorem phase1_correct (t : Nat) (ht : t ≠ 0) :
    (∀ i : Pos t,
      ((applyTranspositions t (xFun t) (phase1Edges t)) i).val =
        phase1Val t (t-1) i.val) ∧
    ChainCovers t (xFun t) (phase1Edges t) := by
  let aa : Nat → Nat := fun j => j
  let bb : Nat → Nat := fun j => 3*t-2-j
  have ha : ∀ k < t-1, aa (0+k) < size t := by
    intro k hk
    simp [aa, size]
    omega
  have hb : ∀ k < t-1, bb (0+k) < size t := by
    intro k hk
    simp [bb, size]
    omega
  have hpos : ∀ k < t-1, aa (0+k) < bb (0+k) := by
    intro k hk
    simp [aa, bb]
    omega
  have hinit : ∀ i : Pos t, ((xFun t) i).val = phase1Val t 0 i.val := by
    intro i
    rw [phase1Val_zero t i.val ht]
    rfl
  have hstep : ∀ k < t-1, ∀ pos < size t,
      phase1Val t (k+1) pos =
        (if pos = aa (0+k) then phase1Val t k (bb (0+k))
        else if pos = bb (0+k) then phase1Val t k (aa (0+k))
        else phase1Val t k pos) := by
    intro k hk pos hp
    simp [aa, bb]
    exact phase1Val_step t k pos hk
  have hcover : ∀ k < t-1,
      phase1Val t k (aa (0+k)) < phase1Val t k (bb (0+k)) ∧
      (∀ q, aa (0+k) < q → q < bb (0+k) →
        phase1Val t k q < phase1Val t k (aa (0+k)) ∨
        phase1Val t k (bb (0+k)) < phase1Val t k q) := by
    intro k hk
    simp [aa, bb]
    constructor
    · rw [phase1Val_left t k hk, phase1Val_right t k hk]
      omega
    · intro q hqa hqb
      exact phase1Val_separated t k q hk hqa hqb
  have hstateAll := applyTranspositions_intervalMap_model t (xFun t)
    (phase1Val t) aa bb (t-1) 0 ha hb hpos hinit hstep
  have hcoversAll := chainCovers_intervalMap_model t (xFun t)
    (phase1Val t) aa bb (t-1) 0 ha hb hpos hinit hstep hcover
  constructor
  · exact hstateAll (t-1) (Nat.le_refl _)
  · exact hcoversAll (t-1) (Nat.le_refl _)

#print axioms phase1_correct

/-- Value model during phase 2 after `k` adjacent swaps.  The value `4` is
walked across the second increasing block. -/
def phase2Val (t k pos : Nat) : Nat :=
  if pos < t-1 then t + 8 + pos
  else if pos < t-1+k then pos + t + 8
  else if pos = t-1+k then 4
  else if pos < 2*t - 1 then pos + t + 7
  else if pos = 2*t - 1 then 2
  else if pos < 3*t - 1 then pos - 2*t + 5
  else nthD [1,0,3*t+6,t+6,t+5,t+4,3,t+7] (pos - (3*t - 1)) 0

theorem phase2Val_zero (t pos : Nat) (ht : t ≠ 0) :
    phase2Val t 0 pos = phase1Val t (t-1) pos := by
  unfold phase2Val phase1Val
  split_ifs <;> simp_all <;> omega

theorem phase2Val_left (t k : Nat) (hk : k < t - 1) :
    phase2Val t k (t-1+k) = 4 := by
  unfold phase2Val
  have h1 : ¬ t-1+k < t-1 := by omega
  have h2 : ¬ t-1+k < t-1+k := by omega
  have h3 : t-1+k = t-1+k := rfl
  simp [h1,h2,h3]

theorem phase2Val_right (t k : Nat) (hk : k < t - 1) :
    phase2Val t k (t+k) = t + 8 + (t-1+k) := by
  unfold phase2Val
  have h1 : ¬ t+k < t-1 := by omega
  have h2 : ¬ t+k < t-1+k := by omega
  have h3 : ¬ t+k = t-1+k := by omega
  have h4 : t+k < 2*t - 1 := by omega
  have h5 : ¬ t+k = 2*t - 1 := by omega
  have htne : ¬ t = t - 1 := by omega
  simp [h1,h2,h3,h4,h5,htne]
  omega

theorem phase2Val_step_left (t k : Nat) (hk : k < t - 1) :
    phase2Val t (k+1) (t-1+k) = phase2Val t k (t+k) := by
  rw [phase2Val_right t k hk]
  unfold phase2Val
  have h1 : ¬ t-1+k < t-1 := by omega
  have h2 : t-1+k < t-1+(k+1) := by omega
  simp [h1,h2]
  omega

theorem phase2Val_step_right (t k : Nat) (hk : k < t - 1) :
    phase2Val t (k+1) (t+k) = phase2Val t k (t-1+k) := by
  rw [phase2Val_left t k hk]
  unfold phase2Val
  have h1 : ¬ t+k < t-1 := by omega
  have h2 : ¬ t+k < t-1+(k+1) := by omega
  have h3 : t+k = t-1+(k+1) := by omega
  simp [h1,h2,h3]

theorem phase2Val_frame (t k pos : Nat) (hk : k < t - 1)
    (hpa : pos ≠ t-1+k) (hpb : pos ≠ t+k) :
    phase2Val t (k+1) pos = phase2Val t k pos := by
  unfold phase2Val
  split_ifs <;> simp_all <;> omega

theorem phase2Val_step (t k pos : Nat) (hk : k < t - 1) :
    phase2Val t (k+1) pos =
      (if pos = t-1+k then phase2Val t k (t+k)
      else if pos = t+k then phase2Val t k (t-1+k)
      else phase2Val t k pos) := by
  by_cases hpa : pos = t-1+k
  · subst pos
    simp [phase2Val_step_left t k hk]
  · by_cases hpb : pos = t+k
    · subst pos
      have htneq : ¬ t = t - 1 := by omega
      simp [htneq, phase2Val_step_right t k hk]
    · simp [hpa, hpb, phase2Val_frame t k pos hk hpa hpb]

def phase1State (t : Nat) : PermutationData t :=
  applyTranspositions t (xFun t) (phase1Edges t)

def phase2Edges (t : Nat) : List (TranspositionAt t) :=
  intervalMap (t-1) (t-1) (fun i => posPair t i (i+1))

/-- Phase 2 is correct relative to the phase-1 end state. -/
theorem phase2_correct (t : Nat) (ht : t ≠ 0) :
    (∀ i : Pos t,
      ((applyTranspositions t (phase1State t) (phase2Edges t)) i).val =
        phase2Val t (t-1) i.val) ∧
    ChainCovers t (phase1State t) (phase2Edges t) := by
  let aa : Nat → Nat := fun j => j
  let bb : Nat → Nat := fun j => j+1
  have hp1 := (phase1_correct t ht).1
  have ha : ∀ k < t-1, aa ((t-1)+k) < size t := by
    intro k hk
    simp [aa, size]
    omega
  have hb : ∀ k < t-1, bb ((t-1)+k) < size t := by
    intro k hk
    simp [bb, size]
    omega
  have hpos : ∀ k < t-1, aa ((t-1)+k) < bb ((t-1)+k) := by
    intro k hk
    simp [aa, bb]
  have hinit : ∀ i : Pos t, ((phase1State t) i).val = phase2Val t 0 i.val := by
    intro i
    rw [phase2Val_zero t i.val ht]
    exact hp1 i
  have hstep : ∀ k < t-1, ∀ pos < size t,
      phase2Val t (k+1) pos =
        (if pos = aa ((t-1)+k) then phase2Val t k (bb ((t-1)+k))
        else if pos = bb ((t-1)+k) then phase2Val t k (aa ((t-1)+k))
        else phase2Val t k pos) := by
    intro k hk pos hp
    simp [aa, bb]
    have hbeq : t - 1 + k + 1 = t + k := by omega
    rw [hbeq]
    exact phase2Val_step t k pos hk
  have hcover : ∀ k < t-1,
      phase2Val t k (aa ((t-1)+k)) < phase2Val t k (bb ((t-1)+k)) ∧
      (∀ q, aa ((t-1)+k) < q → q < bb ((t-1)+k) →
        phase2Val t k q < phase2Val t k (aa ((t-1)+k)) ∨
        phase2Val t k (bb ((t-1)+k)) < phase2Val t k q) := by
    intro k hk
    simp [aa, bb]
    have hbeq : t - 1 + k + 1 = t + k := by omega
    rw [hbeq]
    constructor
    · rw [phase2Val_left t k hk, phase2Val_right t k hk]
      omega
    · intro q hqa hqb
      omega
  have hstateAll := applyTranspositions_intervalMap_model t (phase1State t)
    (phase2Val t) aa bb (t-1) (t-1) ha hb hpos hinit hstep
  have hcoversAll := chainCovers_intervalMap_model t (phase1State t)
    (phase2Val t) aa bb (t-1) (t-1) ha hb hpos hinit hstep hcover
  constructor
  · exact hstateAll (t-1) (Nat.le_refl _)
  · exact hcoversAll (t-1) (Nat.le_refl _)

#print axioms phase2_correct



end KLGenusZeroFamily
