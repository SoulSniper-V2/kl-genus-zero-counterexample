import Mathlib.Tactic
import KLGenusZeroFamily.ChainModels

/-!
# Closed-form models for the later displayed-chain phases

This file continues the phase-specific models of `ChainModels.lean`.  Phase 3
moves the hub value through the increasing variable block, and the following
hub--`M` swap installs the final large value at the hub.
-/

namespace KLGenusZeroFamily

/-- Value model during phase 3 after `k` hub swaps.  The hub value starts at
`4` and is successively exchanged with the increasing entries `5,6,...` in the
positions `2t` through `3t-2`. -/
def phase3Val (t k pos : Nat) : Nat :=
  if pos < t-1 then t + 8 + pos
  else if pos < 2*t - 2 then pos + t + 8
  else if pos = 2*t - 2 then 4 + k
  else if pos = 2*t - 1 then 2
  else if pos < 2*t + k then pos + 4 - 2*t
  else if pos < 3*t - 1 then pos + 5 - 2*t
  else nthD [1,0,3*t+6,t+6,t+5,t+4,3,t+7] (pos - (3*t - 1)) 0

theorem phase3Val_zero (t pos : Nat) (ht : t ≠ 0) :
    phase3Val t 0 pos = phase2Val t (t-1) pos := by
  unfold phase3Val phase2Val
  split_ifs <;> simp_all <;> omega

theorem phase3Val_left (t k : Nat) (hk : k < t - 1) :
    phase3Val t k (2*t-2) = 4 + k := by
  unfold phase3Val
  have h1 : ¬ 2*t-2 < t-1 := by omega
  have h2 : ¬ 2*t-2 < 2*t - 2 := by omega
  simp [h1,h2]

theorem phase3Val_right (t k : Nat) (hk : k < t - 1) :
    phase3Val t k (2*t+k) = 5 + k := by
  unfold phase3Val
  have h1 : ¬ 2*t+k < t-1 := by omega
  have h2 : ¬ 2*t+k < 2*t - 2 := by omega
  have h3 : ¬ 2*t+k = 2*t - 2 := by omega
  have h4 : ¬ 2*t+k = 2*t - 1 := by omega
  have h5 : ¬ 2*t+k < 2*t+k := by omega
  have h6 : 2*t+k < 3*t - 1 := by omega
  simp [h1,h2,h3,h4,h5,h6]
  omega

theorem phase3Val_step_left (t k : Nat) (hk : k < t - 1) :
    phase3Val t (k+1) (2*t-2) = phase3Val t k (2*t+k) := by
  rw [phase3Val_right t k hk]
  have h1 : ¬ 2*t-2 < t-1 := by omega
  have h2 : ¬ 2*t-2 < 2*t - 2 := by omega
  unfold phase3Val
  simp [h1,h2]
  omega

theorem phase3Val_step_right (t k : Nat) (hk : k < t - 1) :
    phase3Val t (k+1) (2*t+k) = phase3Val t k (2*t-2) := by
  rw [phase3Val_left t k hk]
  unfold phase3Val
  have h1 : ¬ 2*t+k < t-1 := by omega
  have h2 : ¬ 2*t+k < 2*t - 2 := by omega
  have h3 : ¬ 2*t+k = 2*t - 2 := by omega
  have h4 : ¬ 2*t+k = 2*t - 1 := by omega
  have h5 : 2*t+k < 2*t+(k+1) := by omega
  simp [h1,h2,h3,h4,h5]
  omega

theorem phase3Val_frame (t k pos : Nat) (hk : k < t - 1)
    (hpa : pos ≠ 2*t-2) (hpb : pos ≠ 2*t+k) :
    phase3Val t (k+1) pos = phase3Val t k pos := by
  unfold phase3Val
  split_ifs <;> simp_all <;> omega

theorem phase3Val_step (t k pos : Nat) (hk : k < t - 1) :
    phase3Val t (k+1) pos =
      (if pos = 2*t-2 then phase3Val t k (2*t+k)
      else if pos = 2*t+k then phase3Val t k (2*t-2)
      else phase3Val t k pos) := by
  by_cases hpa : pos = 2*t-2
  · subst pos
    simp [phase3Val_step_left t k hk]
  · by_cases hpb : pos = 2*t+k
    · subst pos
      have htneq : ¬ 2*t+k = 2*t-2 := by omega
      simp [hpa, htneq, phase3Val_step_right t k hk]
    · simp [hpa, hpb, phase3Val_frame t k pos hk hpa hpb]

theorem phase3Val_separated (t k pos : Nat) (hk : k < t - 1)
    (hka : 2*t-2 < pos) (hkb : pos < 2*t+k) :
    phase3Val t k pos < phase3Val t k (2*t-2) ∨
      phase3Val t k (2*t+k) < phase3Val t k pos := by
  rw [phase3Val_left t k hk, phase3Val_right t k hk]
  unfold phase3Val
  split_ifs <;> omega

/-- State after phase 2. -/
def phase2State (t : Nat) : PermutationData t :=
  applyTranspositions t (phase1State t) (phase2Edges t)

/-- The phase-3 spoke edges. -/
def phase3Edges (t : Nat) : List (TranspositionAt t) :=
  intervalMap (t-1) 0 (fun k => posPair t (2*t-2) (2*t+k))

/-- Phase 3 is correct relative to the phase-2 end state. -/
theorem phase3_correct (t : Nat) (ht : t ≠ 0) :
    (∀ i : Pos t,
      ((applyTranspositions t (phase2State t) (phase3Edges t)) i).val =
        phase3Val t (t-1) i.val) ∧
    ChainCovers t (phase2State t) (phase3Edges t) := by
  let aa : Nat → Nat := fun _ => 2*t-2
  let bb : Nat → Nat := fun j => 2*t+j
  have hp2 := (phase2_correct t ht).1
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
  have hinit : ∀ i : Pos t, ((phase2State t) i).val = phase3Val t 0 i.val := by
    intro i
    rw [phase3Val_zero t i.val ht]
    exact hp2 i
  have hstep : ∀ k < t-1, ∀ pos < size t,
      phase3Val t (k+1) pos =
        (if pos = aa (0+k) then phase3Val t k (bb (0+k))
        else if pos = bb (0+k) then phase3Val t k (aa (0+k))
        else phase3Val t k pos) := by
    intro k hk pos hp
    simp [aa, bb]
    exact phase3Val_step t k pos hk
  have hcover : ∀ k < t-1,
      phase3Val t k (aa (0+k)) < phase3Val t k (bb (0+k)) ∧
      (∀ q, aa (0+k) < q → q < bb (0+k) →
        phase3Val t k q < phase3Val t k (aa (0+k)) ∨
        phase3Val t k (bb (0+k)) < phase3Val t k q) := by
    intro k hk
    simp [aa, bb]
    constructor
    · rw [phase3Val_left t k hk, phase3Val_right t k hk]
      omega
    · intro q hqa hqb
      exact phase3Val_separated t k q hk hqa hqb
  have hstateAll := applyTranspositions_intervalMap_model t (phase2State t)
    (phase3Val t) aa bb (t-1) 0 ha hb hpos hinit hstep
  have hcoversAll := chainCovers_intervalMap_model t (phase2State t)
    (phase3Val t) aa bb (t-1) 0 ha hb hpos hinit hstep hcover
  constructor
  · exact hstateAll (t-1) (Nat.le_refl _)
  · exact hcoversAll (t-1) (Nat.le_refl _)

#print axioms phase3_correct


/-- The two phase-3/4 suffix arrays differ only at the `M` offset `2`. -/
theorem nthD_suffix34_eq_of_ne_two (t k : Nat) (hk : k ≠ 2) :
    nthD [1,0,t+3,t+6,t+5,t+4,3,t+7] k 0 =
      nthD [1,0,3*t+6,t+6,t+5,t+4,3,t+7] k 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => exact False.elim (hk rfl)
      | succ k => rfl

/-- Value model during phase 4 after `k` adjacent swaps.  At `k=0` this is
also the state immediately after the phase-3 hub--`M` swap. -/
def phase4Val (t k pos : Nat) : Nat :=
  if pos < 2*t - 1 then pos + t + 8
  else if pos < 2*t - 1 + k then pos + 5 - 2*t
  else if pos = 2*t - 1 + k then 2
  else if pos < 3*t - 1 then pos + 4 - 2*t
  else nthD [1,0,t+3,t+6,t+5,t+4,3,t+7] (pos - (3*t - 1)) 0

theorem phase3Val_end_hub (t : Nat) (ht : t ≠ 0) :
    phase3Val t (t-1) (2*t-2) = t + 3 := by
  unfold phase3Val
  have h1 : ¬ 2*t-2 < t-1 := by omega
  have h2 : ¬ 2*t-2 < 2*t - 2 := by omega
  simp [h1,h2]
  omega

theorem phase3Val_end_M (t : Nat) (ht : t ≠ 0) :
    phase3Val t (t-1) (3*t+1) = 3*t + 6 := by
  unfold phase3Val
  have h1 : ¬ 3*t+1 < t-1 := by omega
  have h2 : ¬ 3*t+1 < 2*t - 2 := by omega
  have h3 : ¬ 3*t+1 = 2*t - 2 := by omega
  have h4 : ¬ 3*t+1 = 2*t - 1 := by omega
  have h5 : ¬ 3*t+1 < 2*t + (t-1) := by omega
  have h6 : ¬ 3*t+1 < 3*t - 1 := by omega
  have hsub : 3*t+1 - (3*t - 1) = 2 := by omega
  simp [h1,h2,h3,h4,h5,h6,hsub,nthD]

theorem phase3Val_end_Mm2 (t : Nat) (ht : t ≠ 0) :
    phase3Val t (t-1) (3*t-1) = 1 := by
  unfold phase3Val
  have h1 : ¬ 3*t-1 < t-1 := by omega
  have h2 : ¬ 3*t-1 < 2*t - 2 := by omega
  have h3 : ¬ 3*t-1 = 2*t - 2 := by omega
  have h4 : ¬ 3*t-1 = 2*t - 1 := by omega
  have h5 : ¬ 3*t-1 < 2*t + (t-1) := by omega
  have h6 : ¬ 3*t-1 < 3*t - 1 := by omega
  have hsub : 3*t-1 - (3*t - 1) = 0 := by omega
  simp [h1,h2,h3,h4,h5,h6,hsub,nthD]

theorem phase3Val_end_Mm1 (t : Nat) (ht : t ≠ 0) :
    phase3Val t (t-1) (3*t) = 0 := by
  unfold phase3Val
  have h1 : ¬ 3*t < t-1 := by omega
  have h2 : ¬ 3*t < 2*t - 2 := by omega
  have h3 : ¬ 3*t = 2*t - 2 := by omega
  have h4 : ¬ 3*t = 2*t - 1 := by omega
  have h5 : ¬ 3*t < 2*t + (t-1) := by omega
  have h6 : ¬ 3*t < 3*t - 1 := by omega
  have hsub : 3*t - (3*t - 1) = 1 := by omega
  simp [h1,h2,h3,h4,h5,h6,hsub,nthD]

theorem phase4Val_zero_hub (t : Nat) (ht : t ≠ 0) :
    phase4Val t 0 (2*t-2) = 3*t + 6 := by
  unfold phase4Val
  have h1 : 2*t-2 < 2*t - 1 := by omega
  simp [h1]
  omega

theorem phase4Val_zero_M (t : Nat) (ht : t ≠ 0) :
    phase4Val t 0 (3*t+1) = t + 3 := by
  unfold phase4Val
  have h1 : ¬ 3*t+1 < 2*t - 1 := by omega
  have h2 : ¬ 3*t+1 < 2*t - 1 + 0 := by omega
  have h3 : ¬ 3*t+1 = 2*t - 1 + 0 := by omega
  have h4 : ¬ 3*t+1 < 3*t - 1 := by omega
  have hsub : 3*t+1 - (3*t - 1) = 2 := by omega
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, hsub]
  rfl

/-- Away from the two swapped endpoints, the hub--`M` transition is a frame. -/
theorem phase4Val_zero_eq_phase3_end_of_ne (t pos : Nat) (ht : t ≠ 0)
    (hpos : pos < size t) (hpa : pos ≠ 2*t-2) (hpb : pos ≠ 3*t+1) :
    phase4Val t 0 pos = phase3Val t (t-1) pos := by
  by_cases hsuf : pos < 3*t - 1
  · unfold phase4Val phase3Val
    split_ifs <;> simp_all <;> omega
  · have hk2 : pos - (3*t - 1) ≠ 2 := by
      intro hk
      apply hpb
      unfold size at hpos
      omega
    unfold phase4Val phase3Val
    have h1 : ¬ pos < 2*t - 1 := by omega
    have h2 : ¬ pos < 2*t - 1 + 0 := by omega
    have h3 : ¬ pos = 2*t - 1 + 0 := by omega
    have h4 : ¬ pos < 3*t - 1 := hsuf
    have h5 : ¬ pos < t - 1 := by omega
    have h6 : ¬ pos < 2*t - 2 := by omega
    have h7 : ¬ pos = 2*t - 2 := hpa
    have h8 : ¬ pos = 2*t - 1 := by omega
    have h9 : ¬ pos < 2*t + (t-1) := by omega
    simp [h1,h2,h3,h4,h5,h6,h7,h8,h9]
    exact nthD_suffix34_eq_of_ne_two t (pos - (3*t - 1)) hk2

/-- Every position strictly between `h` and `M` in the phase-3 end state lies
below the hub value. -/
theorem phase3Val_end_between_hM_lt (t q : Nat) (ht : t ≠ 0)
    (hqh : 2*t-2 < q) (hqM : q < 3*t+1) :
    phase3Val t (t-1) q < t + 3 := by
  by_cases hsuf : q < 3*t - 1
  · unfold phase3Val
    split_ifs <;> omega
  · have hqcase : q = 3*t - 1 ∨ q = 3*t := by omega
    rcases hqcase with rfl | rfl
    · rw [phase3Val_end_Mm2 t ht]
      omega
    · rw [phase3Val_end_Mm1 t ht]
      omega

/-- State after phase 3. -/
def phase3State (t : Nat) : PermutationData t :=
  applyTranspositions t (phase2State t) (phase3Edges t)

/-- The single hub--`M` edge at the end of phase 3. -/
def phase3HMEdge (t : Nat) : List (TranspositionAt t) :=
  [(posOf t (2*t-2), posOf t (3*t+1))]

/-- The hub--`M` swap is a separated upward cover, and after it the state is
exactly the initial phase-4 model. -/
theorem phase3HM_correct (t : Nat) (ht : t ≠ 0) :
    (∀ i : Pos t,
      ((applyTranspositions t (phase3State t) (phase3HMEdge t)) i).val =
        phase4Val t 0 i.val) ∧
    ChainCovers t (phase3State t) (phase3HMEdge t) := by
  have hp3raw := (phase3_correct t ht).1
  have hp3 : ∀ i : Pos t, ((phase3State t) i).val = phase3Val t (t-1) i.val := by
    intro i
    exact hp3raw i
  have hhublt : 2*t-2 < size t := by unfold size; omega
  have hMlt : 3*t+1 < size t := by unfold size; omega
  have hhubval : (posOf t (2*t-2)).val = 2*t-2 := posOf_val_of_lt t _ hhublt
  have hMval : (posOf t (3*t+1)).val = 3*t+1 := posOf_val_of_lt t _ hMlt
  have hu_hub : ((phase3State t) (posOf t (2*t-2))).val = t + 3 := by
    rw [hp3, hhubval]
    exact phase3Val_end_hub t ht
  have hu_M : ((phase3State t) (posOf t (3*t+1))).val = 3*t + 6 := by
    rw [hp3, hMval]
    exact phase3Val_end_M t ht
  constructor
  · intro i
    simp [phase3HMEdge, applyTranspositions]
    by_cases hia : i.val = 2*t-2
    · have hipos : i = posOf t (2*t-2) := by
        apply Fin.ext
        rw [hia, hhubval]
      have htrans : ((transposePositions t (phase3State t)
          (posOf t (2*t-2)) (posOf t (3*t+1))) i).val =
          ((phase3State t) (posOf t (3*t+1))).val := by
        simp [transposePositions, hipos, hhubval]
      rw [htrans, hu_M]
      have hiphase : phase4Val t 0 i.val = 3*t + 6 := by
        rw [hia]
        exact phase4Val_zero_hub t ht
      exact hiphase.symm
    · by_cases hib : i.val = 3*t+1
      · have hipos : i = posOf t (3*t+1) := by
          apply Fin.ext
          rw [hib, hMval]
        have hbne : 3*t+1 ≠ 2*t-2 := by omega
        have htrans : ((transposePositions t (phase3State t)
            (posOf t (2*t-2)) (posOf t (3*t+1))) i).val =
            ((phase3State t) (posOf t (2*t-2))).val := by
          simp [transposePositions, hipos, hhubval, hMval, hbne]
        rw [htrans, hu_hub]
        have hiphase : phase4Val t 0 i.val = t + 3 := by
          rw [hib]
          exact phase4Val_zero_M t ht
        exact hiphase.symm
      · have htrans : ((transposePositions t (phase3State t)
            (posOf t (2*t-2)) (posOf t (3*t+1))) i).val =
            ((phase3State t) i).val := by
          simp [transposePositions, hhubval, hMval, hia, hib]
        rw [htrans, hp3 i]
        exact (phase4Val_zero_eq_phase3_end_of_ne t i.val ht i.isLt hia hib).symm
  · unfold phase3HMEdge ChainCovers
    constructor
    · constructor
      · rw [hhubval, hMval]
        omega
      · constructor
        · rw [hu_hub, hu_M]
          omega
        · intro q hqa hqb
          rw [hhubval] at hqa
          rw [hMval] at hqb
          left
          rw [hp3 q, hu_hub]
          exact phase3Val_end_between_hM_lt t q.val ht hqa hqb
    · trivial

#print axioms phase3HM_correct



theorem phase4Val_left (t k : Nat) (hk : k < t - 1) :
    phase4Val t k (2*t-1+k) = 2 := by
  unfold phase4Val
  have h1 : ¬ 2*t-1+k < 2*t - 1 := by omega
  have h2 : ¬ 2*t-1+k < 2*t - 1 + k := by omega
  simp [h1,h2]

theorem phase4Val_right (t k : Nat) (hk : k < t - 1) :
    phase4Val t k (2*t+k) = k + 4 := by
  unfold phase4Val
  have h1 : ¬ 2*t+k < 2*t - 1 := by omega
  have h2 : ¬ 2*t+k < 2*t - 1 + k := by omega
  have h3 : ¬ 2*t+k = 2*t - 1 + k := by omega
  have h4 : 2*t+k < 3*t - 1 := by omega
  have h5 : ¬ 2*t = 2*t - 1 := by omega
  simp [h1,h2,h3,h4,h5]
  omega

theorem phase4Val_step_left (t k : Nat) (hk : k < t - 1) :
    phase4Val t (k+1) (2*t-1+k) = phase4Val t k (2*t+k) := by
  rw [phase4Val_right t k hk]
  unfold phase4Val
  have h1 : ¬ 2*t-1+k < 2*t - 1 := by omega
  have h2 : 2*t-1+k < 2*t - 1 + (k+1) := by omega
  simp [h1,h2]
  omega

theorem phase4Val_step_right (t k : Nat) (hk : k < t - 1) :
    phase4Val t (k+1) (2*t+k) = phase4Val t k (2*t-1+k) := by
  rw [phase4Val_left t k hk]
  unfold phase4Val
  have h1 : ¬ 2*t+k < 2*t - 1 := by omega
  have h2 : ¬ 2*t+k < 2*t - 1 + (k+1) := by omega
  have h3 : 2*t+k = 2*t - 1 + (k+1) := by omega
  simp [h1,h2,h3]

theorem phase4Val_frame (t k pos : Nat) (hk : k < t - 1)
    (hpa : pos ≠ 2*t-1+k) (hpb : pos ≠ 2*t+k) :
    phase4Val t (k+1) pos = phase4Val t k pos := by
  unfold phase4Val
  split_ifs <;> simp_all <;> omega

theorem phase4Val_step (t k pos : Nat) (hk : k < t - 1) :
    phase4Val t (k+1) pos =
      (if pos = 2*t-1+k then phase4Val t k (2*t+k)
      else if pos = 2*t+k then phase4Val t k (2*t-1+k)
      else phase4Val t k pos) := by
  by_cases hpa : pos = 2*t-1+k
  · subst pos
    simp [phase4Val_step_left t k hk]
  · by_cases hpb : pos = 2*t+k
    · subst pos
      have hneq : ¬ 2*t+k = 2*t - 1 + k := by omega
      have hneq2 : ¬ 2*t = 2*t - 1 := by omega
      simp [hpa, hneq, hneq2, phase4Val_step_right t k hk]
    · simp [hpa, hpb, phase4Val_frame t k pos hk hpa hpb]

/-- State after the phase-3 hub--`M` edge. -/
def phase3HMState (t : Nat) : PermutationData t :=
  applyTranspositions t (phase3State t) (phase3HMEdge t)

/-- The phase-4 adjacent-walk edges. -/
def phase4Edges (t : Nat) : List (TranspositionAt t) :=
  intervalMap (t-1) (2*t-1) (fun i => posPair t i (i+1))

/-- Phase 4 is correct relative to the post-hub--`M` state. -/
theorem phase4_correct (t : Nat) (ht : t ≠ 0) :
    (∀ i : Pos t,
      ((applyTranspositions t (phase3HMState t) (phase4Edges t)) i).val =
        phase4Val t (t-1) i.val) ∧
    ChainCovers t (phase3HMState t) (phase4Edges t) := by
  let aa : Nat → Nat := fun j => j
  let bb : Nat → Nat := fun j => j+1
  have hpHMraw := (phase3HM_correct t ht).1
  have hpHM : ∀ i : Pos t, ((phase3HMState t) i).val = phase4Val t 0 i.val := by
    intro i
    exact hpHMraw i
  have ha : ∀ k < t-1, aa ((2*t-1)+k) < size t := by
    intro k hk
    simp [aa, size]
    omega
  have hb : ∀ k < t-1, bb ((2*t-1)+k) < size t := by
    intro k hk
    simp [bb, size]
    omega
  have hpos : ∀ k < t-1, aa ((2*t-1)+k) < bb ((2*t-1)+k) := by
    intro k hk
    simp [aa, bb]
  have hinit : ∀ i : Pos t, ((phase3HMState t) i).val = phase4Val t 0 i.val := hpHM
  have hstep : ∀ k < t-1, ∀ pos < size t,
      phase4Val t (k+1) pos =
        (if pos = aa ((2*t-1)+k) then phase4Val t k (bb ((2*t-1)+k))
        else if pos = bb ((2*t-1)+k) then phase4Val t k (aa ((2*t-1)+k))
        else phase4Val t k pos) := by
    intro k hk pos hp
    simp [aa, bb]
    have hbeq : 2*t - 1 + k + 1 = 2*t + k := by omega
    rw [hbeq]
    exact phase4Val_step t k pos hk
  have hcover : ∀ k < t-1,
      phase4Val t k (aa ((2*t-1)+k)) < phase4Val t k (bb ((2*t-1)+k)) ∧
      (∀ q, aa ((2*t-1)+k) < q → q < bb ((2*t-1)+k) →
        phase4Val t k q < phase4Val t k (aa ((2*t-1)+k)) ∨
        phase4Val t k (bb ((2*t-1)+k)) < phase4Val t k q) := by
    intro k hk
    simp [aa, bb]
    have hbeq : 2*t - 1 + k + 1 = 2*t + k := by omega
    rw [hbeq]
    constructor
    · rw [phase4Val_left t k hk, phase4Val_right t k hk]
      omega
    · intro q hqa hqb
      omega
  have hstateAll := applyTranspositions_intervalMap_model t (phase3HMState t)
    (phase4Val t) aa bb (t-1) (2*t-1) ha hb hpos hinit hstep
  have hcoversAll := chainCovers_intervalMap_model t (phase3HMState t)
    (phase4Val t) aa bb (t-1) (2*t-1) ha hb hpos hinit hstep hcover
  constructor
  · exact hstateAll (t-1) (Nat.le_refl _)
  · exact hcoversAll (t-1) (Nat.le_refl _)

#print axioms phase4_correct



/-- The phase-4 and post-`(r,M)` suffix arrays differ only at the `M` offset `2`. -/
theorem nthD_suffix45_eq_of_ne_two (t k : Nat) (hk : k ≠ 2) :
    nthD [1,0,2,t+6,t+5,t+4,3,t+7] k 0 =
      nthD [1,0,t+3,t+6,t+5,t+4,3,t+7] k 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => exact False.elim (hk rfl)
      | succ k => rfl

/-- Value model immediately after the `(r,M)` swap.  This is the initial state
for the nine-swap suffix rearrangement. -/
def suffixStartVal (t pos : Nat) : Nat :=
  if pos < 2*t - 1 then pos + t + 8
  else if pos < 3*t - 1 then pos + 5 - 2*t
  else nthD [1,0,2,t+6,t+5,t+4,3,t+7] (pos - (3*t - 1)) 0

theorem phase4Val_end_r (t : Nat) (ht : t ≠ 0) :
    phase4Val t (t-1) (3*t-2) = 2 := by
  unfold phase4Val
  have h1 : ¬ 3*t-2 < 2*t - 1 := by omega
  have h2 : ¬ 3*t-2 < 2*t - 1 + (t-1) := by omega
  have h3 : 3*t-2 = 2*t - 1 + (t-1) := by omega
  rw [if_neg h1, if_neg h2, if_pos h3]

theorem phase4Val_end_M (t : Nat) (ht : t ≠ 0) :
    phase4Val t (t-1) (3*t+1) = t + 3 := by
  unfold phase4Val
  have h1 : ¬ 3*t+1 < 2*t - 1 := by omega
  have h2 : ¬ 3*t+1 < 2*t - 1 + (t-1) := by omega
  have h3 : ¬ 3*t+1 = 2*t - 1 + (t-1) := by omega
  have h4 : ¬ 3*t+1 < 3*t - 1 := by omega
  have hsub : 3*t+1 - (3*t - 1) = 2 := by omega
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, hsub]
  rfl

theorem phase4Val_end_Mm2 (t : Nat) (ht : t ≠ 0) :
    phase4Val t (t-1) (3*t-1) = 1 := by
  unfold phase4Val
  have h1 : ¬ 3*t-1 < 2*t - 1 := by omega
  have h2 : ¬ 3*t-1 < 2*t - 1 + (t-1) := by omega
  have h3 : ¬ 3*t-1 = 2*t - 1 + (t-1) := by omega
  have h4 : ¬ 3*t-1 < 3*t - 1 := by omega
  have hsub : 3*t-1 - (3*t - 1) = 0 := by omega
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, hsub]
  rfl

theorem phase4Val_end_Mm1 (t : Nat) (ht : t ≠ 0) :
    phase4Val t (t-1) (3*t) = 0 := by
  unfold phase4Val
  have h1 : ¬ 3*t < 2*t - 1 := by omega
  have h2 : ¬ 3*t < 2*t - 1 + (t-1) := by omega
  have h3 : ¬ 3*t = 2*t - 1 + (t-1) := by omega
  have h4 : ¬ 3*t < 3*t - 1 := by omega
  have hsub : 3*t - (3*t - 1) = 1 := by omega
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, hsub]
  rfl

theorem suffixStartVal_r (t : Nat) (ht : t ≠ 0) :
    suffixStartVal t (3*t-2) = t + 3 := by
  unfold suffixStartVal
  have h1 : ¬ 3*t-2 < 2*t - 1 := by omega
  have h2 : 3*t-2 < 3*t - 1 := by omega
  rw [if_neg h1, if_pos h2]
  omega

theorem suffixStartVal_M (t : Nat) (ht : t ≠ 0) :
    suffixStartVal t (3*t+1) = 2 := by
  unfold suffixStartVal
  have h1 : ¬ 3*t+1 < 2*t - 1 := by omega
  have h2 : ¬ 3*t+1 < 3*t - 1 := by omega
  have hsub : 3*t+1 - (3*t - 1) = 2 := by omega
  rw [if_neg h1, if_neg h2, hsub]
  rfl

/-- Away from `r` and `M`, the `(r,M)` transition is a frame. -/
theorem suffixStartVal_eq_phase4End_of_ne (t pos : Nat) (ht : t ≠ 0)
    (hpos : pos < size t) (hpr : pos ≠ 3*t-2) (hpM : pos ≠ 3*t+1) :
    suffixStartVal t pos = phase4Val t (t-1) pos := by
  by_cases hsuf : pos < 3*t - 1
  · unfold suffixStartVal phase4Val
    split_ifs <;> simp_all <;> omega
  · have hk2 : pos - (3*t - 1) ≠ 2 := by
      intro hk
      apply hpM
      unfold size at hpos
      omega
    unfold suffixStartVal phase4Val
    have h1 : ¬ pos < 2*t - 1 := by omega
    have h2 : ¬ pos < 3*t - 1 := hsuf
    have h3 : ¬ pos < 2*t - 1 + (t-1) := by omega
    have h4 : ¬ pos = 2*t - 1 + (t-1) := by omega
    simp [h1,h2,h3,h4]
    exact nthD_suffix45_eq_of_ne_two t (pos - (3*t - 1)) hk2

/-- Every position strictly between `r` and `M` in the phase-4 end state lies
below the walking value `2`. -/
theorem phase4Val_end_between_rM_lt (t q : Nat) (ht : t ≠ 0)
    (hqr : 3*t-2 < q) (hqM : q < 3*t+1) :
    phase4Val t (t-1) q < 2 := by
  have hqcase : q = 3*t - 1 ∨ q = 3*t := by omega
  rcases hqcase with rfl | rfl
  · rw [phase4Val_end_Mm2 t ht]
    omega
  · rw [phase4Val_end_Mm1 t ht]
    omega

/-- State after the phase-4 adjacent walk. -/
def phase4State (t : Nat) : PermutationData t :=
  applyTranspositions t (phase3HMState t) (phase4Edges t)

/-- The single `(r,M)` edge at the end of phase 4. -/
def phase4RMEdge (t : Nat) : List (TranspositionAt t) :=
  [(posOf t (3*t-2), posOf t (3*t+1))]

/-- The `(r,M)` swap is a separated upward cover, after which the state is the
initial suffix-rearrangement model. -/
theorem phase4RM_correct (t : Nat) (ht : t ≠ 0) :
    (∀ i : Pos t,
      ((applyTranspositions t (phase4State t) (phase4RMEdge t)) i).val =
        suffixStartVal t i.val) ∧
    ChainCovers t (phase4State t) (phase4RMEdge t) := by
  have hp4raw := (phase4_correct t ht).1
  have hp4 : ∀ i : Pos t, ((phase4State t) i).val = phase4Val t (t-1) i.val := by
    intro i
    exact hp4raw i
  have hrlt : 3*t-2 < size t := by unfold size; omega
  have hMlt : 3*t+1 < size t := by unfold size; omega
  have hrval : (posOf t (3*t-2)).val = 3*t-2 := posOf_val_of_lt t _ hrlt
  have hMval : (posOf t (3*t+1)).val = 3*t+1 := posOf_val_of_lt t _ hMlt
  have hu_r : ((phase4State t) (posOf t (3*t-2))).val = 2 := by
    rw [hp4, hrval]
    exact phase4Val_end_r t ht
  have hu_M : ((phase4State t) (posOf t (3*t+1))).val = t + 3 := by
    rw [hp4, hMval]
    exact phase4Val_end_M t ht
  constructor
  · intro i
    simp [phase4RMEdge, applyTranspositions]
    by_cases hia : i.val = 3*t-2
    · have hipos : i = posOf t (3*t-2) := by
        apply Fin.ext
        rw [hia, hrval]
      have htrans : ((transposePositions t (phase4State t)
          (posOf t (3*t-2)) (posOf t (3*t+1))) i).val =
          ((phase4State t) (posOf t (3*t+1))).val := by
        simp [transposePositions, hipos, hrval]
      rw [htrans, hu_M]
      have hiphase : suffixStartVal t i.val = t + 3 := by
        rw [hia]
        exact suffixStartVal_r t ht
      exact hiphase.symm
    · by_cases hib : i.val = 3*t+1
      · have hipos : i = posOf t (3*t+1) := by
          apply Fin.ext
          rw [hib, hMval]
        have hbne : 3*t+1 ≠ 3*t-2 := by omega
        have htrans : ((transposePositions t (phase4State t)
            (posOf t (3*t-2)) (posOf t (3*t+1))) i).val =
            ((phase4State t) (posOf t (3*t-2))).val := by
          simp [transposePositions, hipos, hrval, hMval, hbne]
        rw [htrans, hu_r]
        have hiphase : suffixStartVal t i.val = 2 := by
          rw [hib]
          exact suffixStartVal_M t ht
        exact hiphase.symm
      · have htrans : ((transposePositions t (phase4State t)
            (posOf t (3*t-2)) (posOf t (3*t+1))) i).val =
            ((phase4State t) i).val := by
          simp [transposePositions, hrval, hMval, hia, hib]
        rw [htrans, hp4 i]
        exact (suffixStartVal_eq_phase4End_of_ne t i.val ht i.isLt hia hib).symm
  · unfold phase4RMEdge ChainCovers
    constructor
    · constructor
      · rw [hrval, hMval]
        omega
      · constructor
        · rw [hu_r, hu_M]
          omega
        · intro q hqa hqb
          rw [hrval] at hqa
          rw [hMval] at hqb
          left
          rw [hp4 q, hu_r]
          exact phase4Val_end_between_rM_lt t q.val ht hqa hqb
    · trivial

#print axioms phase4RM_correct



/-- Values in the eight-entry suffix after `k` suffix-rearrangement swaps. -/
def suffixVals (t : Nat) : Nat → List Nat
  | 0 => [1,0,2,t+6,t+5,t+4,3,t+7]
  | 1 => [2,0,1,t+6,t+5,t+4,3,t+7]
  | 2 => [t+4,0,1,t+6,t+5,2,3,t+7]
  | 3 => [t+4,1,0,t+6,t+5,2,3,t+7]
  | 4 => [t+4,t+5,0,t+6,1,2,3,t+7]
  | 5 => [t+4,t+5,t+6,0,1,2,3,t+7]
  | 6 => [t+4,t+5,t+6,1,0,2,3,t+7]
  | 7 => [t+4,t+5,t+6,2,0,1,3,t+7]
  | 8 => [t+4,t+5,t+6,3,0,1,2,t+7]
  | _ => [t+4,t+5,t+6,t+7,0,1,2,3]

/-- Left suffix offset of the `k`th finite rearrangement swap. -/
def suffixAOffset : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 3
  | 7 => 3
  | 8 => 3
  | _ => 0

/-- Right suffix offset of the `k`th finite rearrangement swap. -/
def suffixBOffset : Nat → Nat
  | 0 => 2
  | 1 => 5
  | 2 => 2
  | 3 => 4
  | 4 => 3
  | 5 => 4
  | 6 => 5
  | 7 => 6
  | 8 => 7
  | _ => 0

/-- Left endpoint of the `k`th suffix swap, as a position. -/
def suffixEdgeA (t k : Nat) : Nat := 3*t - 1 + suffixAOffset k

/-- Right endpoint of the `k`th suffix swap, as a position. -/
def suffixEdgeB (t k : Nat) : Nat := 3*t - 1 + suffixBOffset k

/-- Full value model after `k` suffix-rearrangement swaps. -/
def suffixVal (t k pos : Nat) : Nat :=
  if pos < 2*t - 1 then pos + t + 8
  else if pos < 3*t - 1 then pos + 5 - 2*t
  else nthD (suffixVals t k) (pos - (3*t - 1)) 0

theorem suffixVal_nonsuffix_eq (t k₁ k₂ pos : Nat) (hp : pos < 3*t - 1) :
    suffixVal t k₁ pos = suffixVal t k₂ pos := by
  unfold suffixVal
  simp [hp]

theorem suffixVal_at_offset (t k q : Nat) :
    suffixVal t k (3*t - 1 + q) = nthD (suffixVals t k) q 0 := by
  unfold suffixVal
  have h1 : ¬ 3*t - 1 + q < 2*t - 1 := by omega
  have h2 : ¬ 3*t - 1 + q < 3*t - 1 := by omega
  have hsub : 3*t - 1 + q - (3*t - 1) = q := by omega
  rw [if_neg h1, if_neg h2, hsub]

theorem suffixVals_succ_eq_swap (t k : Nat) (hk : k < 9) :
    suffixVals t (k+1) =
      (suffixVals t k).swap (suffixAOffset k) (suffixBOffset k) := by
  interval_cases k <;> rfl

theorem suffixVals_length_of_lt_nine (t k : Nat) (hk : k < 9) :
    (suffixVals t k).length = 8 := by
  interval_cases k <;> rfl

theorem suffixAOffset_lt (k : Nat) (hk : k < 9) : suffixAOffset k < 8 := by
  interval_cases k <;> decide

theorem suffixBOffset_lt (k : Nat) (hk : k < 9) : suffixBOffset k < 8 := by
  interval_cases k <;> decide

theorem suffixAOffset_lt_BOffset (k : Nat) (hk : k < 9) :
    suffixAOffset k < suffixBOffset k := by
  interval_cases k <;> decide

/-- Pointwise correctness of one suffix-rearrangement swap. -/
theorem suffixVal_step (t k pos : Nat) (ht : t ≠ 0) (hk : k < 9)
    (hpos : pos < size t) :
    suffixVal t (k+1) pos =
      (if pos = suffixEdgeA t k then suffixVal t k (suffixEdgeB t k)
      else if pos = suffixEdgeB t k then suffixVal t k (suffixEdgeA t k)
      else suffixVal t k pos) := by
  by_cases hp : pos < 3*t - 1
  · have ha_ne : pos ≠ suffixEdgeA t k := by
      unfold suffixEdgeA
      omega
    have hb_ne : pos ≠ suffixEdgeB t k := by
      unfold suffixEdgeB
      omega
    rw [if_neg ha_ne, if_neg hb_ne]
    exact suffixVal_nonsuffix_eq t (k+1) k pos hp
  · let q := pos - (3*t - 1)
    have hq : q < 8 := by
      dsimp [q]
      unfold size at hpos
      omega
    have hpq : pos = 3*t - 1 + q := by
      dsimp [q]
      omega
    rw [hpq]
    simp only [suffixEdgeA, suffixEdgeB]
    rw [suffixVal_at_offset t (k+1) q,
      suffixVals_succ_eq_swap t k hk,
      suffixVal_at_offset t k (suffixBOffset k),
      suffixVal_at_offset t k (suffixAOffset k),
      suffixVal_at_offset t k q]
    have hlen : (suffixVals t k).length = 8 := suffixVals_length_of_lt_nine t k hk
    have hao : suffixAOffset k < (suffixVals t k).length := by
      rw [hlen]
      exact suffixAOffset_lt k hk
    have hbo : suffixBOffset k < (suffixVals t k).length := by
      rw [hlen]
      exact suffixBOffset_lt k hk
    have hqarr : q < (suffixVals t k).length := by
      rw [hlen]
      exact hq
    rw [nthD_swap_valid_nat (suffixVals t k) (suffixAOffset k) (suffixBOffset k) q
      hao hbo hqarr]
    simp

#print axioms suffixVal_step



/-- The endpoints of every finite suffix swap are upward in the corresponding
state. -/
theorem suffixVal_endpoints_up (t k : Nat) (ht : t ≠ 0) (hk : k < 9) :
    suffixVal t k (suffixEdgeA t k) < suffixVal t k (suffixEdgeB t k) := by
  unfold suffixEdgeA suffixEdgeB
  rw [suffixVal_at_offset t k (suffixAOffset k),
    suffixVal_at_offset t k (suffixBOffset k)]
  interval_cases k <;> simp [suffixVals, suffixAOffset, suffixBOffset, nthD] <;> omega

/-- Every intervening entry in every finite suffix swap is separated from the
open interval between the endpoint values. -/
theorem suffixVal_separated (t k q : Nat) (ht : t ≠ 0) (hk : k < 9)
    (hqa : suffixEdgeA t k < q) (hqb : q < suffixEdgeB t k) :
    suffixVal t k q < suffixVal t k (suffixEdgeA t k) ∨
      suffixVal t k (suffixEdgeB t k) < suffixVal t k q := by
  unfold suffixEdgeA at hqa
  unfold suffixEdgeB at hqb
  have hqlo : 3*t - 1 ≤ q := by
    have hao0 : 0 ≤ suffixAOffset k := Nat.zero_le _
    omega
  let z := q - (3*t - 1)
  have hz : z < 8 := by
    dsimp [z]
    have hbmax : suffixBOffset k ≤ 7 := by
      interval_cases k <;> decide
    omega
  have hpq : q = 3*t - 1 + z := by
    dsimp [z]
    omega
  rw [hpq, suffixVal_at_offset t k z]
  unfold suffixEdgeA suffixEdgeB
  rw [suffixVal_at_offset t k (suffixAOffset k),
    suffixVal_at_offset t k (suffixBOffset k)]
  interval_cases k <;> interval_cases z <;>
    simp_all [suffixVals, suffixAOffset, suffixBOffset, nthD] <;> omega

#print axioms suffixVal_endpoints_up
#print axioms suffixVal_separated



theorem suffixVal_zero_eq_suffixStart (t pos : Nat) :
    suffixVal t 0 pos = suffixStartVal t pos := rfl

/-- State immediately before the nine finite suffix rearrangement swaps. -/
def phase4RMState (t : Nat) : PermutationData t :=
  applyTranspositions t (phase4State t) (phase4RMEdge t)

/-- The nine finite suffix-rearrangement edges in their displayed order. -/
def suffixEdges (t : Nat) : List (TranspositionAt t) :=
  intervalMap 9 0 (fun j => posPair t (suffixEdgeA t j) (suffixEdgeB t j))

/-- Symbolic verification of the nine finite suffix swaps. -/
theorem suffix_correct (t : Nat) (ht : t ≠ 0) :
    (∀ i : Pos t,
      ((applyTranspositions t (phase4RMState t) (suffixEdges t)) i).val =
        suffixVal t 9 i.val) ∧
    ChainCovers t (phase4RMState t) (suffixEdges t) := by
  let aa : Nat → Nat := fun j => suffixEdgeA t j
  let bb : Nat → Nat := fun j => suffixEdgeB t j
  have hinit0 := (phase4RM_correct t ht).1
  have hinit : ∀ i : Pos t, ((phase4RMState t) i).val = suffixVal t 0 i.val := by
    intro i
    rw [suffixVal_zero_eq_suffixStart]
    exact hinit0 i
  have ha : ∀ k < 9, aa (0+k) < size t := by
    intro k hk
    simp [aa]
    interval_cases k <;> simp [suffixEdgeA, suffixAOffset, size] <;> omega
  have hb : ∀ k < 9, bb (0+k) < size t := by
    intro k hk
    simp [bb]
    interval_cases k <;> simp [suffixEdgeB, suffixBOffset, size] <;> omega
  have hpos : ∀ k < 9, aa (0+k) < bb (0+k) := by
    intro k hk
    simp [aa, bb]
    interval_cases k <;> simp [suffixEdgeA, suffixEdgeB, suffixAOffset, suffixBOffset] <;> omega
  have hstep : ∀ k < 9, ∀ pos < size t,
      suffixVal t (k+1) pos =
        (if pos = aa (0+k) then suffixVal t k (bb (0+k))
        else if pos = bb (0+k) then suffixVal t k (aa (0+k))
        else suffixVal t k pos) := by
    intro k hk pos hp
    simpa [aa, bb] using suffixVal_step t k pos ht hk hp
  have hcover : ∀ k < 9,
      suffixVal t k (aa (0+k)) < suffixVal t k (bb (0+k)) ∧
      (∀ q, aa (0+k) < q → q < bb (0+k) →
        suffixVal t k q < suffixVal t k (aa (0+k)) ∨
        suffixVal t k (bb (0+k)) < suffixVal t k q) := by
    intro k hk
    simpa [aa, bb] using (⟨suffixVal_endpoints_up t k ht hk,
      fun q hqa hqb => suffixVal_separated t k q ht hk hqa hqb⟩ :
      suffixVal t k (suffixEdgeA t k) < suffixVal t k (suffixEdgeB t k) ∧
      (∀ q, suffixEdgeA t k < q → q < suffixEdgeB t k →
        suffixVal t k q < suffixVal t k (suffixEdgeA t k) ∨
        suffixVal t k (suffixEdgeB t k) < suffixVal t k q))
  have hstateAll := applyTranspositions_intervalMap_model t (phase4RMState t)
    (suffixVal t) aa bb 9 0 ha hb hpos hinit hstep
  have hcoversAll := chainCovers_intervalMap_model t (phase4RMState t)
    (suffixVal t) aa bb 9 0 ha hb hpos hinit hstep hcover
  constructor
  · exact hstateAll 9 (Nat.le_refl _)
  · exact hcoversAll 9 (Nat.le_refl _)

#print axioms suffix_correct


end KLGenusZeroFamily
