module

public import YMFlow.Paper.Defs.S13Cube
public import YMFlow.M1.Defs.Gauge
public import YMFlow.Lib.LatticeSym.RW1
import YMFlow.Lib.Misc.Misc01

/-!
# l.quadtransfer: the plaquettes of `rootSteps` lie in the cube

For an internal link `(y, i)` of `Y_R` (M1 `InBox`), every plaquette of `rootSteps f y i` (13:207-214) has its
four vertices in `Y_R`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow

theorem inCube_vert {R : ℕ} {y : Pt ℤ} {i i' : Dir} (hne : i ≠ i') (hy : InCube 0 R y)
    (hy' : InCube 0 R (y + unit i)) (s t : ℤ) (hs : s = 0 ∨ s = 1)
    (ht : t = 0 ∨ (t = -1 ∧ 0 < y i') ∨ (t = 1 ∧ y i' < 0)) :
    InCube 0 R (y + s • unit i + t • unit i') := by
  intro a
  have h1 := hy a
  have h2 := hy' a
  have h3 := hy i'
  simp only [Pi.add_apply, Pi.zero_apply, sub_zero, Pi.smul_apply, smul_eq_mul, Lib.Misc.unit_apply, abs_le] at h1 h2 h3 ⊢
  by_cases hai : a = i
  · subst hai
    simp only [if_true, if_neg hne] at h2 ⊢
    omega
  · by_cases hai' : a = i'
    · subst hai'
      simp only [if_true, if_neg (Ne.symm hne)] at h2 ⊢
      omega
    · simp only [if_neg hai, if_neg hai'] at h2 ⊢
      omega

/-- **The plaquettes of `rootSteps` lie in the cube.** -/
theorem rootSteps_plaqWithin {R : ℕ} : ∀ (f : ℕ) (y : Pt ℤ) (i : Dir), InCube 0 R y →
    InCube 0 R (y + unit i) → ∀ s ∈ rootSteps f y i, PlaqWithin (InCube 0 R) s.1 := by
  intro f
  induction f with
  | zero => intro y i _ _ s hs; simp [rootSteps] at hs
  | succ f ih =>
    intro y i hy hy' s hs
    simp only [rootSteps] at hs
    split at hs
    · simp at hs
    · rename_i i' hfind
      have hp := List.find?_some hfind
      simp only [decide_eq_true_eq] at hp
      have hne : i ≠ i' := ne_of_lt hp.1
      have V := inCube_vert (R := R) hne hy hy'
      have e00 : y = y + (0 : ℤ) • unit i + (0 : ℤ) • unit i' := by simp
      have e10 : y + unit i = y + (1 : ℤ) • unit i + (0 : ℤ) • unit i' := by simp
      split_ifs at hs with h1 h2
      · rcases List.mem_cons.1 hs with rfl | hs
        · have e0 : y - unit i' = y + (0 : ℤ) • unit i + (-1 : ℤ) • unit i' := by
            funext a; simp [sub_eq_add_neg]
          have e1 : y - unit i' + unit i = y + (1 : ℤ) • unit i + (-1 : ℤ) • unit i' := by
            funext a; simp; ring
          have e2 : y - unit i' + unit i' = y + (0 : ℤ) • unit i + (0 : ℤ) • unit i' := by
            funext a; simp
          have e3 : y - unit i' + unit i + unit i' = y + (1 : ℤ) • unit i + (0 : ℤ) • unit i' := by
            funext a; simp; ring
          refine YMFlow.Lib.LatticeSym.plaqWithin_of h1 ?_ ?_ ?_ ?_
          · rw [e0]; exact V _ _ (Or.inl rfl) (Or.inr (Or.inl ⟨rfl, h2⟩))
          · rw [e1]; exact V _ _ (Or.inr rfl) (Or.inr (Or.inl ⟨rfl, h2⟩))
          · rw [e2]; exact V _ _ (Or.inl rfl) (Or.inl rfl)
          · rw [e3]; exact V _ _ (Or.inr rfl) (Or.inl rfl)
        · have e0 : y - unit i' = y + (0 : ℤ) • unit i + (-1 : ℤ) • unit i' := by
            funext a; simp [sub_eq_add_neg]
          have e1 : y - unit i' + unit i = y + (1 : ℤ) • unit i + (-1 : ℤ) • unit i' := by
            funext a; simp; ring
          refine ih (y - unit i') i ?_ ?_ s hs
          · rw [e0]; exact V _ _ (Or.inl rfl) (Or.inr (Or.inl ⟨rfl, h2⟩))
          · rw [e1]; exact V _ _ (Or.inr rfl) (Or.inr (Or.inl ⟨rfl, h2⟩))
      · have h3 : y i' < 0 := lt_of_le_of_ne (not_lt.1 h2) hp.2
        rcases List.mem_cons.1 hs with rfl | hs
        · have e2 : y + unit i' = y + (0 : ℤ) • unit i + (1 : ℤ) • unit i' := by simp
          have e3 : y + unit i + unit i' = y + (1 : ℤ) • unit i + (1 : ℤ) • unit i' := by simp
          refine YMFlow.Lib.LatticeSym.plaqWithin_of h1 ?_ ?_ ?_ ?_
          · rw [e00]; exact V _ _ (Or.inl rfl) (Or.inl rfl)
          · rw [e10]; exact V _ _ (Or.inr rfl) (Or.inl rfl)
          · rw [e2]; exact V _ _ (Or.inl rfl) (Or.inr (Or.inr ⟨rfl, h3⟩))
          · rw [e3]; exact V _ _ (Or.inr rfl) (Or.inr (Or.inr ⟨rfl, h3⟩))
        · have e2 : y + unit i' = y + (0 : ℤ) • unit i + (1 : ℤ) • unit i' := by simp
          have e3 : y + unit i' + unit i = y + (1 : ℤ) • unit i + (1 : ℤ) • unit i' := by
            funext a; simp; ring
          refine ih (y + unit i') i ?_ ?_ s hs
          · rw [e2]; exact V _ _ (Or.inl rfl) (Or.inr (Or.inr ⟨rfl, h3⟩))
          · rw [e3]; exact V _ _ (Or.inr rfl) (Or.inr (Or.inr ⟨rfl, h3⟩))
      · simp at hs

theorem rootSteps_sign : ∀ (f : ℕ) (y : Pt ℤ) (i : Dir), ∀ s ∈ rootSteps f y i, s.2 = 1 ∨ s.2 = -1 := by
  intro f
  induction f with
  | zero => intro y i s hs; simp [rootSteps] at hs
  | succ f ih =>
    intro y i s hs
    simp only [rootSteps] at hs
    split at hs
    · simp at hs
    · split_ifs at hs
      · rcases List.mem_cons.1 hs with rfl | hs
        · exact Or.inr rfl
        · exact ih _ _ s hs
      · rcases List.mem_cons.1 hs with rfl | hs
        · exact Or.inl rfl
        · exact ih _ _ s hs
      · simp at hs

end YMFlow.M456.Proofs.QuadTransfer
