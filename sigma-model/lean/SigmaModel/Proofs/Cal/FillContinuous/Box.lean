module

public import SigmaModel.Proofs.Cal.FillContinuous.Grid

/-! Geometry of the rescaled box in CalFillContinuous, P2:L4599–4602. -/

public section

namespace SigmaModel.CalFillContinuous
open Set Metric
noncomputable section

/-- Centre of the unit box. -/
@[expose] def boxCenter (m : ℕ) : Fin m → ℝ := fun _ => 1 / 2

theorem boxBoundary_eq_sphere (m : ℕ) :
    boxBoundary m = sphere (boxCenter m) (1 / 2) := by
  ext x
  have h₁ : ‖x - boxCenter m‖ ≤ 1 / 2 ↔ x ∈ Icc 0 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have hi := abs_le.mp (h i)
        change (0 : ℝ) ≤ x i
        change -(1 / 2 : ℝ) ≤ x i - 1 / 2 ∧ _ at hi
        linarith
      · have hi := (abs_le.mp (h i)).2
        change x i - 1 / 2 ≤ (1 / 2 : ℝ) at hi
        change x i ≤ (1 : ℝ)
        linarith
    · intro hx i
      change |x i - 1 / 2| ≤ (1 / 2 : ℝ)
      have hlow : 0 ≤ x i := hx.1 i
      have hhigh : x i ≤ 1 := hx.2 i
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : ‖x - boxCenter m‖ < 1 / 2 ↔ ∀ i, 0 < x i ∧ x i < 1 := by
    rw [pi_norm_lt_iff (by norm_num)]
    apply forall_congr'
    intro i
    change |x i - 1 / 2| < (1 / 2 : ℝ) ↔ _
    rw [abs_lt]
    constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨by linarith, by linarith⟩
  change (x ∈ Icc 0 1 ∧ ∃ i, x i = 0 ∨ x i = 1) ↔ dist x (boxCenter m) = 1 / 2
  rw [dist_eq_norm, le_antisymm_iff, h₁, ← not_lt, h₂]
  refine and_congr_right fun hx => ?_
  rw [not_forall]
  apply exists_congr
  intro i
  have hlow : 0 ≤ x i := hx.1 i
  have hhigh : x i ≤ 1 := hx.2 i
  constructor
  · rintro (he | he) <;> simp [he]
  · intro h
    by_contra! hn
    exact h ⟨lt_of_le_of_ne hlow hn.1.symm, lt_of_le_of_ne hhigh hn.2⟩

end
end SigmaModel.CalFillContinuous
