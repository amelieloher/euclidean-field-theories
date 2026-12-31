module

public import SigmaModel.Statements.Lift.FlatParts
import SigmaModel.Proofs.Loc.FreeMoment.Scales

/-! Logarithmic scales for LiftFlatCost and LiftFlatPoly (L3881 and L3892). -/

public section

open Filter

namespace SigmaModel.LiftFlat

theorem spinNoise_sq {b : ℝ} (hb : 0 ≤ b) : spinNoise b ^ 2 = b⁻¹ := by
  rw [spinNoise, inv_pow, Real.sq_sqrt hb]

theorem flat_threshold (n : ℕ) :
    ∃ b₀ : ℝ, Real.exp 1 < b₀ ∧ ∀ b ≥ b₀,
      let s := Real.log b
      let R := (2 * (n + 1) : ℝ) * s ^ 58
      1 ≤ s ∧ (n + 1 : ℝ) ≤ R ∧ R ≤ s ^ 60 ∧ |spinNoise b| * R ≤ 1 / 64 := by
  let C : ℝ := 2 * (n + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hC1 : 1 ≤ C := by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have he := LocFreeMoment.smallLogPower 116 (C := C ^ 2) (ε := 1 / 4096)
    (sq_pos_of_pos hC) (by norm_num)
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.mp he
  refine ⟨max (Real.exp (C + 1)) b₁, ?_, ?_⟩
  · exact (Real.exp_lt_exp.mpr (by linarith)).trans_le (le_max_left _ _)
  intro b hb
  dsimp only
  let s := Real.log b
  have hb' : Real.exp (C + 1) ≤ b := (le_max_left _ _).trans hb
  have hp : 0 < b := (Real.exp_pos _).trans_le hb'
  have hs : C + 1 ≤ s := by
    rw [← Real.log_exp (C + 1)]
    exact Real.log_le_log (Real.exp_pos _) hb'
  have hs1 : 1 ≤ s := by linarith
  have hr : (n + 1 : ℝ) ≤ C * s ^ 58 := by
    have ht : C * 1 ≤ C * s ^ 58 :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ hs1) hC.le
    dsimp [C] at ht
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr' : C * s ^ 58 ≤ s ^ 60 := by
    have hf : C ≤ s ^ 2 := by nlinarith
    simpa only [← pow_add, show 2 + 58 = 60 by decide] using
      mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ s ^ 58)
  refine ⟨hs1, hr, hr', ?_⟩
  change |spinNoise b| * (C * s ^ 58) ≤ 1 / 64
  apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
  have h := hb₁ b ((le_max_right _ _).trans hb)
  change C ^ 2 * s ^ 116 ≤ 1 / 4096 * b at h
  rw [mul_pow, sq_abs, spinNoise_sq hp.le, mul_pow, ← pow_mul]
  norm_num only at *
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ hp).2 (by norm_num at *; linarith)

end SigmaModel.LiftFlat
