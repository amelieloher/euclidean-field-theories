module

public import SigmaModel.Statements.Geom.Flow
public import SigmaModel.Proofs.Loc.Chords.ChartChord
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # ProjectedFlowNoise, P2:L1716–1720
The scalar deficit satisfies the logistic equation. Its exponential multiple
is nondecreasing, while the deficit itself is nonincreasing.
-/

public section

namespace SigmaModel

private theorem noise_deficit_deriv {n : ℕ} (z : Sph n) (f : ℝ → Amb n)
    (hf : ∀ t, ‖f t‖ = 1 ∧ HasDerivAt f (Bg.spinProj (f t) z) t) (t : ℝ) :
    HasDerivAt (fun t => 1 - inner ℝ (z : Amb n) (f t))
      (-(1 - inner ℝ (z : Amb n) (f t)) * (2 - (1 - inner ℝ (z : Amb n) (f t)))) t := by
  have h := (hasDerivAt_const t (z : Amb n)).inner ℝ (hf t).2
  convert (hasDerivAt_const t (1 : ℝ)).sub h using 1
  simp [Bg.spinProj, inner_sub_right, real_inner_smul_right]
  rw [real_inner_comm (f t) (z : Amb n)]
  ring

theorem ProjectedFlowNoise.proof : ProjectedFlowNoise.Stmt := by
  intro n z f hf
  let s := fun t => 1 - inner ℝ (z : Amb n) (f t)
  have hs (t : ℝ) : HasDerivAt s (-s t * (2 - s t)) t :=
    noise_deficit_deriv z f hf t
  have hb (t : ℝ) : 0 ≤ s t ∧ s t ≤ 2 := by
    have h := abs_real_inner_le_norm (z : Amb n) (f t)
    rw [LocChordWindow.spinNorm, (hf t).1, mul_one] at h
    obtain ⟨h₁, h₂⟩ := abs_le.mp h
    dsimp [s]
    constructor <;> linarith
  refine ⟨hs, ?_⟩
  have hm : Antitone s :=
    antitone_of_hasDerivAt_nonpos hs (fun t => mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (hb t).1) (sub_nonneg.mpr (hb t).2))
  have he (t : ℝ) : HasDerivAt (fun u => Real.exp (2 * u) * s u)
      (Real.exp (2 * t) * s t ^ 2) t := by
    have h := ((hasDerivAt_id t).const_mul 2).exp.mul (hs t)
    have h' : HasDerivAt (fun u => Real.exp (2 * u) * s u)
        (Real.exp (2 * t) * (2 * 1) * s t +
          Real.exp (2 * t) * (-s t * (2 - s t))) t := h
    convert h' using 1
    ring
  have hm' : Monotone (fun t => Real.exp (2 * t) * s t) :=
    monotone_of_hasDerivAt_nonneg he (fun _ => by positivity)
  intro _ _ t ht
  refine ⟨?_, hm ht⟩
  have h := hm' ht
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  calc
    s 0 * Real.exp (-2 * t) ≤
        (Real.exp (2 * t) * s t) * Real.exp (-2 * t) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = s t := by
      rw [show -2 * t = -(2 * t) by ring, Real.exp_neg]
      field_simp

end SigmaModel
