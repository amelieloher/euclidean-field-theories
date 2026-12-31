module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Bounded multiplication on real L², for the form of P2:L2493. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.EuclidInverse

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem mul_memLp (g : Ω → ℝ) (hg : MemLp g ∞ μ) (f : Lp ℝ 2 μ) :
    MemLp (fun z => g z * f z) 2 μ := hg.mul (Lp.memLp f)

/-- Multiplication by a bounded measurable scalar function on L². -/
def lpMultiplier (g : Ω → ℝ) (hg : MemLp g ∞ μ) (C : ℝ)
    (hC : 0 ≤ C) (hb : ∀ᵐ z ∂μ, |g z| ≤ C) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := by
  let m : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun f => (mul_memLp g hg f).toLp _
      map_add' := by
        intro f h
        apply Lp.ext
        filter_upwards [(mul_memLp g hg (f+h)).coeFn_toLp,
          (mul_memLp g hg f).coeFn_toLp, (mul_memLp g hg h).coeFn_toLp,
          Lp.coeFn_add f h, Lp.coeFn_add ((mul_memLp g hg f).toLp _)
            ((mul_memLp g hg h).toLp _)] with z h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h4 h5
        rw [h1, h5, h2, h3, h4, mul_add]
      map_smul' := by
        intro a f
        apply Lp.ext
        filter_upwards [(mul_memLp g hg (a • f)).coeFn_toLp,
          (mul_memLp g hg f).coeFn_toLp, Lp.coeFn_smul a f,
          Lp.coeFn_smul a ((mul_memLp g hg f).toLp _)] with z h1 h2 h3 h4
        simp only [Pi.smul_apply, smul_eq_mul] at h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h4, h2, h3]
        ring }
  refine m.mkContinuous C fun f => ?_
  have hn : ‖m f‖ ≤ ‖C • f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(mul_memLp g hg f).coeFn_toLp, Lp.coeFn_smul C f, hb]
      with z h1 h2 h3
    change ‖((mul_memLp g hg f).toLp _) z‖ ≤ _
    rw [h1, h2]
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using hn

theorem lpMultiplier_ae (g : Ω → ℝ) (hg : MemLp g ∞ μ) (C : ℝ)
    (hC : 0 ≤ C) (hb : ∀ᵐ z ∂μ, |g z| ≤ C) (f : Lp ℝ 2 μ) :
    (lpMultiplier g hg C hC hb f : Ω → ℝ) =ᵐ[μ] fun z => g z * f z :=
  (mul_memLp g hg f).coeFn_toLp

end
end SigmaModel.EuclidInverse
