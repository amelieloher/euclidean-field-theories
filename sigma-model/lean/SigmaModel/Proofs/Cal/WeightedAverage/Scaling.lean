module

public import SigmaModel.Statements.Cal.ScalarSteps

/-!
# `CalScalarScaling`: scaling the relative error by the calibrated product

Target `CalScalarScaling.proof`, P2:L5107–5109. With `e = d⁻¹X - v` one has
`b⁻¹X - v = (d/b) e + (d/b - 1) v`; then the triangle inequality in `Lp`, with `|v| = 1`.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

/-- Scaling the relative error by the calibrated product, P2:L5107–5109. -/
theorem CalScalarScaling.proof : CalScalarScaling.Stmt := by
  intro Ω F _ _ _ μ _ p hp d b g A C hd hb hg hg1 hA hC hdb X v hv hv1 he hebound
  have hp' : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have hr0 : 0 ≤ d / b := (div_pos hd hb).le
  have hr : d / b ≤ 1 + A := by
    have h1 := (abs_le.1 hdb).2
    have h2 := mul_le_of_le_one_right hA hg1
    linarith
  have heq : (fun x => b⁻¹ • X x - v x) =
      (d / b) • (fun x => d⁻¹ • X x - v x) + (d / b - 1) • v := by
    funext x
    have hc : d / b * d⁻¹ = b⁻¹ := by field_simp
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_sub, smul_smul, hc, sub_smul,
      one_smul]
    abel
  have hvbound : eLpNorm v p μ ≤ 1 := by
    have := eLpNorm_le_of_ae_bound (μ := μ) (p := (p : ℝ≥0∞)) (C := 1) hv
      (ae_of_all _ fun x => (hv1 x).le)
    simpa using this
  have hvmem : MemLp v p μ := hvbound.trans_lt ENNReal.one_lt_top
  have hmem : MemLp (fun x => b⁻¹ • X x - v x) p μ := by
    rw [heq]
    exact (he.const_smul _).add (hvmem.const_smul _)
  refine ⟨hmem, ?_⟩
  have htri : eLpNorm (fun x => b⁻¹ • X x - v x) p μ ≤
      ENNReal.ofReal (d / b) * eLpNorm (fun x => d⁻¹ • X x - v x) p μ +
        ENNReal.ofReal |d / b - 1| := by
    rw [heq]
    refine (eLpNorm_add_le hp').trans (add_le_add ?_ ?_)
    · rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hr0]
    · rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]
      exact mul_le_of_le_one_right' hvbound
  have htop : ENNReal.ofReal (d / b) * eLpNorm (fun x => d⁻¹ • X x - v x) p μ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top he.eLpNorm_ne_top
  have hreal : euclidLp μ p (fun x => b⁻¹ • X x - v x) ≤
      d / b * euclidLp μ p (fun x => d⁻¹ • X x - v x) + |d / b - 1| := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨htop, ENNReal.ofReal_ne_top⟩) htri
    rwa [ENNReal.toReal_add htop ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hr0, ENNReal.toReal_ofReal (abs_nonneg _)] at h
  have hmain : d / b * euclidLp μ p (fun x => d⁻¹ • X x - v x) ≤ (1 + A) * (C * g) :=
    mul_le_mul hr hebound ENNReal.toReal_nonneg (by linarith)
  calc euclidLp μ p (fun x => b⁻¹ • X x - v x)
      ≤ (1 + A) * (C * g) + A * g := hreal.trans (add_le_add hmain hdb)
    _ = ((1 + A) * C + A) * g := by ring

end SigmaModel
