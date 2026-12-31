module

public import SigmaModel.Proofs.Bg.Oper.Heat.FormBounds
public import SigmaModel.Proofs.Bg.Oper.Heat.HeatSemigroup

/-! A form-energy Lipschitz estimate for heat diagonal pairings, L7748 and L7800. -/

public section

open scoped InnerProductSpace NNReal

namespace SigmaModel.Bg.HeatCalculus

open Spectrum

private theorem exp_diff_bounds {s t r : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hr : 0 ≤ r) :
    0 ≤ Real.exp (-s * r) - Real.exp (-t * r) ∧
    Real.exp (-s * r) - Real.exp (-t * r) ≤ 1 ∧
    Real.exp (-s * r) - Real.exp (-t * r) ≤ (t - s) * r := by
  have ht : 0 ≤ t := hs.trans hst
  have hmono : Real.exp (-t * r) ≤ Real.exp (-s * r) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hst) hr])
  have h₁ : Real.exp (-s * r) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hr)
  have he : Real.exp (-t * r) = Real.exp (-s * r) * Real.exp (-(t - s) * r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hb : 0 ≤ 1 - Real.exp (-(t - s) * r) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hst)) hr))
  refine ⟨sub_nonneg.mpr hmono, by linarith [Real.exp_pos (-t * r)], ?_⟩
  rw [he, ← mul_one_sub]
  exact (mul_le_mul_of_nonneg_right h₁ hb).trans (by
    linarith [Real.add_one_le_exp (-(t - s) * r)])

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {G : Submodule ℂ (WithLp 2 (E × F))} {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}

/-- The heat autocorrelation of any vector in the form domain is Lipschitz on nonnegative
times, with Lipschitz constant the squared norm of its graph derivative. -/
theorem heat_diagonal_le (hP : IsFormCalculus G P) {f : E} {d : F}
    (hf : WithLp.toLp 2 (f, d) ∈ G) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |(⟪f, heat P s f⟫_ℂ).re - (⟪f, heat P t f⟫_ℂ).re| ≤ (t - s) * ‖d‖ ^ 2 := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  have hδ : 0 < t - s := sub_pos.mpr hlt
  have ht := hs.trans hst
  let m : ℝ≥0 → ℝ := fun r =>
    Real.sqrt ((Real.exp (-s * r) - Real.exp (-t * r)) / (t - s))
  have hm₀ (r : ℝ≥0) : 0 ≤ m r := Real.sqrt_nonneg _
  have hm_sq (r : ℝ≥0) : m r ^ 2 =
      (Real.exp (-s * r) - Real.exp (-t * r)) / (t - s) :=
    Real.sq_sqrt (div_nonneg (exp_diff_bounds hs hst r.2).1 hδ.le)
  have hm : IsSymbol (fun r => (m r : ℂ)) := by
    refine realSymbol (by unfold m; fun_prop) (Real.sqrt (1 / (t - s))) fun r => ?_
    rw [abs_of_nonneg (hm₀ r)]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (exp_diff_bounds hs hst r.2).2.1 hδ.le)
  have hb := SpectrumBessel.proof E F G P hP f d hf (fun r => (m r : ℂ)) hm (fun r => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hm₀ r), hm_sq]
    exact (div_le_iff₀ hδ).2 (by
      simpa [mul_comm] using (exp_diff_bounds hs hst r.2).2.2))
  have hstar := realSymbolAdjoint hP.calculus hm
  have hsq : P (fun r => (m r : ℂ) * (m r : ℂ)) =
      (P (fun r => (m r : ℂ))).adjoint * P (fun r => (m r : ℂ)) := by
    rw [hstar, hP.calculus.mul _ _ hm hm]
  have hsym : (fun r => heatSymbol s r - heatSymbol t r) =
      fun r => ((t - s : ℝ) : ℂ) * ((m r : ℂ) * (m r : ℂ)) := by
    funext r
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, hm_sq]
    simp only [heatSymbol, max_eq_left hs, max_eq_left ht, ← Complex.ofReal_sub]
    congr 1
    field_simp
  have hop : heat P s - heat P t =
      ((t - s : ℝ) : ℂ) • ((P (fun r => (m r : ℂ))).adjoint *
        P (fun r => (m r : ℂ))) := by
    rw [heat, heat, ← calculusSub hP.calculus (heatSymbol_isSymbol s)
      (heatSymbol_isSymbol t), hsym, hP.calculus.smul _ _ (symbolMul hm hm), hsq]
  have heq : (⟪f, heat P s f⟫_ℂ).re - (⟪f, heat P t f⟫_ℂ).re =
      (t - s) * ‖P (fun r => (m r : ℂ)) f‖ ^ 2 := by
    rw [← Complex.sub_re, ← inner_sub_right, ← sub_apply, hop]
    simp [inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  rw [heq, abs_of_nonneg (mul_nonneg hδ.le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left hb hδ.le

end SigmaModel.Bg.HeatCalculus
