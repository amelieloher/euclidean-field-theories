module

public import SigmaModel.Proofs.Bg.Oper.Heat.FormBounds

/-! Spectral filter estimates for PointHeatComparisons, L7706–L7709. -/

public section

open scoped NNReal
open SigmaModel.Bg.Spectrum

namespace SigmaModel.PointHeatCompare

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {G : Submodule ℂ (WithLp 2 (E × F))} {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}

theorem lowFilter_norm_le (hP : IsCalculus P) (t : ℝ) :
    ‖P (fun u => ((min 1 (t * (u : ℝ))).sqrt : ℝ))‖ ≤ 1 := by
  have h (u : ℝ≥0) : |(min 1 (t * (u : ℝ))).sqrt| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    simp
  exact hP.norm_le _
    (Bg.HeatCalculus.realSymbol (by fun_prop) 1 h) 1 zero_le_one
    (fun u => by simpa [Complex.norm_real, Real.norm_eq_abs] using h u)

theorem lowFilter_energy (hP : IsFormCalculus G P) {t : ℝ} (ht : 0 < t)
    {f : E} {d : F} (hd : WithLp.toLp 2 (f, d) ∈ G) :
    ‖P (fun u => ((min 1 (t * (u : ℝ))).sqrt : ℝ)) f‖ ^ 2 ≤ t * ‖d‖ ^ 2 := by
  let m : ℝ≥0 → ℂ := fun u => ((min 1 (t * (u : ℝ))).sqrt : ℝ)
  have hm : IsSymbol m := by
    apply Bg.HeatCalculus.realSymbol (by fun_prop) 1
    intro u
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    simp
  have hc : IsSymbol (fun u => (↑(Real.sqrt t) : ℂ)⁻¹ * m u) := by
    refine ⟨by fun_prop, ‖(↑(Real.sqrt t) : ℂ)⁻¹‖ * 1, fun u => ?_⟩
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    dsimp [m]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    simp
  have h := Bg.SpectrumBessel.proof E F G P hP f d hd _ hc (fun u => by
    have hu : 0 ≤ min 1 (t * (u : ℝ)) := le_min zero_le_one (by positivity)
    simp only [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), m, inv_pow, Real.sq_sqrt ht.le, Real.sq_sqrt hu]
    rw [inv_mul_eq_div, div_le_iff₀ ht]
    exact (min_le_right _ _).trans_eq (mul_comm _ _))
  rw [hP.calculus.smul _ _ hm, smul_apply, norm_smul, mul_pow,
    norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt ht.le, inv_mul_eq_div] at h
  exact (div_le_iff₀ ht).mp h |>.trans_eq (mul_comm _ _)

/-- Squared triangle inequality summed over a finite set of vector coordinates. -/
theorem sum_norm_sq_add_le {I : Type*} [Fintype I] {V : Type*} [SeminormedAddCommGroup V]
    (v w : I → V) :
    ∑ i, ‖v i + w i‖ ^ 2 ≤ 2 * (∑ i, ‖v i‖ ^ 2) + 2 * (∑ i, ‖w i‖ ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := norm_add_le (v i) (w i)
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖v i‖ - ‖w i‖)]

theorem lowFilter_comparison {I : Type*} [Fintype I] (hP : IsFormCalculus G P)
    {t : ℝ} (ht : 0 < t) (U g : I → E) (d : I → F)
    (hd : ∀ i, WithLp.toLp 2 (g i, d i) ∈ G) :
    (∑ i, ‖P (fun u => ((min 1 (t * (u : ℝ))).sqrt : ℝ)) (U i)‖ ^ 2) ≤
      2 * (∑ i, ‖U i - g i‖ ^ 2) + 2 * (t * ∑ i, ‖d i‖ ^ 2) := by
  let W := P (fun u => ((min 1 (t * (u : ℝ))).sqrt : ℝ))
  have hw : ‖W‖ ≤ 1 := lowFilter_norm_le hP.calculus t
  have h₁ : (∑ i, ‖W (U i - g i)‖ ^ 2) ≤ ∑ i, ‖U i - g i‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (W.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  have h₂ : (∑ i, ‖W (g i)‖ ^ 2) ≤ t * ∑ i, ‖d i‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => lowFilter_energy hP ht (hd i)
  calc
    _ = ∑ i, ‖W (U i - g i) + W (g i)‖ ^ 2 := by simp [W]
    _ ≤ 2 * (∑ i, ‖W (U i - g i)‖ ^ 2) + 2 * (∑ i, ‖W (g i)‖ ^ 2) :=
      sum_norm_sq_add_le _ _
    _ ≤ _ := by linarith

end SigmaModel.PointHeatCompare

