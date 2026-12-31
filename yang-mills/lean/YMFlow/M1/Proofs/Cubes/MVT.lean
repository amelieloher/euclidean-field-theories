module

public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
import YMFlow.Lib.SUChart.SUChart07
import YMFlow.Lib.Torus.Torus02
import YMFlow.Lib.Torus.Torus06

/-!
# Cubes: the mean value bound for a function of finitely many links

For `f` with one continuous derivative in the links of `X` (in the exponential chart) and a field `a` on
`X`: `|f(exp(a)U) - f(U)| ≤ ‖Df‖_∞ ‖a‖`, along `s ↦ exp(s a) U` (as in the helper `DerivNorm/TorusLip`).
With the logarithm of Statement 2.8 (`|A| ≤ C|V|`) this gives
`|f(V) - f(U)| ≤ ‖Df‖_∞ C ρ` when `|V_e U_e⁻¹| ≤ ρ` on `X` (proof of Statement 5.8, Step 1: "by the
first fact `|F(V)| ≤ C‖DF‖_∞`").
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M1.Cubes

open YMFlow

variable {N : ℕ} {R : Type} [DecidableEq R]

theorem expMul_add_smul (X : Finset (Link R)) (b : X → Lie N) (s δ : ℝ) (U : Field R (SU N)) :
    expMul (extendZero X ((s + δ) • b)) U =
      expMul (extendZero X (δ • b)) (expMul (extendZero X (s • b)) U) := by
  funext e
  simp only [expMul, Lib.Torus.extendZero_smul_Tail, Pi.smul_apply]
  rw [Lib.Torus.expSU_add_smul, mul_assoc]

theorem expMul_zero (X : Finset (Link R)) (U : Field R (SU N)) :
    expMul (extendZero X (0 : X → Lie N)) U = U := by
  funext e
  by_cases he : e ∈ X <;> simp [expMul, extendZero, he, Lib.SUChart.expSU_zero']

theorem norm_derivX_le (f : Field R (SU N) → ℝ) (X : Finset (Link R)) (U : Field R (SU N)) (j : ℕ)
    (h : supDeriv f X j ≠ ⊤) : ‖derivX f X U j‖ ≤ (supDeriv f X j).toReal := by
  have h1 : (‖derivX f X U j‖₊ : ℝ≥0∞) ≤ supDeriv f X j := le_iSup (fun U => (‖derivX f X U j‖₊ : ℝ≥0∞)) U
  have := ENNReal.toReal_mono h h1
  simpa using this

/-- The mean value bound along `s ↦ exp(s a) U`. -/
theorem mvt_real (f : Field R (SU N) → ℝ) (X : Finset (Link R)) (hCk : IsCk 1 f X)
    (hne : supDeriv f X 1 ≠ ⊤) (U : Field R (SU N)) (a : X → Lie N) :
    |f (expMul (extendZero X a) U) - f U| ≤ (supDeriv f X 1).toReal * ‖a‖ := by
  set C := (supDeriv f X 1).toReal with hC
  let g : ℝ → ℝ := fun s => f (expMul (extendZero X (s • a)) U)
  let Us : ℝ → Field R (SU N) := fun s => expMul (extendZero X (s • a)) U
  have hder : ∀ s : ℝ, HasDerivAt g (fderiv ℝ (chart f X (Us s)) 0 a) s := by
    intro s
    have hφd : DifferentiableAt ℝ (chart f X (Us s)) 0 := (hCk (Us s)).differentiableAt one_ne_zero
    have d1 : HasDerivAt (fun δ : ℝ => δ • a) a 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const a
    have d2 := hφd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) d1 (by simp)
    have d3 : (chart f X (Us s) ∘ fun δ : ℝ => δ • a) = fun δ => g (s + δ) := by
      funext δ
      simp only [Function.comp_apply, chart, g, Us]
      rw [expMul_add_smul]
    rw [d3] at d2
    have d2' : HasDerivAt (fun δ => g (s + δ)) (fderiv ℝ (chart f X (Us s)) 0 a) (s - s) := by
      rw [sub_self]; exact d2
    have d4 := d2'.comp_sub_const s s
    simp only [add_sub_cancel] at d4
    exact d4
  have hbound : ∀ s ∈ (Set.univ : Set ℝ), ‖fderiv ℝ (chart f X (Us s)) 0 a‖ ≤ C * ‖a‖ := by
    intro s _
    have h1 : ‖fderiv ℝ (chart f X (Us s)) 0‖ ≤ C := by
      have := norm_derivX_le f X (Us s) 1 hne
      rwa [derivX, norm_iteratedFDeriv_one] at this
    calc _ ≤ ‖fderiv ℝ (chart f X (Us s)) 0‖ * ‖a‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖a‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (s := Set.univ)
    (x := 0) (y := 1) (fun s _ => (hder s).hasDerivWithinAt) hbound convex_univ trivial trivial
  simp only [g, one_smul, zero_smul, sub_zero, norm_one, mul_one, Real.norm_eq_abs] at this
  rwa [expMul_zero] at this

/-- The mean value bound with the logarithm of Statement 2.8: if `|V_e U_e⁻¹| ≤ ρ` on `X`, then
`|f(V) - f(U)| ≤ ‖Df‖_∞ C ρ`. -/
theorem mvt {Clog : ℝ} (hlog : ∀ W : SU N, ∃ A : Lie N, expSU A = W ∧ ‖A‖ ≤ Clog * absSU W)
    (hC : 0 ≤ Clog) (f : Field R (SU N) → ℝ) (X : Finset (Link R)) (hdep : DependsOn f (X : Set (Link R)))
    (hCk : IsCk 1 f X) (U V : Field R (SU N)) (ρ : ℝ) (hρ : ∀ e ∈ X, absSU (V e * (U e)⁻¹) ≤ ρ) :
    ENNReal.ofReal |f V - f U| ≤ supDeriv f X 1 * ENNReal.ofReal (Clog * ρ) := by
  choose lg hlg1 hlg2 using hlog
  set a : X → Lie N := fun e => lg (V e * (U e)⁻¹) with ha
  have hV : f V = f (expMul (extendZero X a) U) := by
    refine hdep _ _ fun e he => ?_
    simp only [expMul, extendZero, Finset.mem_coe.mp he, dif_pos, ha, hlg1, inv_mul_cancel_right]
  have hna : ∀ e, ‖a e‖ ≤ Clog * ρ := fun e =>
    (hlg2 _).trans (mul_le_mul_of_nonneg_left (hρ e.1 e.2) hC)
  rw [hV]
  by_cases hρ0 : Clog * ρ ≤ 0
  · have ha0 : a = 0 := funext fun e => norm_le_zero_iff.mp ((hna e).trans hρ0)
    rw [ha0, expMul_zero, sub_self, abs_zero, ENNReal.ofReal_zero]
    exact bot_le
  by_cases hne : supDeriv f X 1 = ⊤
  · rw [hne, ENNReal.top_mul (by simpa using hρ0)]
    exact le_top
  have h1 := mvt_real f X hCk hne U a
  have h2 : ‖a‖ ≤ Clog * ρ := (pi_norm_le_iff_of_nonneg (by linarith)).2 hna
  have h3 : |f (expMul (extendZero X a) U) - f U| ≤ (supDeriv f X 1).toReal * (Clog * ρ) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg)
  calc ENNReal.ofReal |f (expMul (extendZero X a) U) - f U|
      ≤ ENNReal.ofReal ((supDeriv f X 1).toReal * (Clog * ρ)) := ENNReal.ofReal_le_ofReal h3
    _ = supDeriv f X 1 * ENNReal.ofReal (Clog * ρ) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hne]

end YMFlow.M1.Cubes
