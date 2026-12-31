module

public import Phi44.Proofs.P1.W2.CellIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A uniform annulus lower bound for nonnegative bumps (paper lines 3419–3421). -/

public noncomputable section

open MeasureTheory WithLp
open scoped RealInnerProductSpace

namespace Phi44.Proofs.W2

local notation "X" => Fin 4 → ℝ
local notation "E" => EuclideanSpace ℝ (Fin 4)

private def phase (q x : X) : ℂ :=
  Complex.exp (-(Complex.I * ((∑ i, q i * x i : ℝ) : ℂ)))

private theorem continuous_phase (q : X) : Continuous (phase q) := by
  unfold phase
  fun_prop

private theorem abs_dot_le (x q : X) :
    |∑ i, q i * x i| ≤ euclidNorm q * euclidNorm x := by
  have hn (p : X) : ‖(toLp 2 p : E)‖ = euclidNorm p := by
    rw [EuclideanSpace.norm_eq, euclidNorm]
    simp only [Real.norm_eq_abs, sq_abs]
  have h := abs_real_inner_le_norm (toLp 2 q : E) (toLp 2 x : E)
  rw [hn, hn, PiLp.inner_apply] at h
  simpa only [Real.inner_apply, mul_comm] using h

private theorem norm_phase (q x : X) : ‖phase q x‖ = 1 := by
  rw [phase, ← mul_neg, ← Complex.ofReal_neg, mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem phase_sub_le (q x a : X) :
    ‖phase q x - phase q a‖ ≤ euclidNorm q * euclidNorm (x - a) := by
  have he : phase q x = phase q a * phase q (x - a) := by
    rw [phase, phase, phase, ← Complex.exp_add]
    congr 1
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Complex.ofReal_sub]
    ring
  rw [he, ← mul_sub_one, norm_mul, norm_phase, one_mul, phase, ← mul_neg, ← Complex.ofReal_neg]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_)
  rw [Real.norm_eq_abs, abs_neg]
  exact abs_dot_le _ _

/-- A nonnegative bump supported within one eighth of its center has
Fourier modulus at least three quarters of its mass for frequencies of
norm at most two. This avoids an analyticity argument in line 3421. -/
theorem bumpFourier_massLower {u : X → ℝ} (hu : Integrable u) (hu₀ : ∀ x, 0 ≤ u x)
    {a q : X} (hsupp : ∀ x, u x ≠ 0 → euclidNorm (x - a) ≤ 1 / 8)
    (hq : euclidNorm q ≤ 2) :
    (3 / 4) * ∫ x, u x ≤ ‖fourierR4 u q‖ := by
  let f (x : X) := fourierIntegrand u q x
  let g (x : X) := phase q a * (u x : ℂ)
  have hg : Integrable g := (Complex.ofRealCLM.integrable_comp hu).const_mul _
  have hf : Integrable f := by
    apply hu.abs.mono'
    · exact ((continuous_phase q).aestronglyMeasurable.mul
        (Complex.ofRealCLM.integrable_comp hu).aestronglyMeasurable)
    · exact Filter.Eventually.of_forall fun x => by
        change ‖phase q x * (u x : ℂ)‖ ≤ _
        rw [norm_mul, norm_phase, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hd : ‖(∫ x, f x) - ∫ x, g x‖ ≤ (1 / 4) * ∫ x, u x := by
    rw [← integral_sub hf hg, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (hu.const_mul _)
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : u x = 0
    · simp [f, g, fourierIntegrand, hx]
    change ‖phase q x * (u x : ℂ) - phase q a * (u x : ℂ)‖ ≤ _
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hu₀ x)]
    exact mul_le_mul_of_nonneg_right ((phase_sub_le q x a).trans
      ((mul_le_mul hq (hsupp x hx) (Real.sqrt_nonneg _) (by norm_num)).trans_eq (by norm_num))) (hu₀ x)
  have hw : ‖∫ x, g x‖ = ∫ x, u x := by
    change ‖∫ x, phase q a * (u x : ℂ)‖ = _
    have he : (∫ x, (u x : ℂ)) = Complex.ofReal (∫ x, u x) := integral_ofReal (f := u)
    rw [integral_const_mul, he, norm_mul, norm_phase, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg hu₀)]
  have ht := norm_sub_norm_le (∫ x, g x) (∫ x, f x)
  rw [hw, norm_sub_rev] at ht
  change _ ≤ ‖∫ x, f x‖
  linarith only [ht, hd]

/-- The rescaled finite-cell Fourier test retains at least half the bump
mass on the full annulus, uniformly in the bump center. -/
theorem exists_cellWeights_annulus {R : ℝ} (hR : 16 ≤ R) {u : X → ℝ}
    (hu : Integrable u) (hc : HasCompactSupport u) (hu₀ : ∀ x, 0 ≤ u x)
    {a : X} (hsupp : ∀ x, u x ≠ 0 → euclidNorm (x - a) ≤ 1 / 8) :
    ∃ v : Site →₀ ℝ,
      (∀ φ : Field, Integrable (fun x => rescaledField R φ x * u x) ∧
        (∫ x, rescaledField R φ x * u x) = finsuppPairing v φ) ∧
      ∀ q : X, euclidNorm q ≤ 2 →
        (1 / 2) * ∫ x, u x ≤ ‖(R⁻¹ : ℝ) • latticeFourier v (fun i => q i / R)‖ := by
  have hR₀ : 0 < R := (by norm_num : (0 : ℝ) < 16).trans_le hR
  obtain ⟨v, hv, he⟩ := exists_realCellWeights hR₀ hu hc
  refine ⟨v, hv, fun q hq => ?_⟩
  have hb := bumpFourier_massLower hu hu₀ hsupp hq
  have hm : 0 ≤ ∫ x, u x := integral_nonneg hu₀
  have hP : (2 * euclidNorm q / R) ≤ 1 / 4 := (div_le_iff₀ hR₀).mpr (by linarith only [hq, hR])
  have hd := (he q).trans (mul_le_mul_of_nonneg_right hP (by
    simp only [abs_of_nonneg (hu₀ _)]
    exact hm))
  have hAbs : (∫ x, |u x|) = ∫ x, u x := integral_congr_ae
    (Filter.Eventually.of_forall fun x => abs_of_nonneg (hu₀ x))
  rw [hAbs] at hd
  have ht := norm_sub_norm_le (fourierR4 u q) ((R⁻¹ : ℝ) • latticeFourier v (fun i => q i / R))
  rw [norm_sub_rev] at ht
  linarith only [hb, ht, hd]

end Phi44.Proofs.W2
