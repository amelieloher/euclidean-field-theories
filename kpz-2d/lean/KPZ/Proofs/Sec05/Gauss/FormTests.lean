module

import KPZ.Proofs.Sec05.Gauss.GroundState
public import KPZ.Proofs.Sec05.Gauss.FreeOscillator
import Mathlib.MeasureTheory.Function.L2Space

/-!
Basic integrability and bilinearity for the oscillator forms on the
Gaussian-weighted tests used in Step 3.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff RealInnerProductSpace

namespace KPZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A smooth oscillator test with finite mass and energy. -/
public structure GaussFormTest (g : E → ℝ) : Prop where
  smooth : ContDiff ℝ 1 g
  value : Integrable (fun x => g x ^ 2)
  deriv : Integrable (fun x => ‖fderiv ℝ g x‖ ^ 2)
  radial : Integrable (fun x => ‖x‖ ^ 2 * g x ^ 2)

omit [MeasurableSpace E] [BorelSpace E] in
public theorem gauss_gradient_norm {g : E → ℝ} (x : E) :
    ‖gradient g x‖ = ‖fderiv ℝ g x‖ := by
  rw [← toDual_gradient, (InnerProductSpace.toDual ℝ E).norm_map]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gauss_gradient_add {g h : E → ℝ} {x : E}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    gradient (fun y => g y + h y) x = gradient g x + gradient h x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  simp only [toDual_gradient, map_add]
  exact fderiv_fun_add hg hh

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gauss_gradient_scale {g : E → ℝ} {x : E} (hg : DifferentiableAt ℝ g x) (c : ℝ) :
    gradient (fun y => c * g y) x = c • gradient g x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  simp only [toDual_gradient, map_smul]
  exact (hg.hasFDerivAt.const_mul c).fderiv

/-- Gaussian-weighted tests of Step 3 have finite oscillator energy. -/
public theorem gauss_wave_form_test {p : E → ℝ} (hp : ContDiff ℝ 1 p)
    {K : ℝ} (hK : 0 ≤ K) (hp₀ : ∀ x, ‖p x‖ ≤ K) (hp₁ : ∀ x, ‖fderiv ℝ p x‖ ≤ K) :
    GaussFormTest (fun x => gaussWave E x * p x) := by
  obtain ⟨h₀, h₁, h₂, _, _⟩ := gauss_free_oscillator hp hK hp₀ hp₁
  exact ⟨((contDiff_infty.mp gauss_wave_smooth) 1).mul hp, h₀, h₁, h₂⟩

/-- The ground state lies in the oscillator form domain. -/
public theorem gauss_ground_form_test : GaussFormTest (gaussWave E) := by
  simpa only [mul_one] using gauss_wave_form_test (E := E) (p := fun _ => 1)
    contDiff_const zero_le_one (fun _ => by norm_num) (fun _ => by simp)

public theorem gauss_bounded_mul_integrable {W f : E → ℝ} {K : ℝ} (hW : Continuous W)
    (hK : ∀ x, ‖W x‖ ≤ K) (hf : Integrable f) : Integrable (fun x => W x * f x) := by
  refine (hf.norm.const_mul K).mono' (hW.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  exact ae_of_all _ fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)

private theorem gauss_product_integrable {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    {f : E → F} {g : E → G} (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hf₂ : Integrable (fun x => ‖f x‖ ^ 2)) (hg₂ : Integrable (fun x => ‖g x‖ ^ 2)) :
    Integrable (fun x => ‖f x‖ * ‖g x‖) := by
  refine ((hf₂.add hg₂).const_mul (1 / 2)).mono' (hf.norm.mul hg.norm) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  nlinarith only [sq_nonneg (‖f x‖ - ‖g x‖)]

private theorem gauss_test_term_integrable {g h : E → ℝ}
    (hg : GaussFormTest g) (hh : GaussFormTest h) :
    Integrable (fun x => inner ℝ (gradient g x) (gradient h x)) ∧
      Integrable (fun x => g x * h x) ∧ Integrable (fun x => ‖x‖ ^ 2 * (g x * h x)) := by
  have H (f : E → ℝ) (hf : GaussFormTest f) : Integrable (fun x => ‖gradient f x‖ ^ 2) := by
    simp_rw [gauss_gradient_norm]
    exact hf.deriv
  have hP := gauss_product_integrable (KPZ.gauss_gradient_continuous hg.smooth).aestronglyMeasurable
    (KPZ.gauss_gradient_continuous hh.smooth).aestronglyMeasurable (H g hg) (H h hh)
  have hi : Integrable (fun x => inner ℝ (gradient g x) (gradient h x)) :=
    hP.mono' ((KPZ.gauss_gradient_continuous hg.smooth).inner
      (KPZ.gauss_gradient_continuous hh.smooth)).aestronglyMeasurable
        (ae_of_all _ fun _ => norm_inner_le_norm _ _)
  have hG (f : E → ℝ) (hf : GaussFormTest f) : Integrable (fun x => ‖f x‖ ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hf.value
  have hp := gauss_product_integrable hg.smooth.continuous.aestronglyMeasurable
    hh.smooth.continuous.aestronglyMeasurable (hG g hg) (hG h hh)
  have hj : Integrable (fun x => g x * h x) :=
    hp.mono' (hg.smooth.continuous.mul hh.smooth.continuous).aestronglyMeasurable
      (ae_of_all _ fun _ => (norm_mul _ _).le)
  have hR (f : E → ℝ) (hf : GaussFormTest f) : Integrable (fun x => ‖‖x‖ * f x‖ ^ 2) := by
    simpa only [norm_mul, Real.norm_of_nonneg (norm_nonneg (_ : E)), mul_pow,
      Real.norm_eq_abs, sq_abs] using hf.radial
  have hQ := gauss_product_integrable (continuous_norm.mul hg.smooth.continuous).aestronglyMeasurable
    (continuous_norm.mul hh.smooth.continuous).aestronglyMeasurable (hR g hg) (hR h hh)
  have hk : Integrable (fun x => ‖x‖ ^ 2 * (g x * h x)) := by
    refine hQ.mono' ((continuous_norm.pow 2).mul (hg.smooth.continuous.mul
      hh.smooth.continuous)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simp only [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (norm_nonneg x), Real.norm_of_nonneg (sq_nonneg _)]
    ring_nf
    rfl
  exact ⟨hi, hj, hk⟩

/-- The three basic terms of the form are all genuinely integrable. -/
public theorem gauss_oscillator_integrable {M A g h : E → ℝ} {H : ℝ}
    (hM : Continuous M) (hM₀ : ∀ x, ‖M x‖ ≤ H)
    (hA : Continuous A) (hA₀ : ∀ x, ‖A x‖ ≤ H)
    (hg : GaussFormTest g) (hh : GaussFormTest h) :
    Integrable (fun x => M x ^ 2 * (inner ℝ (gradient g x) (gradient h x) +
      (‖x‖ ^ 2 / 4 - (Module.finrank ℝ E : ℝ) / 2 - A x) * g x * h x)) := by
  obtain ⟨hi, hj, hk⟩ := gauss_test_term_integrable hg hh
  have hW (x : E) : ‖M x ^ 2‖ ≤ H ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM₀ _) _
  apply gauss_bounded_mul_integrable (hM.pow 2) hW
  have hS := (hi.add ((hk.const_mul (1 / 4)).sub (hj.const_mul ((Module.finrank ℝ E : ℝ) / 2)))).sub
    (gauss_bounded_mul_integrable hA hA₀ hj)
  refine hS.congr (ae_of_all _ fun x => ?_)
  dsimp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- The weighted mass and energy are integrable. -/
public theorem gauss_weighted_energy_integrable {M g : E → ℝ} {H : ℝ}
    (hM : Continuous M) (hM₀ : ∀ x, ‖M x‖ ≤ H) (hg : GaussFormTest g) :
    Integrable (fun x => M x ^ 2 * g x ^ 2) ∧
      Integrable (fun x => M x ^ 2 * ‖fderiv ℝ g x‖ ^ 2) ∧
      Integrable (fun x => M x ^ 2 * (‖gradient g x‖ ^ 2 + ‖x‖ ^ 2 / 4 * g x ^ 2)) := by
  have hW (x : E) : ‖M x ^ 2‖ ≤ H ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM₀ _) _
  refine ⟨gauss_bounded_mul_integrable (hM.pow 2) hW hg.value,
    gauss_bounded_mul_integrable (hM.pow 2) hW hg.deriv,
    gauss_bounded_mul_integrable (hM.pow 2) hW ?_⟩
  refine (hg.deriv.add (hg.radial.const_mul (1 / 4))).congr (ae_of_all _ fun x => ?_)
  simp only [gauss_gradient_norm, Pi.add_apply]
  ring

/-- The reference energy increases under weights bounded below by one. -/
public theorem gauss_oscillator_energy_mono {M g : E → ℝ} {H : ℝ}
    (hMc : Continuous M) (hMb : ∀ x, ‖M x‖ ≤ H) (hM : ∀ x, 1 ≤ M x) (hg : GaussFormTest g) :
    gaussOscillatorEnergy (fun _ => 1) g ≤ gaussOscillatorEnergy M g := by
  apply integral_mono (gauss_weighted_energy_integrable continuous_const
    (fun _ => (norm_one : ‖(1 : ℝ)‖ = 1).le) hg).2.2
    (gauss_weighted_energy_integrable hMc hMb hg).2.2
  intro x
  have hp := pow_le_pow_left₀ zero_le_one (hM x) 2
  exact mul_le_mul_of_nonneg_right hp (by positivity)

/-- The diagonal oscillator form is the energy minus the two mass terms. -/
public theorem gauss_oscillator_diagonal {M A g : E → ℝ} {H : ℝ}
    (hM : Continuous M) (hM₀ : ∀ x, ‖M x‖ ≤ H)
    (hA : Continuous A) (hA₀ : ∀ x, ‖A x‖ ≤ H) (hg : GaussFormTest g) :
    gaussOscillatorForm M A g g =
      gaussOscillatorEnergy M g - (Module.finrank ℝ E : ℝ) / 2 * (∫ x, M x ^ 2 * g x ^ 2) -
        ∫ x, M x ^ 2 * A x * g x ^ 2 := by
  obtain ⟨h₀, _, h₁⟩ := gauss_weighted_energy_integrable hM hM₀ hg
  have h₂ : Integrable (fun x => M x ^ 2 * A x * g x ^ 2) :=
    (gauss_bounded_mul_integrable hA hA₀ h₀).congr (ae_of_all _ fun _ => by ring)
  let d := (Module.finrank ℝ E : ℝ) / 2
  have he (x : E) : M x ^ 2 * (inner ℝ (gradient g x) (gradient g x) +
      (‖x‖ ^ 2 / 4 - d - A x) * g x * g x) =
        M x ^ 2 * (‖gradient g x‖ ^ 2 + ‖x‖ ^ 2 / 4 * g x ^ 2) -
          d * (M x ^ 2 * g x ^ 2) - M x ^ 2 * A x * g x ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    ring
  change (∫ x, M x ^ 2 * (inner ℝ (gradient g x) (gradient g x) +
    (‖x‖ ^ 2 / 4 - d - A x) * g x * g x)) = _
  simp_rw [he]
  have hi : Integrable (fun x => M x ^ 2 * (‖gradient g x‖ ^ 2 + ‖x‖ ^ 2 / 4 * g x ^ 2) -
      d * (M x ^ 2 * g x ^ 2)) := h₁.sub (h₀.const_mul d)
  rw [integral_sub hi h₂, integral_sub h₁ (h₀.const_mul d), integral_const_mul]
  rfl

/-- Scalar expansion of the form on the ground-state decomposition. -/
public theorem gauss_oscillator_expand {M A g h : E → ℝ} {H : ℝ}
    (hM : Continuous M) (hM₀ : ∀ x, ‖M x‖ ≤ H)
    (hA : Continuous A) (hA₀ : ∀ x, ‖A x‖ ≤ H) (hg : GaussFormTest g) (hh : GaussFormTest h)
    (b : ℝ) :
    let f (x : E) := b * g x + h x
    gaussOscillatorForm M A f f =
      b ^ 2 * gaussOscillatorForm M A g g + 2 * b * gaussOscillatorForm M A g h +
        gaussOscillatorForm M A h h := by
  dsimp only
  let d := (Module.finrank ℝ E : ℝ) / 2
  let Q (g h : E → ℝ) (x : E) := M x ^ 2 * (inner ℝ (gradient g x) (gradient h x) +
    (‖x‖ ^ 2 / 4 - d - A x) * g x * h x)
  let f (x : E) := b * g x + h x
  have hE (x : E) : gradient f x = b • gradient g x + gradient h x := by
    rw [gauss_gradient_add ((hg.smooth.differentiable one_ne_zero x).const_mul b)
      (hh.smooth.differentiable one_ne_zero x),
      gauss_gradient_scale (hg.smooth.differentiable one_ne_zero x)]
  have he (x : E) : Q f f x = b ^ 2 * Q g g x + (2 * b) * Q g h x + Q h h x := by
    dsimp only [Q, f]
    change M x ^ 2 * (inner ℝ (gradient f x) (gradient f x) + _) = _
    rw [hE]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (gradient h x) (gradient g x)]
    ring
  change (∫ x, Q f f x) = b ^ 2 * (∫ x, Q g g x) + 2 * b * (∫ x, Q g h x) + ∫ x, Q h h x
  simp_rw [he]
  have h₀ : Integrable (fun x => b ^ 2 * Q g g x) :=
    (gauss_oscillator_integrable hM hM₀ hA hA₀ hg hg).const_mul _
  have h₁ : Integrable (fun x => (2 * b) * Q g h x) :=
    (gauss_oscillator_integrable hM hM₀ hA hA₀ hg hh).const_mul _
  have h₂ : Integrable (Q h h) := gauss_oscillator_integrable hM hM₀ hA hA₀ hh hh
  have hi : Integrable (fun x => b ^ 2 * Q g g x + (2 * b) * Q g h x) := h₀.add h₁
  rw [integral_add hi h₂, integral_add h₀ h₁, integral_const_mul, integral_const_mul]

end KPZ
