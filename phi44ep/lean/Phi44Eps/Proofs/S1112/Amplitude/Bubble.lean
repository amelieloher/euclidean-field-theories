module

public import Phi44Eps.Proofs.S1112.Amplitude.Forcing
import Mathlib.MeasureTheory.Integral.Prod
import Phi44Eps.Proofs.S1112.Amplitude.Lines
import Phi44Eps.Proofs.S1112.Amplitude.Transforms
import Phi44Eps.Proofs.S1112.Free.Fourier
import Phi44Eps.Proofs.S1112.Free.Increment
import Phi44Eps.Proofs.S1112.Free.Symbol

/-!
# The bubble in real space

Paper `paper/phi44eps.tex`, lines 4545–4575: with `J_r` the kernel of the derivative of `𝒢_r` at `ε = 0`, the bubble with one line differentiated is the transform of `𝒢_r J_r`, its integral over the cutoffs is half the transform of
`𝒢_r²` minus its value at the origin, and one more trace gives the transform of `𝒢_r² J_r`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.SmallEps

open FreeField

variable {r : ℝ}

/-- `∫ 𝒢_r(x)² (cos(p·x) - 1) dx` at `ε = 0`. -/
@[expose] noncomputable def bubbleWave (r : ℝ) (p : Space) : ℝ := ∫ x : Space, freeCutDensity 0 r x ^ 2 * (Real.cos ⟪p, x⟫ - 1)

/-- `∫ 𝒢_r(x)² J_r(x) (cos(p·x) - 1) dx` at `ε = 0`. -/
@[expose] noncomputable def sunsetRate (r : ℝ) (p : Space) : ℝ := ∫ x : Space, freeCutDensity 0 r x ^ 2 * freeCutIncrement 0 r x * (Real.cos ⟪p, x⟫ - 1)

/-- `∫ 𝒢_r(x)³ (cos(p·x) - 1) dx` at `ε = 0`. -/
@[expose] noncomputable def sunsetWave (r : ℝ) (p : Space) : ℝ := ∫ x : Space, freeCutDensity 0 r x ^ 3 * (Real.cos ⟪p, x⟫ - 1)

private theorem integral_line_cos (hr : 0 < r) (p x : Space) : (2 * Real.pi)⁻¹ ^ 3 * ∫ k : Space, cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * Real.cos ⟪p + k, x⟫ =
    freeCutIncrement 0 r x * Real.cos ⟪p, x⟫ := by
  have hi := integrable_line hr
  have h1 : Integrable fun k : Space => cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * Real.cos ⟪k, x⟫ := hi.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => Real.abs_cos_le_one _)
  have h2 : Integrable fun k : Space => cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * Real.sin ⟪k, x⟫ := hi.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => Real.abs_sin_le_one _)
  have h3 : ∫ k : Space, cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * Real.sin ⟪k, x⟫ = 0 := by
    have h := integral_neg_eq_self (fun k : Space => cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * Real.sin ⟪k, x⟫) volume
    simp only [cutDensityFourier_neg, freeCutFourier_neg, inner_neg_left, Real.sin_neg, mul_neg, integral_neg] at h
    linarith
  have e (k : Space) : cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * Real.cos ⟪p + k, x⟫ =
      Real.cos ⟪p, x⟫ * (cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * Real.cos ⟪k, x⟫) - Real.sin ⟪p, x⟫ * (cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * Real.sin ⟪k, x⟫) := by
    rw [inner_add_left, Real.cos_add]
    ring
  simp only [e]
  rw [integral_sub (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul, h3, freeCutIncrement_eq le_rfl zero_lt_one hr]
  ring

/-- The average of a transform over the momentum of the differentiated line. -/
theorem average (hr : 0 < r) {w : Space → ℝ} (hw : Integrable w) (p : Space) :
    (2 * Real.pi)⁻¹ ^ 3 * ∫ k : Space, cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * ∫ x : Space, w x * Real.cos ⟪p + k, x⟫ = ∫ x : Space, w x * freeCutIncrement 0 r x * Real.cos ⟪p, x⟫ := by
  have hi : Integrable (Function.uncurry fun (k x : Space) => cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * (w x * Real.cos ⟪p + k, x⟫)) (volume.prod volume) := by
    refine (((integrable_line hr).mul_prod hw).mul_bdd (c := 1) (g := fun z : Space × Space => Real.cos ⟪p + z.1, z.2⟫) (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun _ => Real.abs_cos_le_one _)).congr (.of_forall fun z => ?_)
    simp only [Function.uncurry]
    ring
  have e0 (k : Space) : cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * ∫ x : Space, w x * Real.cos ⟪p + k, x⟫ = ∫ x : Space, cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * (w x * Real.cos ⟪p + k, x⟫) :=
    (integral_const_mul _ _).symm
  simp only [e0]
  rw [integral_integral_swap hi, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  have e (k : Space) : cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * (w x * Real.cos ⟪p + k, x⟫) = w x * (cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * Real.cos ⟪p + k, x⟫) := by ring
  simp only [e]
  rw [integral_const_mul, mul_left_comm, integral_line_cos hr, mul_assoc]

private theorem abs_increment_le (hr : 0 < r) (x : Space) : |freeCutIncrement 0 r x| ≤ (2 * Real.pi)⁻¹ ^ 3 * ∫ k : Space, |cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2| := by
  have hp := Real.pi_pos
  rw [freeCutIncrement_eq le_rfl zero_lt_one hr, abs_mul, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_of_norm_le (integrable_line hr).abs (.of_forall fun k => ?_))) (by positivity)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem integrable_mul_increment (hr : 0 < r) {w : Space → ℝ} (hw : Integrable w) : Integrable fun x : Space => w x * freeCutIncrement 0 r x :=
  hw.mul_bdd (continuous_freeCutIncrement le_rfl zero_lt_one hr).aestronglyMeasurable (.of_forall fun x => abs_increment_le hr x)

private theorem integrable_mul_cos {w : Space → ℝ} (hw : Integrable w) (p : Space) : Integrable fun x : Space => w x * Real.cos ⟪p, x⟫ :=
  hw.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => Real.abs_cos_le_one _)

/-- The bubble with one line differentiated, in real space. -/
theorem bubbleRate_eq (hr : 0 < r) (p : Space) : bubbleRate r p = ∫ x : Space, freeCutDensity 0 r x * freeCutIncrement 0 r x * Real.cos ⟪p, x⟫ := by
  rw [← average hr (integrable_freeCutDensity le_rfl zero_lt_one hr), bubbleRate]
  simp only [integral_freeCutDensity_cos le_rfl zero_lt_one hr]

theorem bubbleRate_sub (hr : 0 < r) (p : Space) : bubbleRate r p - bubbleRate r 0 = ∫ x : Space, freeCutDensity 0 r x * freeCutIncrement 0 r x * (Real.cos ⟪p, x⟫ - 1) := by
  have hi := integrable_mul_increment hr (integrable_freeCutDensity le_rfl zero_lt_one hr)
  rw [bubbleRate_eq hr, bubbleRate_eq hr, ← integral_sub (integrable_mul_cos hi p) (integrable_mul_cos hi 0)]
  simp only [inner_zero_left, Real.cos_zero, mul_sub]

/-- The integral of the bubble over the cutoffs. -/
theorem integral_bubble (hr : 0 < r) (p : Space) : IntegrableOn (fun s => (bubbleRate s p - bubbleRate s 0) / s) (Ioc 0 r) ∧ ∫ s in Ioc 0 r, (bubbleRate s p - bubbleRate s 0) / s = 1 / 2 * bubbleWave r p := by
  obtain ⟨h1, h2⟩ := integral_power 1 hr p (integrable_square hr p)
  have e : ∀ s ∈ Ioc 0 r, 1 / 2 * ((∫ x : Space, (((1 : ℕ) : ℝ) + 1) * freeCutDensity 0 s x ^ 1 * freeCutIncrement 0 s x * (Real.cos ⟪p, x⟫ - 1)) / s) = (bubbleRate s p - bubbleRate s 0) / s := fun s hs => by
    rw [bubbleRate_sub hs.1, ← mul_div_assoc, ← integral_const_mul]
    congr 2
    funext x
    push_cast
    ring
  refine ⟨IntegrableOn.congr_fun (h1.const_mul (1 / 2)) e measurableSet_Ioc, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioc e, integral_const_mul, h2, bubbleWave]

private theorem integrable_square' (hr : 0 < r) (p : Space) : Integrable fun x : Space => freeCutDensity 0 r x ^ 2 * (Real.cos ⟪p, x⟫ - 1) :=
  (integrable_square hr p).neg.congr (.of_forall fun x => by simp only [Pi.neg_apply]; ring)

theorem bubbleWave_zero (r : ℝ) : bubbleWave r 0 = 0 := by simp [bubbleWave]

/-- The trace of the bubble: the third line is differentiated. -/
theorem average_bubbleWave (hr : 0 < r) (q : Space) : (2 * Real.pi)⁻¹ ^ 3 * ∫ k : Space, cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * (bubbleWave r (q + k) + bubbleWave r (q - k) - 2 * bubbleWave r k) = 2 * sunsetRate r q := by
  have e (k : Space) : bubbleWave r (q + k) + bubbleWave r (q - k) - 2 * bubbleWave r k = 2 * ∫ x : Space, freeCutDensity 0 r x ^ 2 * (Real.cos ⟪q, x⟫ - 1) * Real.cos ⟪0 + k, x⟫ := by
    simp only [bubbleWave]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (integrable_square' hr _) (integrable_square' hr _),
      ← integral_sub ((integrable_square' hr _).fun_add (integrable_square' hr _)) ((integrable_square' hr _).const_mul _)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    beta_reduce
    rw [zero_add, inner_add_left, inner_sub_left, Real.cos_add, Real.cos_sub]
    ring
  have h := average hr (integrable_square' hr q) 0
  have e2 (k : Space) (a : ℝ) : cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * (2 * a) = 2 * (cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * a) := by ring
  simp only [e, e2]
  rw [integral_const_mul, mul_left_comm, h, sunsetRate]
  simp only [inner_zero_left, Real.cos_zero, mul_one]
  congr 2
  funext x
  ring

/-- The integral of the sunset over the cutoffs. -/
theorem integral_sunset (hr : 0 < r) (p : Space) : IntegrableOn (fun s => sunsetRate s p / s) (Ioc 0 r) ∧ ∫ s in Ioc 0 r, sunsetRate s p / s = 1 / 3 * sunsetWave r p := by
  obtain ⟨h1, h2⟩ := integral_power 2 hr p (integrable_cube hr p)
  have e : ∀ s ∈ Ioc 0 r, 1 / 3 * ((∫ x : Space, (((2 : ℕ) : ℝ) + 1) * freeCutDensity 0 s x ^ 2 * freeCutIncrement 0 s x * (Real.cos ⟪p, x⟫ - 1)) / s) = sunsetRate s p / s := fun s hs => by
    rw [sunsetRate, ← mul_div_assoc, ← integral_const_mul]
    congr 2
    funext x
    push_cast
    ring
  refine ⟨IntegrableOn.congr_fun (h1.const_mul (1 / 3)) e measurableSet_Ioc, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioc e, integral_const_mul, h2, sunsetWave]

end Phi44Eps.Proofs.SmallEps
