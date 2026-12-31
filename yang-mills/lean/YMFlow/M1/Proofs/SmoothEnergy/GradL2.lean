module

public import YMFlow.M1.Proofs.SmoothEnergy.Level
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.ZMod.Defs
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.Taylor.Taylor12

/-!
# SmoothEnergy: the `L²` norm of the gradient of `Υ` at one link

`lintegral_grad_le`: from `Mean` (with `S = L⁴`), the gradient inequality and the invariance of the law,
`∫⁻ |∇Υ_e|² ≤ 4 Cp² α / min(τ,8) · X`, where `|E Υ| + α² E 𝒩_{τ/2} ≤ L⁴ X`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.SmoothEnergy

open YMFlow

variable {N : ℕ} {L : ℕ+}

theorem lintegral_grad_le
    (hmul : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hconj : ∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V)
    (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V)
    (hexp : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    {μ : Measure (Field (Torus L) (SU N))} {Υ : Field (Torus L) (SU N) → ℝ} {Cp α τ X : ℝ}
    (hCp : 1 ≤ Cp) (hα : 1 ≤ α) (hτ : 0 < τ)
    (hΥ : IsCk 6 Υ Finset.univ)
    (hd1 : ∀ (e : Link (Torus L)) (A : Field (Torus L) (Lie N)), IsUnitFieldAt e A →
      ∀ U, |mixedDeriv Υ (fun _ : Fin 1 => A) U| ≤ Cp * α)
    (hcurve : ∀ (U : Field (Torus L) (SU N)) (A : Field (Torus L) (Lie N)),
      ContDiff ℝ 2 (fun t : ℝ => Υ (expMul (t • A) U)) ∧
        ∀ s, -(Cp * α * ∑ e, ‖A e‖ ^ 2) ≤ iteratedDeriv 2 (fun t : ℝ => Υ (expMul (t • A) U)) s)
    (hup : ∀ U, Υ U ≤ Cp * α ^ 2 * (plaqCount τ U : ℝ))
    (hΥi : Integrable Υ μ) (hNi : Integrable (fun U => (plaqCount (τ / 2) U : ℝ)) μ)
    (hT : |∫ U, Υ U ∂μ| + α ^ 2 * ∫ U, (plaqCount (τ / 2) U : ℝ) ∂μ ≤ ((L : ℕ) : ℝ) ^ 4 * X)
    (hΥinv : ∀ Θ : Sym (Torus L), ∀ U, Υ (Θ.pull U) = Υ U)
    (hμ : ∀ Θ : Sym (Torus L), μ.map (fun V => Θ.pull V) = μ) (e : Link (Torus L)) :
    ∫⁻ U, ENNReal.ofReal (‖lieGrad Υ U e‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (4 * Cp ^ 2 * α / min τ 8 * X) := by
  set θ := min τ 8 with hθ
  have hθ0 : 0 < θ := lt_min hτ (by norm_num)
  have hα0 : 0 < α := by linarith
  have hCp0 : 0 < Cp := by linarith
  set c' := 16 * (Cp * α) / θ with hc'
  have hc'0 : 0 < c' := by positivity
  set B : Field (Torus L) (SU N) → ℝ := fun U => Cp * α ^ 2 * (plaqCount (τ / 2) U : ℝ) - Υ U with hB
  have hCk : ∀ U, DifferentiableAt ℝ (chartF Υ U) 0 := fun U =>
    ((Lib.SUChart.contDiffAt_chartF hΥ U).differentiableAt (by simp))
  have hg := fun U => grad_ineq hmul hconj hinv hexp hCp hα hτ hCk hd1 hcurve hup U
  have hQB : ∀ U, ∑ e, ‖lieGrad Υ U e‖ ^ 2 ≤ c' * B U := by
    intro U
    have h := hg U
    have e1 : c' * (θ / (16 * (Cp * α))) = 1 := by rw [hc']; field_simp
    have := mul_le_mul_of_nonneg_left h hc'0.le
    rw [← mul_assoc, e1, one_mul] at this
    exact this
  have hB0 : ∀ U, 0 ≤ B U := fun U => by
    have h := hg U
    have : 0 ≤ θ / (16 * (Cp * α)) * ∑ e, ‖lieGrad Υ U e‖ ^ 2 := by positivity
    show 0 ≤ Cp * α ^ 2 * (plaqCount (τ / 2) U : ℝ) - Υ U
    linarith
  have hBi : Integrable B μ := (hNi.const_mul _).sub hΥi
  have hBint : ∫ U, B U ∂μ ≤ Cp * (((L : ℕ) : ℝ) ^ 4 * X) := by
    have e1 : ∫ U, B U ∂μ = Cp * α ^ 2 * ∫ U, (plaqCount (τ / 2) U : ℝ) ∂μ - ∫ U, Υ U ∂μ := by
      rw [hB]; simp only
      rw [integral_sub (hNi.const_mul _) hΥi, integral_const_mul]
    rw [e1]
    have hN0 : 0 ≤ ∫ U, (plaqCount (τ / 2) U : ℝ) ∂μ := integral_nonneg fun U => Nat.cast_nonneg _
    have h2 : 0 ≤ α ^ 2 * ∫ U, (plaqCount (τ / 2) U : ℝ) ∂μ := by positivity
    have h3 := neg_abs_le (∫ U, Υ U ∂μ)
    nlinarith [abs_nonneg (∫ U, Υ U ∂μ)]
  -- the integral of the sum
  have hsum : ∑ e', ∫⁻ U, ENNReal.ofReal (‖lieGrad Υ U e'‖ ^ 2) ∂μ ≤
      ENNReal.ofReal c' * ENNReal.ofReal (∫ U, B U ∂μ) := by
    refine (sum_lintegral_le Finset.univ μ _).trans ?_
    have h1 : ∀ U, ∑ e', ENNReal.ofReal (‖lieGrad Υ U e'‖ ^ 2) ≤ ENNReal.ofReal c' * ENNReal.ofReal (B U) := by
      intro U
      rw [← ENNReal.ofReal_sum_of_nonneg (fun e' _ => by positivity), ← ENNReal.ofReal_mul hc'0.le]
      exact ENNReal.ofReal_le_ofReal (hQB U)
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal hBi (Filter.Eventually.of_forall hB0)]
  have heq : ∀ e', ∫⁻ U, ENNReal.ofReal (‖lieGrad Υ U e'‖ ^ 2) ∂μ =
      ∫⁻ U, ENNReal.ofReal (‖lieGrad Υ U e‖ ^ 2) ∂μ := fun e' => lintegral_grad_eq hΥinv hμ e' e
  simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hS : (0 : ℝ) < ((L : ℕ) : ℝ) := by exact_mod_cast L.pos
  have hX : 0 ≤ X := by
    have : 0 ≤ ((L : ℕ) : ℝ) ^ 4 * X := le_trans (by positivity) hT
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have hcard : ((Fintype.card (Link (Torus L)) : ℕ) : ℝ≥0∞) = ENNReal.ofReal (4 * ((L : ℕ) : ℝ) ^ 4) := by
    rw [← Lib.Taylor.card_link_SmoothEnergy, ENNReal.ofReal_natCast]
  rw [hcard] at hsum
  have hrhs : ENNReal.ofReal c' * ENNReal.ofReal (∫ U, B U ∂μ) ≤
      ENNReal.ofReal (4 * ((L : ℕ) : ℝ) ^ 4) * ENNReal.ofReal (4 * Cp ^ 2 * α / θ * X) := by
    rw [← ENNReal.ofReal_mul hc'0.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc c' * ∫ U, B U ∂μ ≤ c' * (Cp * (((L : ℕ) : ℝ) ^ 4 * X)) := mul_le_mul_of_nonneg_left hBint hc'0.le
      _ = _ := by rw [hc']; field_simp; ring
  have h4 : ENNReal.ofReal (4 * ((L : ℕ) : ℝ) ^ 4) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  exact (ENNReal.mul_le_mul_iff_right h4 ENNReal.ofReal_ne_top).1 (hsum.trans hrhs)

end YMFlow.M1.SmoothEnergy
