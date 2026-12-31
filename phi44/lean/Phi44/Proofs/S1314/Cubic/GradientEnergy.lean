module

public import Phi44.Proofs.S1314.Cubic.LocalizedGradient
public import Phi44.Proofs.S1314.Cubic.WeakGenerator
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Translation-invariant Wick gradient energy

The sum of the gradient squares is the expectation of the rescaled
square at one origin, for either translation-invariant law in
paper line 4819.
-/

open Matrix MeasureTheory Finset
open scoped Matrix ENNReal

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- Integrating over the Gibbs law is invariant under translation
whenever the energy has that invariance. -/
public theorem cubic_gibbs_translate (H : TorusField N → ℝ)
    (hH : ∀ a (φ : TorusField N), H (fun x => φ (x + a)) = H φ)
    (a : TorusSite N) (F : TorusField N → ℝ) :
    (∫ φ, F (fun x => φ (x + a)) ∂gibbsLaw H) = ∫ φ, F φ ∂gibbsLaw H := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : TorusSite N => ℝ) (Equiv.addRight a).symm
  have he (φ : TorusField N) : e φ = fun x => φ (x + a) := by
    funext x
    simp only [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, Equiv.symm_symm, cast_eq]
    rfl
  have hpres : MeasurePreserving e volume volume := volume_measurePreserving_piCongrLeft _ _
  rw [gibbsLaw, integral_tilted, integral_tilted]
  have ht := hpres.integral_comp' (fun φ => (Real.exp (-H φ) / ∫ ψ, Real.exp (-H ψ)) • F φ)
  simpa only [Function.comp_def, he, hH] using ht

private theorem cubic_grad_translate (C : Matrix (TorusSite N) (TorusSite N) ℝ)
    (K : TorusSite N × TorusSite N × TorusSite N → ℝ)
    (h₁ : ∀ i j k, K (j, i, k) = K (i, j, k)) (h₂ : ∀ i j k, K (i, k, j) = K (i, j, k))
    (hC : ∀ i j a, C (i + a) (j + a) = C i j)
    (hTr : ∀ i j k a, K (i + a, j + a, k + a) = K (i, j, k))
    (x a : TorusSite N) (φ : TorusField N) :
    sitePartial (x + a) (cubicWickTensor C K) φ =
      sitePartial x (cubicWickTensor C K) (fun i => φ (i + a)) := by
  rw [cubic_wickTensor_first C K h₁ h₂, cubic_wickTensor_first C K h₁ h₂]
  congr 1
  let e : Equiv.Perm (TorusSite N) := Equiv.addRight a
  calc
    _ = ∑ i, ∑ j, K (x + a, i + a, j + a) * (φ (i + a) * φ (j + a) - C (i + a) (j + a)) := by
      calc
        _ = ∑ i, ∑ j, K (x + a, i + a, j) * (φ (i + a) * φ j - C (i + a) j) :=
          (Equiv.sum_comp e (fun i => ∑ j, K (x + a, i, j) * (φ i * φ j - C i j))).symm
        _ = _ := sum_congr rfl fun i _ =>
          (Equiv.sum_comp e (fun j => K (x + a, i + a, j) * (φ (i + a) * φ j - C (i + a) j))).symm
    _ = _ := by simp only [hTr, hC]

/-- Under a translation-invariant law the gradient energy equals the
expectation of the local test used in the chain comparison. -/
public theorem cubic_gradientEnergy_local (C : Matrix (TorusSite N) (TorusSite N) ℝ)
    (K : TorusSite N × TorusSite N × TorusSite N → ℝ)
    (h₁ : ∀ i j k, K (j, i, k) = K (i, j, k)) (h₂ : ∀ i j k, K (i, k, j) = K (i, j, k))
    (hC : ∀ i j a, C (i + a) (j + a) = C i j)
    (hTr : ∀ i j k a, K (i + a, j + a, k + a) = K (i, j, k))
    (μ : Measure (TorusField N))
    (hμ : ∀ a (F : TorusField N → ℝ), (∫ φ, F (fun i => φ (i + a)) ∂μ) = ∫ φ, F φ ∂μ)
    (hG : ∀ i, MemLp (fun φ => (sitePartial i (cubicWickTensor C K) φ : ℂ)) 2 μ) :
    (sqNormField μ (fun φ i => (sitePartial i (cubicWickTensor C K) φ : ℂ))).toReal =
      ∫ φ, ((N : ℝ) ^ 2 * sitePartial 0 (cubicWickTensor C K) φ) ^ 2 ∂μ := by
  let g (i : TorusSite N) (φ : TorusField N) := sitePartial i (cubicWickTensor C K) φ
  have hgi (i : TorusSite N) : Integrable (fun φ => (g i φ) ^ 2) μ := by
    have hh := (memLp_two_iff_integrable_sq_norm (hG i).aestronglyMeasurable).mp (hG i)
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hh
  have hloc (i : TorusSite N) : (∫ φ, (g i φ) ^ 2 ∂μ) = ∫ φ, (g 0 φ) ^ 2 ∂μ := by
    have hh (φ : TorusField N) : g i φ = g 0 (fun j => φ (j + i)) := by
      simpa only [zero_add] using cubic_grad_translate C K h₁ h₂ hC hTr 0 i φ
    simp_rw [hh]
    exact hμ i (fun φ => (g 0 φ) ^ 2)
  have he (φ : TorusField N) : (∑ i, ‖(g i φ : ℂ)‖ₑ ^ 2) =
      ENNReal.ofReal (∑ i, g i φ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    refine sum_congr rfl fun i _ => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change (∫⁻ φ, ∑ i, ‖(g i φ : ℂ)‖ₑ ^ 2 ∂μ).toReal = ∫ φ, ((N : ℝ) ^ 2 * g 0 φ) ^ 2 ∂μ
  simp_rw [he]
  have hGi : Integrable (fun φ => ∑ i, g i φ ^ 2) μ :=
    integrable_finsetSum _ fun i _ => hgi i
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun φ => sum_nonneg fun i _ => sq_nonneg (g i φ))
      hGi.aestronglyMeasurable,
    integral_finsetSum _ (fun i _ => hgi i)]
  simp only [hloc, mul_pow, ← pow_mul, integral_const_mul, sum_const, card_univ, nsmul_eq_mul, TorusSite,
    Fintype.card_pi, ZMod.card, prod_const, Fintype.card_fin, Nat.cast_pow]

end Phi44.Proofs
