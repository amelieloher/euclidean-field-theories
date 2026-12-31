module

public import Phi44.Defs.S12.WeakCalculus
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Combining the tests at two lengths

Lines 5262–5268 use the tested identities with weights `1/α_R`
and `1/α_{R'}`. This file records the scalar combination and the
bounds used to extract the conditional norm.
-/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Ratio

/-- The factor on the common source after adding the normalized tested
equations is `ᾱ/α_{R'}`. -/
public theorem normalized_test_identity
    {mean old dr dr' force pred avg source ℓ a a' q L t R : ℂ}
    (hℓ : ℓ ≠ 0) (ha : a ≠ 0) (ha' : a' ≠ 0)
    (hq : q ≠ 0) (hR : R ≠ 0) (ht : t / ℓ = R⁻¹)
    (hnew : mean / ℓ - dr = L * (a * force + pred))
    (hold : dr' = old / ℓ - L * avg - L * (a' - 1) * force)
    (hsrc : source = force + pred) :
    mean / (a * q * R) - (L / a' * t / q) * source =
      t * ((dr / a - dr' / a') / q) + old / (a' * q * R) -
        (L * t / (a' * q)) * avg + (L * t / q) * (a⁻¹ - a'⁻¹) * pred := by
  have ht' : t * R = ℓ := by
    apply (eq_div_iff hR).mp
    have e : t = ℓ / R := by
      have hh := (div_eq_iff hℓ).mp ht
      rw [div_eq_mul_inv, mul_comm]
      exact hh
    exact e
  have hm : mean = ℓ * (dr + L * (a * force + pred)) := by
    rw [mul_comm ℓ]
    apply (div_eq_iff hℓ).mp
    linear_combination hnew
  have ht₀ : t ≠ 0 := by
    intro ht0
    rw [ht0, zero_mul] at ht'
    exact hℓ ht'.symm
  rw [hsrc, hold, hm, ← ht']
  field_simp
  ring

/-- The scalar norm scales by the absolute value of a coefficient. -/
public theorem scalar_norm_mul {ι : Type*} {μ : Measure (ι → ℝ)}
    {f : (ι → ℝ) → ℂ} (hf : MemLp f 2 μ) (c : ℂ) :
    Real.sqrt (sqNorm μ (fun x => c * f x)).toReal = ‖c‖ * Real.sqrt (sqNorm μ f).toReal := by
  have hh : MemLp (c • f) 2 μ := hf.const_smul _
  change Real.sqrt (sqNorm μ (c • f)).toReal = _
  rw [TwoGrad.scalar_norm_eq hh, TwoGrad.scalar_norm_eq hf, MemLp.toLp_const_smul, norm_smul]

/-- Difference of norms is bounded by the norm of the difference. -/
public theorem scalar_norm_gap {ι : Type*} {μ : Measure (ι → ℝ)}
    {u v : (ι → ℝ) → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    |Real.sqrt (sqNorm μ u).toReal - Real.sqrt (sqNorm μ v).toReal| ≤
      Real.sqrt (sqNorm μ (u - v)).toReal := by
  rw [TwoGrad.scalar_norm_eq hu, TwoGrad.scalar_norm_eq hv, TwoGrad.scalar_norm_eq (hu.sub hv),
    MemLp.toLp_sub hu hv, ← Real.norm_eq_abs]
  exact abs_norm_sub_norm_le ..

end Phi44.Proofs.Ratio
