module

public import Phi44.Statements.S12.ResponseIdentities
import Phi44.Proofs.S1314.Cubic.EnergyNorms
import Phi44.Proofs.S1314.TwoGrad.WeakLinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Generator of the positive-scale response increments

The common linear term in (e.identities), paper line 4117, cancels.
Step 1 at line 4239 bounds the two remaining terms by (e.entry).
-/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Average

open TwoGrad

/-- A scaled difference of the nonlinear responses bounds the generator
of the positive-scale increment. -/
public theorem increment_generator_le {N : ℕ} [NeZero N]
    (hI : ResponseIdentities.Stmt) (mass g : ℝ) (hg : 0 < g)
    (k : TorusSite N) {A : ℝ → ℝ} {Z : ℝ → TorusField N → ℂ}
    {G : ℝ → TorusField N → TorusSite N → ℂ}
    (hF : IsResponseFamily (torusGibbs N mass g) (wave k) (waveCoeff k) A Z G)
    (hX : MemLp (wave k) 2 (torusGibbs N mass g)) {R r δ : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hδ : 0 ≤ δ)
    (hs : sqNorm (torusGibbs N mass g)
      (nonlinearResponse (torusGibbs N mass g) (wave k) (Z r)) ≤ ENNReal.ofReal ((δ * r) ^ 2))
    (hentry : sqNorm (torusGibbs N mass g)
      (nonlinearResponse (torusGibbs N mass g) (wave k) (Z R)) ≤
      ENNReal.ofReal ((R / r) ^ 4) * sqNorm (torusGibbs N mass g)
        (nonlinearResponse (torusGibbs N mass g) (wave k) (Z r))) :
    let μ := torusGibbs N mass g
    let W s := nonlinearResponse μ (wave k) (Z s)
    let h := fun φ => (((R ^ 2)⁻¹ : ℝ) : ℂ) * W R φ - (((r ^ 2)⁻¹ : ℝ) : ℂ) * W r φ
    IsWeakGenerator μ (fun φ => Z R φ - Z r φ) (fun φ x => G R φ x - G r φ x) h ∧
      R * Real.sqrt (sqNorm μ h).toReal ≤ 2 * (R / r) * δ := by
  intro μ W h
  have hWR : MemLp (W R) 2 μ := (hF R hR).2.1.1.sub (hX.const_mul _)
  have hWr : MemLp (W r) 2 μ := (hF r hr).2.1.1.sub (hX.const_mul _)
  have hGR := (hI N mass g hg k A Z G hF R hR).2.2.2.2.2
  have hGr := (hI N mass g hg k A Z G hF r hr).2.2.2.2.2
  refine ⟨?_, ?_⟩
  · have hh := weakGenerator_lincomb hGR hGr 1 (-1)
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, neg_sub] at hh
    convert hh using 1
    funext φ
    dsimp only [h, μ, W]
    push_cast
    ring
  · have hsR : sqNorm μ (W R) ≤ ENNReal.ofReal (((R / r) ^ 2 * (δ * r)) ^ 2) := by
      refine hentry.trans ((mul_le_mul' le_rfl hs).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (pow_nonneg (div_nonneg hR.le hr.le) _)]
      congr 1
      ring
    have hrn : cubicNorm μ (W r) ≤ δ * r :=
      cubic_norm_le_of_sq_le (mul_nonneg hδ hr.le) hs
    have hRn : cubicNorm μ (W R) ≤ (R / r) ^ 2 * (δ * r) :=
      cubic_norm_le_of_sq_le (mul_nonneg (sq_nonneg _) (mul_nonneg hδ hr.le)) hsR
    let p : ℂ := ((R ^ 2)⁻¹ : ℝ)
    let q : ℂ := -((r ^ 2)⁻¹ : ℝ)
    have he : h = p • W R + q • W r := by
      funext φ
      simp only [h, p, q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, sub_eq_add_neg]
    have hn := cubic_norm_add (hWR.const_smul p) (hWr.const_smul q)
    rw [cubic_norm_smul hWR, cubic_norm_smul hWr] at hn
    change R * cubicNorm μ h ≤ _
    rw [he]
    calc
      _ ≤ R * (‖p‖ * cubicNorm μ (W R) + ‖q‖ * cubicNorm μ (W r)) :=
        mul_le_mul_of_nonneg_left hn hR.le
      _ ≤ R * ((R ^ 2)⁻¹ * ((R / r) ^ 2 * (δ * r)) + (r ^ 2)⁻¹ * (δ * r)) := by
        dsimp only [p, q]
        rw [norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ (R ^ 2)⁻¹),
          Real.norm_of_nonneg (by positivity : 0 ≤ (r ^ 2)⁻¹)]
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hRn (by positivity))
          (mul_le_mul_of_nonneg_left hrn (by positivity))) hR.le
      _ = _ := by field_simp [hR.ne', hr.ne']; ring

end Phi44.Proofs.Average
