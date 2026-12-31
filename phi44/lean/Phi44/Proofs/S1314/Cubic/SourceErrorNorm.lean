module

public import Phi44.Proofs.S1314.Cubic.EnergyNorms
public import Phi44.Proofs.S1314.Cubic.ProjectionCoefficient
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Norm of the projected source error

The projected reference force and the Wick replacement are combined
with the coefficient and score estimates in lines 4813–4814.
-/

open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate Matrix

namespace Phi44.Proofs

variable {N : ℕ} {μ : Measure (TorusField N)}

public theorem cubic_norm_eq_lpNorm {F : TorusField N → ℂ} (hF : MemLp F 2 μ) :
    cubicNorm μ F = lpNorm F 2 μ := by
  rw [cubic_norm_of_memLp hF, Lp.norm_def, eLpNorm_congr_ae hF.coeFn_toLp, toReal_eLpNorm]

private theorem perp_add {Y F G : TorusField N → ℂ}
    (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    perpPart μ Y (F + G) = perpPart μ Y F + perpPart μ Y G := by
  funext φ
  simp only [perpPart, Pi.add_apply, cubic_sector_scalar_add hY hF hG]
  ring

private theorem perp_scale (Y F : TorusField N → ℂ) (a : ℂ) :
    perpPart μ Y (a • F) = a • perpPart μ Y F := by
  funext φ
  simp only [perpPart, Pi.smul_apply, smul_eq_mul, cubic_sector_scalar_scale]
  ring

/-- The order-g bound on the force with its wave component removed. -/
public theorem cubic_projected_force_norm {Y LY W : TorusField N → ℂ}
    (hY : MemLp Y 2 μ) (hLY : MemLp LY 2 μ) (hW : MemLp W 2 μ)
    {ν g C : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hC : 0 ≤ C)
    (hWick : sqNorm μ (perpPart μ Y W) ≤ ENNReal.ofReal (C ^ 2))
    (hMix : sqNorm μ (perpPart μ Y (LY + ((ν ^ 2 * g : ℝ) : ℂ) • W)) ≤ ENNReal.ofReal ((C * g ^ 2) ^ 2)) :
    cubicNorm μ (perpPart μ Y LY) ≤ 5 * C * g := by
  let c : ℂ := (ν ^ 2 * g : ℝ)
  let A := perpPart μ Y (LY + c • W)
  let B := perpPart μ Y W
  have hA := cubic_sector_perp_memLp (hLY.add (hW.const_smul c)) hY
  have hB := cubic_sector_perp_memLp hW hY
  have h : perpPart μ Y LY = A + (-c) • B := by
    dsimp [A, B]
    rw [perp_add hY hLY (hW.const_smul c), perp_scale, neg_smul, add_neg_cancel_right]
  have hνpos : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
  have hνsq : ν ^ 2 ≤ 4 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hν.2) (show 0 ≤ ν + 2 by positivity)]
  have hc : ‖(-c)‖ = ν ^ 2 * g := by rw [norm_neg, show c = ((ν ^ 2 * g : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h]
  refine (cubic_norm_add hA (hB.const_smul (-c))).trans ?_
  rw [cubic_norm_smul hB, hc]
  have ht := add_le_add (cubic_norm_le_of_sq_le (mul_nonneg hC (sq_nonneg _)) hMix)
    (mul_le_mul_of_nonneg_left (cubic_norm_le_of_sq_le hC hWick) (by positivity : 0 ≤ ν ^ 2 * g))
  refine ht.trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (mul_nonneg hg (sub_nonneg.mpr hg₁)) hC
  have h₂ := mul_le_mul_of_nonneg_right hνsq (mul_nonneg hg hC)
  nlinarith only [h₁, h₂]

/-- The datum for the normalized difference has order-g norm once
the Wick replacement, score, and wave coefficient have been bounded. -/
public theorem cubic_comparison_datum_bound {Y LY W Q z : TorusField N → ℂ}
    (hY : MemLp Y 2 μ) (hLY : MemLp LY 2 μ) (hW : MemLp W 2 μ)
    (hQ : MemLp Q 2 μ) (hz : MemLp z 2 μ)
    {ν g A B C D : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (hg : 0 < g) (hg₁ : g ≤ 1)
    (_hA : 0 ≤ A) (_hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) {a : ℂ}
    (hSource : cubicNorm μ (z + ((ν ^ 2 * g : ℝ) : ℂ) • perpPart μ Y W) ≤ A * g ^ 2)
    (hScore : cubicNorm μ (perpPart μ Y Q) ≤ B * g)
    (hForce : cubicNorm μ (perpPart μ Y LY) ≤ C * g)
    (ha : ‖a‖ ≤ D * g) :
    cubicNorm μ (g⁻¹ • z + ν ^ 2 • perpPart μ Y (W + Q + a • LY)) ≤ (A + 4 * (B + D * C)) * g := by
  let U := z + ((ν ^ 2 * g : ℝ) : ℂ) • perpPart μ Y W
  let V := perpPart μ Y Q
  let Z := perpPart μ Y LY
  let c : ℂ := ((ν ^ 2 : ℝ) : ℂ)
  let d : ℂ := ((g⁻¹ : ℝ) : ℂ)
  have hUm := hz.add ((cubic_sector_perp_memLp hW hY).const_smul ((ν ^ 2 * g : ℝ) : ℂ))
  have hVm := cubic_sector_perp_memLp hQ hY
  have hZm := cubic_sector_perp_memLp hLY hY
  have hEq : g⁻¹ • z + ν ^ 2 • perpPart μ Y (W + Q + a • LY) = d • U + c • V + (c * a) • Z := by
    rw [perp_add hY (hW.add hQ) (hLY.const_smul a), perp_add hY hW hQ, perp_scale]
    funext φ
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, U, V, Z, c, d, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_inv]
    field_simp [Complex.ofReal_ne_zero.mpr hg.ne']
    ring
  rw [hEq]
  refine (cubic_norm_add ((hUm.const_smul d).add (hVm.const_smul c)) (hZm.const_smul (c * a))).trans ?_
  refine (add_le_add (cubic_norm_add (hUm.const_smul d) (hVm.const_smul c)) le_rfl).trans ?_
  rw [cubic_norm_smul hUm, cubic_norm_smul hVm, cubic_norm_smul hZm]
  have hd : ‖d‖ = g⁻¹ := by rw [show d = ((g⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hc : ‖c‖ = ν ^ 2 := by rw [show c = ((ν ^ 2 : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  rw [hd, norm_mul, hc]
  have hνpos : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
  have hνsq : ν ^ 2 ≤ 4 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hν.2) (show 0 ≤ ν + 2 by positivity)]
  have hp := mul_le_mul_of_nonneg_left hSource (inv_nonneg.mpr hg.le)
  have hq := mul_le_mul hνsq hScore (show 0 ≤ cubicNorm μ V from Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
  have hw := mul_le_mul (mul_le_mul hνsq ha (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4))
    hForce (show 0 ≤ cubicNorm μ Z from Real.sqrt_nonneg _) (by positivity)
  have hp' : g⁻¹ * (A * g ^ 2) = A * g := by field_simp [hg.ne']
  have ht := mul_le_mul_of_nonneg_left (mul_nonneg hg.le (sub_nonneg.mpr hg₁))
    (show 0 ≤ 4 * D * C by positivity)
  rw [hp'] at hp
  nlinarith only [hp, hq, hw, ht]

end Phi44.Proofs
