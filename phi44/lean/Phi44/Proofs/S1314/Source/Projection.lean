module

public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S8b.Exports.ProjectionBounds
import Phi44.Proofs.S12.Testing.Calculus
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S1314.TwoGrad.FieldPairing

/-! Projection off the coarse wave in the remainder telescope,
paper lines 4596–4602. -/

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Phi44.Proofs.Source

open TwoGrad (scalar_pairing_eq scalar_norm_eq sqNormField_ne_top sqNormField_const_mul sqNormField_add_le)

private theorem field_sub_sq_le {ι κ : Type*} [Fintype κ] {μ : Measure (ι → ℝ)}
    (v w : (ι → ℝ) → κ → ℂ) (hv : ∀ i, MemLp (fun x => v x i) 2 μ)
    (hw : ∀ i, MemLp (fun x => w x i) 2 μ) :
    sqNormField μ (fun x i => v x i - w x i) ≤ 2 * sqNormField μ v + 2 * sqNormField μ w := by
  have he : sqNormField μ (fun x i => -w x i) = sqNormField μ w := by
    unfold sqNormField
    simp only [enorm_neg]
  simpa only [← sub_eq_add_neg, he] using
    sqNormField_add_le v (fun x i => -w x i) hv (fun i => (hw i).neg)

/-- The coefficient of the projection is at most the test norm
divided by the wave norm, including the case of zero test. -/
public theorem projection_coefficient_bound {N : ℕ} {μ : Measure (TorusField N)}
    {Y f : TorusField N → ℂ} (hY : MemLp Y 2 μ) (hf : MemLp f 2 μ)
    (hpos : 0 < (sqNorm μ Y).toReal) :
    ‖l2Inner μ Y f / ((sqNorm μ Y).toReal : ℂ)‖ ≤
      Real.sqrt (sqNorm μ f).toReal * (Real.sqrt (sqNorm μ Y).toReal)⁻¹ := by
  let a := Real.sqrt (sqNorm μ Y).toReal
  let b := Real.sqrt (sqNorm μ f).toReal
  have ha : 0 < a := Real.sqrt_pos.mpr hpos
  have he : a ^ 2 = (sqNorm μ Y).toReal := Real.sq_sqrt hpos.le
  have hh := norm_inner_le_norm (𝕜 := ℂ) (hY.toLp Y) (hf.toLp f)
  rw [← scalar_pairing_eq hY hf, ← scalar_norm_eq hY, ← scalar_norm_eq hf] at hh
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, ← he]
  refine (div_le_div_of_nonneg_right hh (sq_nonneg a)).trans_eq ?_
  rw [Real.sqrt_sq ha.le]
  change (a * b) / a ^ 2 = b * a⁻¹
  field_simp

/-- Subtracting the wave projection costs one multiple of the
square-integrable wave gradient. -/
public theorem perpPart_weakGrad_bound {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {f Y : TorusField N → ℂ} {v y : TorusField N → TorusSite N → ℂ}
    (hf : IsWeakGrad μ f v) (hY : IsWeakGrad μ Y y)
    (hpos : 0 < (sqNorm μ Y).toReal) :
    let a := l2Inner μ Y f / ((sqNorm μ Y).toReal : ℂ)
    let vperp φ i := v φ i - a * y φ i
    IsWeakGrad μ (perpPart μ Y f) vperp ∧
      (sqNormField μ vperp).toReal ≤
        2 * (sqNormField μ v).toReal +
          2 * ((Real.sqrt (sqNorm μ f).toReal * (Real.sqrt (sqNorm μ Y).toReal)⁻¹) ^ 2) *
            (sqNormField μ y).toReal := by
  intro a vperp
  have hv := hf.2.1
  have hy := hY.2.1
  have hw (i : TorusSite N) : MemLp (fun φ => a * y φ i) 2 μ := (hy i).const_smul a
  refine ⟨S12Testing.weakGrad_sub_smul hf hY a, ?_⟩
  have hh := field_sub_sq_le v (fun φ i => a * y φ i) hv hw
  have hTwo : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hfin := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top hTwo (sqNormField_ne_top hv),
     ENNReal.mul_ne_top hTwo (sqNormField_ne_top hw)⟩
  have hh' := ENNReal.toReal_mono hfin hh
  rw [sqNormField_const_mul a y hy, ENNReal.toReal_add
    (ENNReal.mul_ne_top hTwo (sqNormField_ne_top hv))
    (ENNReal.mul_ne_top hTwo (ENNReal.mul_ne_top (ENNReal.pow_ne_top enorm_ne_top) (sqNormField_ne_top hy))),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_enorm,
    ENNReal.toReal_ofNat] at hh'
  change (sqNormField μ vperp).toReal ≤ _ at hh'
  refine hh'.trans ?_
  have hCoef := projection_coefficient_bound hY.1 hf.1 hpos
  rw [mul_assoc (2 : ℝ) _ _]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hCoef 2) ENNReal.toReal_nonneg) (by norm_num))

/-- The projection on the perpendicular space can be moved to the
other argument of the pairing. -/
public theorem perpPart_pairing {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {Y f F : TorusField N → ℂ} (hY : MemLp Y 2 μ) (hf : MemLp f 2 μ) (hF : MemLp F 2 μ)
    (hpos : 0 < sqNorm μ Y) :
    l2Inner μ (perpPart μ Y f) F = l2Inner μ (perpPart μ Y f) (perpPart μ Y F) := by
  let c := l2Inner μ Y F / ((sqNorm μ Y).toReal : ℂ)
  have hPf := exports_memLp_perpPart hY hf
  have he : l2Inner μ (perpPart μ Y f) Y = 0 := by
    rw [S12Testing.scalar_symm, exports_perpPart_orthogonal hY hf hpos, map_zero]
  change _ = l2Inner μ (perpPart μ Y f) (F - c • Y)
  rw [S12Testing.scalar_sub hPf hF (hY.const_smul c), S12Testing.scalar_scale, he, mul_zero, sub_zero]

/-- Testing against a vector orthogonal to the wave removes its
projection from the first argument. -/
public theorem pairing_perpPart_of_orthogonal {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {Y f F : TorusField N → ℂ} (hY : MemLp Y 2 μ) (hf : MemLp f 2 μ) (hF : MemLp F 2 μ)
    (hperp : l2Inner μ Y F = 0) :
    l2Inner μ f F = l2Inner μ (perpPart μ Y f) F := by
  let c := l2Inner μ Y f / ((sqNorm μ Y).toReal : ℂ)
  rw [S12Testing.scalar_symm f F, S12Testing.scalar_symm (perpPart μ Y f) F]
  congr 1
  change _ = l2Inner μ F (f - c • Y)
  have hZ : l2Inner μ F Y = 0 := by rw [S12Testing.scalar_symm, hperp, map_zero]
  rw [S12Testing.scalar_sub hF hf (hY.const_smul c), S12Testing.scalar_scale, hZ, mul_zero, sub_zero]

end Phi44.Proofs.Source
