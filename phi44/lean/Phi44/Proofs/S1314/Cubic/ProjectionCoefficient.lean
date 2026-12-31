module

public import Phi44.Proofs.S1314.Cubic.SectorResolvent
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Projection coefficient of the reference observable

Testing the wave's weak generator against the reference observable
gives the coefficient identity in line 4808. The projected force
and projected observable then enter through their L² norms.
-/

open Matrix MeasureTheory Finset
open scoped Matrix ENNReal ComplexConjugate

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]
variable {μ : Measure (TorusField N)}

@[expose] public noncomputable def cubicProjCoeff (μ : Measure (TorusField N))
    (Y F : TorusField N → ℂ) : ℂ :=
  l2Inner μ Y F / ((sqNorm μ Y).toReal : ℂ)

omit [NeZero N] in
/-- Orthogonality of the pointwise projection in the genuine L²
pairing. -/
public theorem cubic_perp_orthogonal {F Y : TorusField N → ℂ}
    (hF : MemLp F 2 μ) (hY : MemLp Y 2 μ) (hpos : 0 < (sqNorm μ Y).toReal) :
    l2Inner μ Y (perpPart μ Y F) = 0 := by
  let a := cubicProjCoeff μ Y F
  change l2Inner μ Y (F - a • Y) = 0
  rw [cubic_sector_scalar_sub hY hF (hY.const_smul a), cubic_sector_scalar_scale, cubic_sector_scalar_self hY]
  dsimp [a, cubicProjCoeff]
  rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne'), sub_self]

/-- The coefficient of the component parallel to the wave has the
weak-generator identity from line 4808. -/
public theorem cubic_projection_coefficient {F Y LY : TorusField N → ℂ}
    {G V : TorusField N → TorusSite N → ℂ}
    (hF : IsWeakGrad μ F G) (hY : IsWeakGenerator μ Y V LY) (hpos : 0 < (sqNorm μ Y).toReal)
    (hV : l2InnerField μ V V = 1) :
    cubicProjCoeff μ Y F = conj (l2InnerField μ G V) +
      l2Inner μ (perpPart μ Y LY) (perpPart μ Y F) := by
  let a := cubicProjCoeff μ Y F
  have he := hY.2.2 F G hF
  have hYY := hY.2.2 Y V hY.1
  rw [hV] at hYY
  have hy : l2Inner μ Y LY = -1 := by simpa only [neg_neg] using (congrArg Neg.neg hYY).symm
  have hLY : l2Inner μ LY Y = -1 := by rw [cubic_sector_scalar_symm LY Y, hy, map_neg, map_one]
  have hFpart : l2Inner μ LY (perpPart μ Y F) = l2Inner μ LY F + a := by
    change l2Inner μ LY (F - a • Y) = _
    rw [cubic_sector_scalar_sub hY.2.1 hF.1 (hY.1.1.const_smul a),
      cubic_sector_scalar_scale, hLY, mul_neg_one, sub_neg_eq_add]
  have hPf := cubic_sector_perp_memLp hF.1 hY.1.1
  have he' : l2Inner μ (perpPart μ Y LY) (perpPart μ Y F) =
      l2Inner μ LY (perpPart μ Y F) := by
    rw [cubic_sector_scalar_symm (perpPart μ Y LY) (perpPart μ Y F),
      cubic_sector_scalar_test_perp hPf hY.1.1 hY.2.1 (cubic_perp_orthogonal hF.1 hY.1.1 hpos),
      ← cubic_sector_scalar_symm]
  rw [he', hFpart, he, map_neg, ← cubic_sector_scalar_symm]
  change a = -l2Inner μ LY F + (l2Inner μ LY F + a)
  ring

/-- The projection coefficient is bounded by the mean-gradient
pairing and the norms of the two perpendicular parts. -/
public theorem cubic_projection_coefficient_bound {F Y LY : TorusField N → ℂ}
    {G V : TorusField N → TorusSite N → ℂ}
    (hF : IsWeakGrad μ F G) (hY : IsWeakGenerator μ Y V LY) (hpos : 0 < (sqNorm μ Y).toReal)
    (hV : l2InnerField μ V V = 1) :
    ‖cubicProjCoeff μ Y F‖ ≤ ‖l2InnerField μ G V‖ +
      Real.sqrt (sqNorm μ (perpPart μ Y LY)).toReal * Real.sqrt (sqNorm μ (perpPart μ Y F)).toReal := by
  rw [cubic_projection_coefficient hF hY hpos hV]
  exact (norm_add_le ..).trans (add_le_add (by rw [Complex.norm_conj])
    (cubic_l2Inner_bound (cubic_sector_perp_memLp hY.2.1 hY.1.1) (cubic_sector_perp_memLp hF.1 hY.1.1)))

end Phi44.Proofs
