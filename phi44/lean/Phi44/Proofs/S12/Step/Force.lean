module

public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S1314.Cubic.SourceErrorNorm
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S8b.Exports.ProjectionBounds

/-! The projected-force bound from (S4) used in (I), line 4395. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.S12Step

private theorem memLp_of_projection {N : ℕ} {μ : Measure (TorusField N)}
    {Y F : TorusField N → ℂ} (hY : MemLp Y 2 μ) (hF : AEStronglyMeasurable F μ)
    (h : sqNorm μ (perpPart μ Y F) < ∞) : MemLp F 2 μ := by
  let c := l2Inner μ Y F / ((sqNorm μ Y).toReal : ℂ)
  have he : F = perpPart μ Y F + c • Y := by
    funext φ
    simp only [perpPart, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c, sub_add_cancel]
  have hp : AEStronglyMeasurable (perpPart μ Y F) μ :=
    hF.sub (hY.aestronglyMeasurable.const_smul c)
  have hm : MemLp (perpPart μ Y F) 2 μ := by
    change eLpNorm (perpPart μ Y F) 2 μ < ∞
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hp]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) h.ne
  exact he.symm ▸ hm.add (hY.const_smul c)

theorem projected_force_from_exports {N : ℕ} {μ : Measure (TorusField N)}
    {Y LY W : TorusField N → ℂ} (hY : MemLp Y 2 μ)
    (hLY : AEStronglyMeasurable LY μ) (hW : AEStronglyMeasurable W μ)
    {ν g C : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hC : 0 ≤ C)
    (hWick : sqNorm μ (perpPart μ Y W) ≤ ENNReal.ofReal (C ^ 2))
    (hMix : sqNorm μ (perpPart μ Y (LY + ((ν ^ 2 * g : ℝ) : ℂ) • W)) ≤
      ENNReal.ofReal ((C * g ^ 2) ^ 2)) :
    MemLp LY 2 μ ∧ Real.sqrt (sqNorm μ (perpPart μ Y LY)).toReal ≤ 5 * C * g := by
  let a : ℂ := (ν ^ 2 * g : ℝ)
  have hw := memLp_of_projection hY hW (hWick.trans_lt ENNReal.ofReal_lt_top)
  have hmix : MemLp (LY + a • W) 2 μ := memLp_of_projection hY
    (hLY.add (hW.const_smul a)) (hMix.trans_lt ENNReal.ofReal_lt_top)
  have hly : MemLp LY 2 μ := by
    simpa only [add_sub_cancel_right] using hmix.sub (hw.const_smul a)
  exact ⟨hly, cubic_projected_force_norm hY hly hw hν hg hg₁ hC hWick hMix⟩

end Phi44.Proofs.S12Step
