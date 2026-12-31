module

public import SigmaModel.Defs.Mob.Residual
public import SigmaModel.Proofs.Cost.TraceLow.Norms
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Restoring the original profile from its fine means in L5549–L5551. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobTrialProjectedProof

theorem restore_sq {a b T E D ε : ℝ} (ha : 0 ≤ a)
    (hE : 0 ≤ E) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hab : a ≤ b + D) (hbT : b ^ 2 ≤ T + E) :
    a ^ 2 ≤ T + ε * T + 2 * E + (1 + ε⁻¹) * D ^ 2 := by
  have h := pow_le_pow_left₀ ha hab 2
  have hcross : 2*b*D ≤ ε*b^2 + ε⁻¹*D^2 := by
    apply (le_of_mul_le_mul_left _ hε)
    calc
      ε * (2*b*D) ≤ (ε*b)^2 + D^2 := by nlinarith [sq_nonneg (ε*b-D)]
      _ = ε * (ε*b^2 + ε⁻¹*D^2) := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left hbT hε.le,
    mul_le_mul_of_nonneg_right hε₁ hE]

/-- A square-error envelope follows from a square bound for the approximating
field and a norm bound for the difference, taken at twice the moment order. -/
theorem restore_envelope {R n : ℕ} [NeZero R] (hn : 0 < n)
    (β : ℝ) (Q : Finset (Site R R)) {p ε C D T : ℝ}
    (hp : 1 ≤ p) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hT : 0 ≤ T) (V W S : Config (Site R R) n → ℝ)
    (hS : ∀ η, S η ≤ T) (hV : ∀ η, 0 ≤ V η)
    (hFine : MobExteriorBound (n := n) β Q p (C*ε) fun η E => W η ^ 2 ≤ S η + E)
    (hDiff : MobExteriorBound (n := n) β Q (2*p) (D*ε) fun η E => V η ≤ W η + E) :
    MobExteriorBound (n := n) β Q p ((T+2*C+2*D^2)*ε)
      (fun η E => V η ^ 2 ≤ S η + E) := by
  obtain ⟨G, hGm, hGext, hGnorm, hGa⟩ := hFine
  obtain ⟨F, hFm, hFext, hFnorm, hFa⟩ := hDiff
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn β R R
  let E (η : Config (Site R R) n) := ε*T + 2*G η + (1+ε⁻¹)*F η^2
  have hF2 : eLpNorm (fun η => F η^2) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((D*ε)^2) := by
    have he : (fun η => F η^2) = fun η => ‖F η‖ ^ (2 : ℝ) := by
      funext η
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [he, eLpNorm_norm_rpow F hFm.aestronglyMeasurable (by norm_num),
      ← ENNReal.ofReal_mul (zero_le_one.trans hp), mul_comm p, ENNReal.rpow_two]
    exact (pow_le_pow_left' hFnorm 2).trans_eq (ENNReal.ofReal_pow (by positivity : 0 ≤ D*ε) 2).symm
  have hN : eLpNorm E (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((T+2*C+2*D^2)*ε) := by
    change eLpNorm ((fun _ => ε*T) + (2 : ℝ) • G +
      (1+ε⁻¹) • (fun η => F η^2)) _ _ ≤ _
    refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
    refine (add_le_add (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)) le_rfl).trans ?_
    rw [eLpNorm_const _ (by positivity) (IsProbabilityMeasure.ne_zero μ),
      measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_of_nonneg (by positivity),
      eLpNorm_const_smul, eLpNorm_const_smul, Real.enorm_of_nonneg (by norm_num),
      Real.enorm_of_nonneg (by positivity)]
    refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hGnorm (by positivity)))
      (mul_le_mul_of_nonneg_left hF2 (by positivity))).trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ)), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he : (1+ε⁻¹)*(D*ε)^2 = D^2 * (ε^2 + ε) := by field_simp
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hε₁ hε.le) (sq_nonneg D)]
  refine ⟨E, by dsimp [E]; fun_prop, ?_, hN, ?_⟩
  · intro η η' he
    simp only [E, hGext η η' he, hFext η η' he]
  · filter_upwards [hGa,hFa] with η hg hf
    refine ⟨by have := hg.1; dsimp [E]; positivity, ?_⟩
    have hh := restore_sq (hV η) hg.1 hε hε₁ hf.2 hg.2
    have ht := mul_le_mul_of_nonneg_left (hS η) hε.le
    dsimp [E]
    linarith

end SigmaModel.MobTrialProjectedProof
