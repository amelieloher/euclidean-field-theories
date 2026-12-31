module

public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
public import Phi44.Proofs.S8b.Shoot.EntryCoords
import Phi44.Proofs.S8b.Shoot.EntryBounds
import Phi44.Proofs.S8b.Shoot.GaussianMoments
import Phi44.Proofs.S8b.Shoot.SiteAsymptotic
import Phi44.Proofs.S8b.Shoot.SiteJets
import Phi44.Proofs.Foundations.Fnd.Cumul.Family
import Mathlib.Probability.Moments.IntegrableExpMul

/-! The second-order error in the first-observation average of (e.site),
used in paper lines 2389–2391. -/

namespace Phi44.Proofs

open MeasureTheory ProbabilityTheory

private theorem tangent_site_second_moment {b N : ℕ} [NeZero b] [NeZero N] {t : ℝ}
    (hC : (refCov b 0 N 1 t).PosDef) :
    Integrable (fun φ => (φ 0) ^ 2) (refLaw b 0 N 1 t) ∧
    (∫ φ, (φ 0) ^ 2 ∂refLaw b 0 N 1 t) = refCov b 0 N 1 t 0 0 := by
  let V := (refCov b 0 N 1 t) 0 0
  have hv : 0 ≤ V := (hC.diag_pos (i := 0)).le
  have hmap := shooting_refLaw_coordinate b N 0 hC 0
  have hf : Measurable (fun φ : TorusField N => φ 0) := continuous_apply 0 |>.measurable
  have hi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 V.toNNReal) :=
    integrable_pow_of_mem_interior_integrableExpSet (by simp) 2
  constructor
  · rw [← hmap] at hi
    exact hi.comp_measurable hf
  · rw [← integral_map hf.aemeasurable (f := fun x : ℝ => x ^ 2) (by fun_prop), hmap]
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, Real.coe_toNNReal _ hv] using
      (shooting_gaussian_moments 0 V.toNNReal).1

/-- Average the Taylor expansion of the one-site Hessian and retain its
variance term. The error and the quadratic polynomial are integrable. -/
public theorem tangent_site_average (hs : FirstObservationPosterior.site.Stmt) :
    ∃ C ≥ 0, ∀ (b N : ℕ) [NeZero b] [NeZero N] (mass g t : ℝ),
      -1 ≤ mass → 0 < g → g ≤ 1 → t ∈ Set.Ioc 0 1 →
      1 ≤ t * (N : ℝ) ^ 2 → (refCov b 0 N 1 t).PosDef →
      let v := (1 + mass / 64)⁻¹
      |shootEntryAvg b N t g 2 mass - v * mass -
        3 * g * (v ^ 4 * refCov b 0 N 1 t 0 0 + v ^ 3 / 64)| ≤ C * g ^ 2 := by
  obtain ⟨D, hD, hpoint⟩ :=
    shooting_site_field_expansions hs jointCumulantHasDerivWithinAtFamily
  obtain ⟨B, hB, hmoment⟩ := shooting_entry_ref_eighth
  refine ⟨D * B, mul_nonneg hD hB, ?_⟩
  intro b N _ _ mass g t hm hg hg₁ ht hsize hC v
  have : IsProbabilityMeasure (refLaw b 0 N 1 t) := by
    unfold refLaw
    exact (Measure.isProbabilityMeasure_map_iff
      (PiLp.continuous_ofLp 2 _).measurable.aemeasurable).2 inferInstance
  let F (φ : TorusField N) := iteratedDeriv 2 (singleSitePotential mass g) (φ 0)
  let P (φ : TorusField N) := v * mass + 3 * g * (v ^ 4 * (φ 0) ^ 2 + v ^ 3 / 64)
  have hν : (1 : ℝ) ∈ Set.Icc (1 / 2) 2 := by constructor <;> norm_num
  obtain ⟨hI, hM⟩ := hmoment b N 1 t hν ht hsize hC 0
  obtain ⟨hsq, hvar⟩ := tangent_site_second_moment hC
  have hP : Integrable P (refLaw b 0 N 1 t) :=
    (integrable_const _).add (((hsq.const_mul _).add (integrable_const _)).const_mul _)
  have hF : Measurable F :=
    (((shooting_site_jets hm hg.le).1.continuous_iteratedDeriv 2 (by simp)).comp
      (continuous_apply 0)).measurable
  have he (φ : TorusField N) : |F φ - P φ - 0| ≤ (D * g ^ 2) * (1 + (φ 0) ^ 8) := by
    have hh := (hpoint hm hg hg₁ (u := φ 0)).1
    rw [sub_zero, show F φ - P φ =
      F φ - v * mass - 3 * g * (v ^ 4 * (φ 0) ^ 2 + v ^ 3 / 64) by dsimp [P]; ring]
    exact hh
  obtain ⟨hIerr, herr⟩ := shooting_entry_average_error
    (D := D * g ^ 2) (a := 0) (by positivity)
    (hF.sub (by unfold P; fun_prop)) hI hM he
  have hIF : Integrable F (refLaw b 0 N 1 t) := by
    have hh := hIerr.add hP
    simpa only [Pi.add_def, sub_add_cancel] using hh
  have hEP : (∫ φ, P φ ∂refLaw b 0 N 1 t) = v * mass + 3 * g * (v ^ 4 * refCov b 0 N 1 t 0 0 + v ^ 3 / 64) := by
    let Y (φ : TorusField N) := v ^ 4 * (φ 0) ^ 2 + v ^ 3 / 64
    have hY : Integrable Y (refLaw b 0 N 1 t) :=
      (hsq.const_mul _).add (integrable_const _)
    change (∫ φ, v * mass + (3 * g) * Y φ ∂refLaw b 0 N 1 t) = _
    rw [integral_add (integrable_const _) (hY.const_mul (3 * g)), integral_const,
      probReal_univ, one_smul]
    have hEY : (∫ φ, Y φ ∂refLaw b 0 N 1 t) =
        v ^ 4 * refCov b 0 N 1 t 0 0 + v ^ 3 / 64 := by
      unfold Y
      rw [integral_add (hsq.const_mul (v ^ 4)) (integrable_const (v ^ 3 / 64)),
        integral_const_mul, hvar, integral_const, probReal_univ, one_smul]
    rw [integral_const_mul, hEY]
  simp only [Pi.sub_apply] at herr
  rw [integral_sub hIF hP, hEP, sub_zero, sub_add_eq_sub_sub] at herr
  exact herr.trans_eq (by ring)

end Phi44.Proofs
