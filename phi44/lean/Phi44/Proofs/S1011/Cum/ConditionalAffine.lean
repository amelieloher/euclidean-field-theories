module

public import Phi44.Proofs.S1011.Cum.AffineCumulant
public import Phi44.Defs.S1011.Chains
import Phi44.Proofs.S7b.Ord5.Geometry
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S12.OneLink.Lp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# Interpolation of conditional means and covariances

The path identities for the two terms in the forcing at paper lines 3718–3722.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix ContDiff

namespace Phi44.Proofs.Cum

variable {b N : ℕ} [NeZero b] [NeZero N]
variable {W G : TorusField (b * N) → ℝ}

/-- The Gibbs moments are jointly measurable in the interpolation
parameter and the observed field. -/
theorem affine_conditional_cumulant_measurable {l : ℕ}
    (hW : Measurable W) (hG : Measurable G)
    (F : Fin l → TorusField (b * N) → ℝ) (hF : ∀ j, Measurable (F j)) :
    Measurable (fun p : ℝ × TorusField N => jointCumulant
      (conditionalLaw b (fun x => W x + p.1 * G x) p.2) F) := by
  let V (p : (ℝ × TorusField N) × TorusField (b * N)) :=
    conditionalPotential b (fun x => W x + p.1.1 * G x) p.1.2 p.2
  have hm : Measurable V := by
    unfold V conditionalPotential Matrix.mulVec dotProduct
    exact ((hW.comp measurable_snd).add
      ((measurable_fst.comp measurable_fst).mul (hG.comp measurable_snd))).add (measurable_const.mul
        (Finset.measurable_sum _ fun y _ =>
          ((Finset.measurable_sum _ fun j _ => measurable_const.mul
            ((measurable_pi_apply j).comp measurable_snd)).sub
            ((measurable_pi_apply y).comp (measurable_snd.comp measurable_fst))).pow_const _))
  have hi (A : TorusField (b * N) → ℝ) (hA : Measurable A) :
      Measurable (fun p : ℝ × TorusField N =>
        ∫ x, A x ∂conditionalLaw b (fun x => W x + p.1 * G x) p.2) := by
    have hg : Measurable (fun p : (ℝ × TorusField N) × TorusField (b * N) =>
        Real.exp (-V p) * A p.2) := hm.neg.exp.mul (hA.comp measurable_snd)
    have hden := hm.neg.exp.stronglyMeasurable.integral_prod_right' (ν := volume)
    have hnum := hg.stronglyMeasurable.integral_prod_right' (ν := volume)
    have he (p : ℝ × TorusField N) :
        (∫ x, A x ∂conditionalLaw b (fun x => W x + p.1 * G x) p.2) =
          (∫ x, Real.exp (-V (p,x)) * A x) / ∫ x, Real.exp (-V (p,x)) := by
      rw [conditionalLaw, gibbsLaw, integral_tilted]
      simp_rw [smul_eq_mul, div_mul_eq_mul_div, integral_div]
      rfl
    rw [funext he]
    exact hnum.measurable.div hden.measurable
  unfold jointCumulant
  exact Finset.measurable_sum _ fun π _ => measurable_const.mul
    (Finset.measurable_prod _ fun Q _ => hi _ (Finset.measurable_prod _ fun j _ => hF j))

private theorem affine_posterior_law (hW : ContDiff ℝ ∞ W) (hG : ContDiff ℝ ∞ G)
    {c : ℝ} (hc : 0 < c) (z : TorusField N)
    (hco : ∀ s ∈ Icc (0 : ℝ) 1, HessianGE c (conditionalPotential b (fun x => W x + s * G x) z)) :
    ∀ s ∈ Icc (0 : ℝ) 1, HasGibbsDensity (fun x => conditionalPotential b W z x + s * G x) ∧
      ∀ a : ℝ, Integrable (fun x => Real.exp (a * ‖x‖))
        (gibbsLaw fun x => conditionalPotential b W z x + s * G x) := by
  intro s hs
  have he : conditionalPotential b (fun x => W x + s * G x) z =
      fun x => conditionalPotential b W z x + s * G x := by
    funext x
    simp only [conditionalPotential]
    ring
  have hV : ContDiff ℝ ∞ (fun x => W x + s * G x) := hW.add (contDiff_const.mul hG)
  obtain ⟨hd, _, hexp⟩ := Phi44.Proofs.gibbsLawExpMoments _ _ c hc
    ((Phi44.Proofs.ordFive_potential_hessian hV z).1.of_le (by simp)) (hco s hs)
  rw [← he]
  exact ⟨hd, hexp⟩

/-- The conditional cumulant is continuous up to the endpoints of
a uniformly coercive affine interpolation. -/
theorem affine_conditional_cumulant_continuousOn (hW : ContDiff ℝ ∞ W) (hGs : ContDiff ℝ ∞ G)
    (hG : HasExpGrowth G) {c : ℝ} (hc : 0 < c) (z : TorusField N)
    (hco : ∀ s ∈ Icc (0 : ℝ) 1, HessianGE c (conditionalPotential b (fun x => W x + s * G x) z))
    {l : ℕ} (hl : 1 ≤ l) (F : Fin l → TorusField (b * N) → ℝ) (hF : ∀ j, HasExpGrowth (F j)) :
    ContinuousOn (fun s => jointCumulant (conditionalLaw b (fun x => W x + s * G x) z) F) (Icc 0 1) := by
  have he (s : ℝ) : conditionalPotential b (fun x => W x + s * G x) z =
      fun x => conditionalPotential b W z x + s * G x := by
    funext x
    simp only [conditionalPotential]
    ring
  simp_rw [conditionalLaw, he]
  exact fun s hs => (affine_cumulant_derivative (Phi44.Proofs.ordFive_potential_hessian hW z).1.continuous hG
    (affine_posterior_law hW hGs hc z hco) hl F hF hs).continuousWithinAt

/-- A conditional cumulant along an affine path is the parameter
integral of its derivative, including the two endpoints. -/
theorem affine_conditional_cumulant_difference (hW : ContDiff ℝ ∞ W) (hGs : ContDiff ℝ ∞ G)
    (hG : HasExpGrowth G) {c : ℝ} (hc : 0 < c) (z : TorusField N)
    (hco : ∀ s ∈ Icc (0 : ℝ) 1, HessianGE c (conditionalPotential b (fun x => W x + s * G x) z))
    {l : ℕ} (hl : 1 ≤ l) (F : Fin l → TorusField (b * N) → ℝ) (hF : ∀ j, HasExpGrowth (F j)) :
    jointCumulant (conditionalLaw b (fun x => W x + 1 * G x) z) F -
      jointCumulant (conditionalLaw b (fun x => W x + 0 * G x) z) F =
      ∫ s in (0 : ℝ)..1, -jointCumulant (conditionalLaw b (fun x => W x + s * G x) z) (Fin.cons G F) := by
  have he (s : ℝ) : conditionalPotential b (fun x => W x + s * G x) z =
      fun x => conditionalPotential b W z x + s * G x := by
    funext x
    simp only [conditionalPotential]
    ring
  simp_rw [conditionalLaw, he]
  exact affine_cumulant_difference (Phi44.Proofs.ordFive_potential_hessian hW z).1.continuous hG
    (affine_posterior_law hW hGs hc z hco) hl F hF

end Phi44.Proofs.Cum
