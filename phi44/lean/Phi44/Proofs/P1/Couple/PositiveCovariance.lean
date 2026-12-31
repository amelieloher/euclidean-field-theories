module

public import Phi44.Statements.S1011.OneLink
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Nondegeneracy of the Gibbs covariance

The covariance inverse in Theorem C, paper lines 3285 and 3289.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Phi44.Proofs

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private theorem volume_absolutelyContinuous_gibbsLaw {H : (X → ℝ) → ℝ}
    (hH : Measurable H) (hD : HasGibbsDensity H) :
    (volume : Measure (X → ℝ)) ≪ gibbsLaw H := by
  rw [gibbsLaw, Measure.tilted]
  have h := hH.neg.exp.div_const (∫ x, Real.exp (-H x))
  exact withDensity_absolutelyContinuous' h.ennreal_ofReal.aemeasurable
    (.of_forall fun x => (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) hD.2)).ne')

/-- A Gibbs law with a positive finite normalizer and square-integrable
coordinates has positive definite covariance. -/
public theorem coupling_gibbs_covariance_posDef {H : (X → ℝ) → ℝ}
    (hH : Measurable H) (hD : HasGibbsDensity H)
    (hfield : ∀ i : X, MemLp (fun z => z i) 2 (gibbsLaw H)) :
    (Matrix.of fun i j => cov[fun z : X → ℝ => z i, fun z => z j; gibbsLaw H]).PosDef := by
  have hProb := hD.isProbabilityMeasure
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    rw [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply, Matrix.of_apply, covariance_comm]
  · intro w hw
    let l := fun z : X → ℝ => w ⬝ᵥ z
    have hm (i : X) : MemLp (fun z : X → ℝ => w i * z i) 2 (gibbsLaw H) :=
      (hfield i).const_mul _
    have hl : MemLp l 2 (gibbsLaw H) := by
      change MemLp (fun z : X → ℝ => ∑ i : X, w i * z i) 2 (gibbsLaw H)
      exact memLp_finsetSum Finset.univ (f := fun (i : X) (z : X → ℝ) => w i * z i)
        (fun i _ => hm i)
    have hc : variance l (gibbsLaw H) =
        ∑ i, ∑ j, w i * w j * cov[fun z : X → ℝ => z i, fun z => z j; gibbsLaw H] := by
      rw [← covariance_self hl.aemeasurable]
      unfold l dotProduct
      rw [covariance_fun_sum_fun_sum hm hm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [covariance_const_mul_left, covariance_const_mul_right]
      ring
    have he : w ⬝ᵥ (Matrix.of (fun i j => cov[fun z : X → ℝ => z i, fun z => z j; gibbsLaw H]) *ᵥ w) =
        ∑ i, ∑ j, w i * w j * cov[fun z : X → ℝ => z i, fun z => z j; gibbsLaw H] := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [star_trivial, he, ← hc]
    apply lt_of_le_of_ne (variance_nonneg _ _)
    intro hzero
    have hConst := ae_eq_integral_of_variance_eq_zero hl hzero.symm
    have hVol := (volume_absolutelyContinuous_gibbsLaw hH hD).ae_eq hConst
    have hlcont : Continuous l :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
    have hEq := (hlcont.ae_eq_iff_eq volume continuous_const).1 hVol
    have hMean : (∫ z, l z ∂gibbsLaw H) = 0 := by
      have h := congrFun hEq (0 : X → ℝ)
      simpa only [l, dotProduct_zero] using h.symm
    apply hw
    funext i
    have h := congrFun hEq (Pi.single i (1 : ℝ))
    change l (Pi.single i (1 : ℝ)) = (∫ z, l z ∂gibbsLaw H) at h
    rw [hMean] at h
    simpa only [l, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply] using h

end Phi44.Proofs
