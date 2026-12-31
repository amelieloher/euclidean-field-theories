module

public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S7b.HsBl.Range
import Phi44.Proofs.S7b.HsBl.Energy
import Phi44.Proofs.S7b.HsBl.ExpGradient
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import Mathlib.Probability.Moments.Variance

/-! Brascamp–Lieb for the C² potentials at paper line 1273.
The scalar generator's dense range and the integrated Bochner inequality give
the variance bound directly on this regularity class. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open scoped ContDiff Topology

namespace Phi44.Proofs

open HsBl

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem hessianVector_measurable {W F : (X → ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hW : ContDiff ℝ 2 W) (hH : HessianGE c W) {h : (X → ℝ) → X → ℝ}
    (he : ∀ z i, ∑ j, sitePartial i (sitePartial j W) z * h z j = sitePartial i F z) :
    ∀ i, Measurable (fun z => h z i) := by
  let A (z : X → ℝ) : Matrix X X ℝ := fun i j => sitePartial i (sitePartial j W) z
  have hA (i j : X) : Continuous fun z => A z i j :=
    (partial_contDiff (partial_contDiff hW (m := 1) (by norm_num) j)
      (m := 0) (by norm_num) i).continuous
  have hAc : Continuous A := continuous_pi fun i => continuous_pi fun j => hA i j
  have hu (z : X → ℝ) : IsUnit (A z).det := by
    refine (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp ?_)
    intro v w hvw
    have hz : (A z).mulVec (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    have hp := hH z (v - w)
    have hzero : (∑ i, ∑ j, (v - w) i * A z i j * (v - w) j) = 0 := by
      simp only [mul_assoc, ← Finset.mul_sum]
      change ∑ i, (v - w) i * (A z).mulVec (v - w) i = 0
      simp [hz]
    change c * (∑ i, (v - w) i ^ 2) ≤ ∑ i, ∑ j, (v - w) i * A z i j * (v - w) j at hp
    rw [hzero] at hp
    funext i
    have hh := (Finset.single_le_sum (f := fun j => (v - w) j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (nonpos_of_mul_nonpos_right hp hc)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _)))
  have heq (z : X → ℝ) : h z = (A z)⁻¹.mulVec (fun i => sitePartial i F z) := by
    have hz : (A z).mulVec (h z) = fun i => sitePartial i F z := funext (he z)
    rw [← hz, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hu z), Matrix.one_mulVec]
  intro i
  simp_rw [heq, Matrix.mulVec, dotProduct, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply,
    smul_eq_mul, Matrix.adjugate_apply]
  refine Finset.measurable_sum _ fun j _ => ?_
  refine (hAc.matrix_det.measurable.inv.mul
    ((Continuous.matrix_det (A := fun z => (A z).updateRow j (Pi.single i 1))
      (continuous_pi fun l => continuous_pi fun m => ?_)).measurable)).mul
      (partial_measurable F j)
  by_cases hj : l = j
  · subst l
    simpa [Matrix.updateRow_apply] using (continuous_const : Continuous fun _ : X → ℝ => (Pi.single i 1 : X → ℝ) m)
  · simpa [Matrix.updateRow_apply, hj] using hA l m

private theorem gradientHessian_pair_integrable {W F : (X → ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hW : ContDiff ℝ 2 W) (hH : HessianGE c W) {h : (X → ℝ) → X → ℝ}
    (he : ∀ z i, ∑ j, sitePartial i (sitePartial j W) z * h z j = sitePartial i F z)
    (hF : ∀ i, MemLp (sitePartial i F) 2 (gibbsLaw W)) :
    Integrable (fun z => ∑ i, sitePartial i F z * h z i) (gibbsLaw W) := by
  have hmeas := hessianVector_measurable hc hW hH he
  refine ((integrable_finsetSum Finset.univ fun i _ =>
    (memLp_two_iff_integrable_sq (hF i).aestronglyMeasurable).mp (hF i)).const_mul c⁻¹).mono'
    ((Finset.measurable_sum _ fun i _ => (partial_measurable F i).mul (hmeas i)).aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  have hp := hH z (h z)
  simp only [mul_assoc, ← Finset.mul_sum, he, mul_comm (h z _) (sitePartial _ F z)] at hp
  rw [Real.norm_of_nonneg ((mul_nonneg hc.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hp)]
  have hs : ∑ i, 2 * (sitePartial i F z * h z i) ≤
      ∑ i, (c * h z i ^ 2 + c⁻¹ * sitePartial i F z ^ 2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_of_mul_le_mul_right ?_ hc
    have hi := sq_nonneg (c * h z i - sitePartial i F z)
    have hc' : c⁻¹ * sitePartial i F z ^ 2 * c = sitePartial i F z ^ 2 := by
      rw [mul_comm _ c, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    rw [add_mul, hc']
    nlinarith only [hi]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  linarith only [hs, hp]

private theorem hessian_legendre {W F : (X → ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hW : ContDiff ℝ 2 W) (hH : HessianGE c W) {h : (X → ℝ) → X → ℝ}
    (he : ∀ z i, ∑ j, sitePartial i (sitePartial j W) z * h z j = sitePartial i F z)
    (z v : X → ℝ) :
    2 * (∑ i, sitePartial i F z * v i) - hessianEnergy W z v ≤
      ∑ i, sitePartial i F z * h z i := by
  let A : X → X → ℝ := fun i j => sitePartial i (sitePartial j W) z
  have hsym (i j : X) : A i j = A j i := congrFun (partial_comm hW i j) z
  have hp := (mul_nonneg hc.le (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    sq_nonneg ((v - h z) i))).trans (hH z (v - h z))
  change 0 ≤ ∑ i, ∑ j, (v i - h z i) * A i j * (v j - h z j) at hp
  have hrowSum (i : X) : ∑ j, A i j * h z j = sitePartial i F z := he z i
  have hcross : ∑ i, ∑ j, h z i * A i j * v j = ∑ i, sitePartial i F z * v i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hsym _ i, mul_comm (h z _) (A i _), ← Finset.sum_mul, hrowSum]
  have hrow (u : X → ℝ) : ∑ i, ∑ j, u i * A i j * h z j = ∑ i, sitePartial i F z * u i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hrowSum i, mul_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib] at hp
  rw [hcross, hrow v, hrow (h z)] at hp
  change 2 * (∑ i, sitePartial i F z * v i) - (∑ i, ∑ j, v i * A i j * v j) ≤ _
  linarith only [hp]

private theorem variance_brascampLieb {W F : (X → ℝ) → ℝ} {c : ℝ} (hc : 0 < c)
    (hD : HasGibbsDensity W) (hW : ContDiff ℝ 2 W) (hH : HessianGE c W) (hF : HasExpGradient F)
    (hF₂ : MemLp F 2 (gibbsLaw W)) (hFp : ∀ i, MemLp (sitePartial i F) 2 (gibbsLaw W))
    {h : (X → ℝ) → X → ℝ}
    (he : ∀ z i, ∑ j, sitePartial i (sitePartial j W) z * h z j = sitePartial i F z)
    (hInt : Integrable (fun z => ∑ i, sitePartial i F z * h z i) (gibbsLaw W)) :
    variance F (gibbsLaw W) ≤ ∫ z, ∑ i, sitePartial i F z * h z i ∂gibbsLaw W := by
  let μ := gibbsLaw W
  let := hD.isProbabilityMeasure
  let m := ∫ z, F z ∂μ
  let G := fun z => F z - m
  have hG : MemLp G 2 μ := hF₂.sub (memLp_const m)
  have hg (i : X) : sitePartial i G = sitePartial i F := by
    funext z
    simp only [sitePartial, G, fderiv_sub_const]
  have hmean : ∫ z, G z ∂μ = 0 := by
    rw [integral_sub (hF₂.integrable (by norm_num)) (integrable_const m),
      integral_const, probReal_univ, one_smul, sub_self]
  obtain ⟨q, hq, hqc, hlim⟩ := scalarRange_approximation hD hW hG hmean
  let L (n : ℕ) := (scalar_memLp hW (hq n) (hqc n)).toLp (scalarOperator W (q n))
  let a := hG.toLp G
  change Tendsto L atTop (𝓝 a) at hlim
  have hl : Tendsto (fun n => 2 * inner ℝ a (L n) - inner ℝ (L n) (L n)) atTop
      (𝓝 (inner ℝ a a)) := by
    have ht := ((tendsto_const_nhds (x := a)).inner (𝕜 := ℝ) hlim).const_mul 2
    simpa only [two_mul, add_sub_cancel_right] using ht.sub (hlim.inner (𝕜 := ℝ) hlim)
  rw [variance_eq_integral hF₂.aemeasurable]
  change (∫ z, G z ^ 2 ∂μ) ≤ _
  rw [show (∫ z, G z ^ 2 ∂μ) = inner ℝ a a from by
    rw [l2_inner_eq_integral hG.coeFn_toLp hG.coeFn_toLp]; simp only [pow_two]]
  · refine le_of_tendsto' hl fun n => ?_
    have hL := scalar_memLp hW (hq n) (hqc n)
    have hIBP := scalar_integral (f := G) (hW.of_le (by norm_num))
      (hF.differentiable.sub (differentiable_const m)) (hq n) (hqc n) hG (by
        intro i
        rw [hg]
        exact expGradient_locallyBounded hF i)
    simp_rw [hg] at hIBP
    have ht (i : X) : Integrable (fun z => sitePartial i F z * sitePartial i (q n) z) μ :=
      (hFp i).integrable_mul (partial_memLp (hq n) (hqc n) i)
    have hInt' := hessianEnergy_integrable hW (hq n) (hqc n)
    have hmono := integral_mono (((integrable_finsetSum _ fun i _ => ht i).const_mul 2).sub hInt')
      hInt (fun z => hessian_legendre hc hW hH he z (fun i => sitePartial i (q n) z))
    simp only [Pi.sub_apply] at hmono
    rw [integral_sub ((integrable_finsetSum _ fun i _ => ht i).const_mul 2) hInt',
      integral_const_mul, integral_finsetSum _ (fun i _ => ht i), ← hIBP] at hmono
    change 2 * inner ℝ a (L n) - inner ℝ (L n) (L n) ≤ _
    rw [l2_inner_eq_integral hG.coeFn_toLp hL.coeFn_toLp,
      l2_inner_eq_integral hL.coeFn_toLp hL.coeFn_toLp, ← integral_congr_ae (ae_of_all _ fun z =>
        pow_two (scalarOperator W (q n) z))]
    exact (sub_le_sub_left (hessianEnergy_le_scalar_sq hW (hq n) (hqc n)) _).trans hmono

public theorem brascampLieb_of (_h1 : Phi44.HelfferSjostrand.Covariance.Stmt)
    (_h2 : Phi44.HSInverse.ExistsUnique.Stmt) (h3 : Phi44.GibbsLaw.ExpMoments.Stmt) :
    Phi44.BrascampLieb.Stmt := by
  intro X _ _ W c hc hW hH
  obtain ⟨hD, hP, hM⟩ := h3 X W c hc hW hH
  refine ⟨hD, fun F hF h he => ?_⟩
  obtain ⟨hF₂, hFp⟩ := expGradient_memLp hM hF
  have hInt := gradientHessian_pair_integrable hc hW hH he hFp
  exact ⟨hF₂, hInt, variance_brascampLieb hc hD hW hH hF hF₂ hFp he hInt⟩

end Phi44.Proofs
