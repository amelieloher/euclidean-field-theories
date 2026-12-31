module

public import Phi44.Statements.Foundations.P1.Gibbs
public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Statements.Foundations.S1011.FreeState
public import Phi44.Statements.S9.GibbsMoments
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Box Gibbs measures and susceptibility

The finite-volume normaliser (paper line 2703) is bounded by a product of
Gaussian integrals. The mass comparison for susceptibility (lines 113–115
and 2748) follows by passing the finite-volume comparison to the limit.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44.Proofs

private theorem gibbsOnsiteLower {g : ℝ} (hg : 0 < g) (lam h t : ℝ) :
    t ^ 2 - ((lam / 2 - 2) ^ 2 / g + h ^ 2 / 4) ≤
      lam / 2 * t ^ 2 + g / 4 * t ^ 4 - h * t := by
  have hquartic : 0 ≤ g / 4 * t ^ 4 + (lam / 2 - 2) * t ^ 2 + (lam / 2 - 2) ^ 2 / g := by
    apply nonneg_of_mul_nonneg_right _ hg
    calc
      g * (g / 4 * t ^ 4 + (lam / 2 - 2) * t ^ 2 + (lam / 2 - 2) ^ 2 / g) =
          (g * t ^ 2 / 2 + (lam / 2 - 2)) ^ 2 := by
            field_simp
            ring
      _ ≥ 0 := sq_nonneg _
  nlinarith only [hquartic, sq_nonneg (t - h / 2)]

private theorem gibbsEnergyLower {g : ℝ} (hg : 0 < g) (lam h : ℝ)
    (U : Finset Site) (η : Field) (ζ : U → ℝ) :
    (∑ i, ζ i ^ 2) - (U.card : ℝ) * ((lam / 2 - 2) ^ 2 / g + h ^ 2 / 4) ≤
      localEnergy g lam h U (glue U ζ η) := by
  classical
  unfold localEnergy
  rw [← Finset.sum_coe_sort U]
  let C := (lam / 2 - 2) ^ 2 / g + h ^ 2 / 4
  have hC : (∑ _ : U, C) = (U.card : ℝ) * C := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  change (∑ i, ζ i ^ 2) - (U.card : ℝ) * C ≤ _
  rw [← hC, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hglue : glue U ζ η i = ζ i := by
    simp only [glue, i.property, dite_true]
  have hgrad : 0 ≤ ∑ k : Fin 4, (latticeGrad k (glue U ζ η) i ^ 2 / 2 +
      if (i : Site) - unitVec k ∈ U then 0
      else latticeGrad k (glue U ζ η) (i - unitVec k) ^ 2 / 2) := by
    refine Finset.sum_nonneg fun k _ => add_nonneg (by positivity) ?_
    split <;> positivity
  rw [hglue]
  dsimp only [C]
  linarith only [hgrad, gibbsOnsiteLower hg lam h (ζ i)]

private theorem gibbsContinuousEnergy (g lam h : ℝ) (U : Finset Site) (η : Field) :
    Continuous (fun ζ : U → ℝ => localEnergy g lam h U (glue U ζ η)) := by
  classical
  have hglue (x : Site) : Continuous (fun ζ : U → ℝ => glue U ζ η x) := by
    unfold glue
    split
    · exact continuous_apply _
    · exact continuous_const
  unfold localEnergy latticeGrad
  refine continuous_finsetSum _ fun x _ => ?_
  refine (((continuous_finsetSum _ fun k _ => ?_).add
    (continuous_const.mul ((hglue x).pow 2))).add
      (continuous_const.mul ((hglue x).pow 4))).sub (continuous_const.mul (hglue x))
  refine (((hglue _).sub (hglue _)).pow 2 |>.div_const _).add ?_
  split
  · exact continuous_const
  · exact (((hglue _).sub (hglue _)).pow 2).div_const _

private theorem gibbsIntegrableWeight {g : ℝ} (hg : 0 < g) (lam h : ℝ)
    (U : Finset Site) (η : Field) :
    Integrable (fun ζ : U → ℝ => Real.exp (-localEnergy g lam h U (glue U ζ η))) := by
  let C := (U.card : ℝ) * ((lam / 2 - 2) ^ 2 / g + h ^ 2 / 4)
  have hprod : Integrable (fun ζ : U → ℝ => ∏ i, Real.exp (-(ζ i ^ 2))) := by
    rw [volume_pi]
    have hgauss : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) := by
      simpa only [neg_one_mul] using (integrable_exp_neg_mul_sq (b := 1) one_pos)
    exact Integrable.fintype_prod (f := fun (_ : U) t => Real.exp (-(t ^ 2))) (fun _ => hgauss)
  refine (hprod.const_mul (Real.exp C)).mono'
    (Real.continuous_exp.comp (gibbsContinuousEnergy g lam h U η).neg).aestronglyMeasurable
    (Eventually.of_forall fun ζ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum, ← Real.exp_add,
    Finset.sum_neg_distrib]
  exact Real.exp_le_exp.mpr (by
    dsimp only [C]
    linarith only [gibbsEnergyLower hg lam h U η ζ])

public theorem specificationIsProbability : SpecificationIsProbability.Stmt := by
  intro g hg lam h U η
  have hm : Measurable (boltzmannWeight g lam h U η) :=
    (Real.continuous_exp.comp (gibbsContinuousEnergy g lam h U η).neg).measurable.ennreal_ofReal
  have h0 : 0 < ∫⁻ ζ, boltzmannWeight g lam h U η ζ := by
    rw [lintegral_pos_iff_support hm]
    have hs : Function.support (boltzmannWeight g lam h U η) = Set.univ := by
      ext ζ
      simp only [Function.mem_support, boltzmannWeight, ne_eq, ENNReal.ofReal_eq_zero,
        not_le, Set.mem_univ, iff_true]
      exact Real.exp_pos _
    rw [hs]
    exact Measure.measure_univ_pos.mpr (NeZero.ne _)
  have ht : (∫⁻ ζ, boltzmannWeight g lam h U η ζ) < ⊤ := by
    simpa only [boltzmannWeight, hasFiniteIntegral_iff_enorm, ← ofReal_norm,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
      (gibbsIntegrableWeight hg lam h U η).hasFiniteIntegral
  refine ⟨?_⟩
  unfold specification
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_glue U η) MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ENNReal.inv_mul_cancel h0.ne' ht.ne]

private theorem gibbsBoxData (g lam : ℝ) (n : ℕ) :
    boxGibbs g lam n = dataSpecification g (SiteData.uniform lam 0) (box n) 0 :=
  (dataSpecification_uniform g lam 0 (box n) 0).symm

private theorem gibbsCorrelationLimit {g lam : ℝ} {ν : Measure Field}
    (hν : IsFreeState g lam ν) (x : Site) :
    Tendsto (fun n => ∫ φ, φ 0 * φ x ∂boxGibbs g lam n) atTop
      (𝓝 (∫ φ, φ 0 * φ x ∂ν)) := by
  classical
  let s : Finset Site := {0, x}
  have h0 : (0 : Site) ∈ s := by simp [s]
  have hx : x ∈ s := by simp [s]
  let F : (s → ℝ) → ℝ := fun z => z ⟨0, h0⟩ * z ⟨x, hx⟩
  have hF : Continuous F := (continuous_apply _).mul (continuous_apply _)
  have hB : PolyBounded F := by
    refine ⟨1, 2, fun z => ?_⟩
    have hsum (i : s) : |z i| ≤ ∑ j, |z j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (z j)) (Finset.mem_univ i)
    simp only [F, abs_mul, one_mul, pow_two]
    exact mul_le_mul (le_trans (hsum _) (le_add_of_nonneg_left zero_le_one))
      (le_trans (hsum _) (le_add_of_nonneg_left zero_le_one)) (abs_nonneg _)
      (by positivity)
  exact (hν.2 s F hF hB).2.2

private def gibbsCorrelationSites (x : Site) (i : Fin 2) : Site :=
  if i = 0 then 0 else x

private theorem gibbsCorrelationProd (x : Site) (φ : Field) :
    (∏ i : Fin 2, φ (gibbsCorrelationSites x i)) = φ 0 * φ x := by
  simp [Fin.prod_univ_two, gibbsCorrelationSites]

private theorem gibbsBoxCorrelationAntitone (hGG : GriffithsGinibre.Stmt)
    {g : ℝ} (hg : 0 < g) {a b : ℝ} (hab : a ≤ b) (x : Site) (n : ℕ) :
    (∫ φ, φ 0 * φ x ∂boxGibbs g b n) ≤ ∫ φ, φ 0 * φ x ∂boxGibbs g a n := by
  rw [gibbsBoxData, gibbsBoxData]
  simpa only [gibbsCorrelationProd] using
    ((hGG g hg).2 (box n) (SiteData.uniform a 0) (SiteData.uniform b 0) 2
      (gibbsCorrelationSites x) (fun _ => le_rfl) (fun _ _ => zero_le_one)).2.2
        (fun _ => hab) (fun _ => rfl) (fun _ _ => rfl)

public theorem susceptibilityAntitone_of (h1 : GriffithsGinibre.Stmt) (_h2 : GibbsMoments.Stmt)
    (_h3 : DataGibbsIsProbability.Stmt) (h4 : FreeStateLaw.Stmt) : SusceptibilityAntitone.Stmt := by
  intro g hg a b hab
  unfold susceptibility
  refine ENNReal.tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal ?_
  exact le_of_tendsto_of_tendsto (gibbsCorrelationLimit (h4 g hg b).2.2 x)
    (gibbsCorrelationLimit (h4 g hg a).2.2 x)
    (Eventually.of_forall (gibbsBoxCorrelationAntitone h1 hg hab x))

end Phi44.Proofs
