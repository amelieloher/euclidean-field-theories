module

public import Phi44.Statements.S1011.OneLink
import Phi44.Proofs.S1011.Link.Invariance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Phase-space Gibbs density

A canonical momentum has independent standard Gaussian site coordinates.
Applying the covariance square root gives the centred Gaussian in the statement.
-/

public section

open MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal Matrix MatrixOrder NNReal

namespace Phi44.Proofs.Link

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Canonical kinetic energy in the independent Gaussian coordinates. -/
@[expose] noncomputable def kineticEnergy (p : X → ℝ) : ℝ := (∑ i, p i ^ 2) / 2

/-- The normalizing coefficient of the standard Gaussian density in site coordinates. -/
private noncomputable def kineticNormalizer (X : Type*) [Fintype X] : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card X

omit [DecidableEq X] in
private theorem kineticPDF (p : X → ℝ) :
    (∏ i, gaussianPDFReal 0 1 (p i)) =
      kineticNormalizer X * Real.exp (-kineticEnergy p) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, kineticEnergy,
    kineticNormalizer, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Real.exp_sum]
  rw [← Finset.sum_div, Finset.sum_neg_distrib, neg_div]

private theorem centredGaussian_one_pi :
    centredGaussian (1 : Matrix X X ℝ) = Measure.pi (fun _ : X => gaussianReal 0 1) := by
  rw [centredGaussian, multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian, Measure.map_map]
  · exact Measure.map_id
  · fun_prop
  · fun_prop

/-- The canonical momentum has the Boltzmann density of the kinetic energy. -/
private theorem centredGaussian_one_density :
    centredGaussian (1 : Matrix X X ℝ) = volume.withDensity
      (fun p => ENNReal.ofReal (kineticNormalizer X * Real.exp (-kineticEnergy p))) := by
  rw [centredGaussian_one_pi]
  apply Measure.pi_eq
  intro s hs
  let f (i : X) := (s i).indicator (gaussianPDFReal 0 1)
  have hf (i : X) : Integrable (f i) :=
    (integrable_gaussianPDFReal 0 1).indicator (hs i)
  have hn (i : X) (x : ℝ) : 0 ≤ f i x :=
    indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 1 x) _
  have hind (x : X → ℝ) :
      (pi univ s).indicator
          (fun p => ENNReal.ofReal (kineticNormalizer X * Real.exp (-kineticEnergy p))) x =
        ENNReal.ofReal (∏ i, f i (x i)) := by
    classical
    by_cases hx : x ∈ pi univ s
    · rw [indicator_of_mem hx, ← kineticPDF]
      congr 1
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ i)) _).symm
    · have hnot : ∃ i, x i ∉ s i := by
        simpa only [mem_pi, mem_univ, true_implies, not_forall] using hx
      obtain ⟨i, hi⟩ := hnot
      rw [indicator_of_notMem hx, Finset.prod_eq_zero (Finset.mem_univ i)
        (indicator_of_notMem hi _), ENNReal.ofReal_zero]
  have hcoord (i : X) :
      gaussianReal 0 1 (s i) = ENNReal.ofReal (∫ x, f i x) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ (hs i),
      ← lintegral_indicator (hs i)]
    unfold f
    rw [ofReal_integral_eq_lintegral_ofReal (hf i) (ae_of_all _ (hn i))]
    exact lintegral_congr fun x => by
      by_cases hx : x ∈ s i <;> simp [hx, gaussianPDF, f]
  rw [withDensity_apply _ (MeasurableSet.pi countable_univ fun i _ => hs i),
    ← lintegral_indicator (MeasurableSet.pi countable_univ fun i _ => hs i)]
  simp_rw [hind, hcoord]
  change (∫⁻ a : X → ℝ, ENNReal.ofReal (∏ i, f i (a i))
    ∂Measure.pi (fun _ : X => (volume : Measure ℝ))) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hf)
      (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => hn i (x i)),
    integral_fintype_prod_eq_prod f,
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (hn i)]

/-- Applying the covariance square root to the canonical momentum produces the
momentum law required by the link. -/
theorem centredGaussian_map_sqrt (S : Matrix X X ℝ) :
    (centredGaussian (1 : Matrix X X ℝ)).map (fun p => CFC.sqrt S *ᵥ p) = centredGaussian S := by
  rw [centredGaussian, multivariateGaussian_zero_one, Measure.map_map, centredGaussian,
    multivariateGaussian, Measure.map_map]
  · simp only [Function.comp_def, zero_add, Matrix.ofLp_toEuclideanCLM]
  · fun_prop
  · fun_prop
  · unfold Matrix.mulVec dotProduct
    fun_prop
  · fun_prop

/-- The Gibbs position law and the canonical momentum law are a phase-space Gibbs
density for the sum of their energies. -/
private theorem gibbs_prod_kinetic_density {W : (X → ℝ) → ℝ} (hW : Measurable W)
    (hGibbs : HasGibbsDensity W) :
    (gibbsLaw W).prod (centredGaussian (1 : Matrix X X ℝ)) =
      ((volume : Measure (X → ℝ)).prod (volume : Measure (X → ℝ))).withDensity
        (fun z => ENNReal.ofReal
          ((kineticNormalizer X / (∫ x, Real.exp (-W x))) *
            Real.exp (-(W z.1 + kineticEnergy z.2)))) := by
  rw [centredGaussian_one_density, gibbsLaw, Measure.tilted, prod_withDensity]
  · congr 1
    funext z
    rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hGibbs.2.le), neg_add, Real.exp_add]
    congr 1
    ring
  · exact ((Real.continuous_exp.measurable.comp hW.neg).div_const _).ennreal_ofReal
  · unfold kineticNormalizer kineticEnergy
    fun_prop

/-- Volume domination and Hamiltonian conservation suffice for stationarity of
the product of position Gibbs law and canonical momentum. -/
theorem preserve_phase_density {W : (X → ℝ) → ℝ} (hW : Measurable W)
    (hGibbs : HasGibbsDensity W) {F : ((X → ℝ) × (X → ℝ)) → (X → ℝ) × (X → ℝ)}
    (hF : Measurable F) (hvol : ((volume : Measure (X → ℝ)).prod volume).map F ≤ volume.prod volume)
    (hH : ∀ z, W (F z).1 + kineticEnergy (F z).2 = W z.1 + kineticEnergy z.2) :
    MeasurePreserving F ((gibbsLaw W).prod (centredGaussian (1 : Matrix X X ℝ)))
      ((gibbsLaw W).prod (centredGaussian (1 : Matrix X X ℝ))) := by
  have : IsProbabilityMeasure (gibbsLaw W) := hGibbs.isProbabilityMeasure
  have : IsProbabilityMeasure (centredGaussian (1 : Matrix X X ℝ)) := by
    rw [centredGaussian_one_pi]
    infer_instance
  let w : ((X → ℝ) × (X → ℝ)) → ℝ≥0∞ := fun z => ENNReal.ofReal
    ((kineticNormalizer X / (∫ x, Real.exp (-W x))) * Real.exp (-(W z.1 + kineticEnergy z.2)))
  have hden := gibbs_prod_kinetic_density hW hGibbs
  have : IsProbabilityMeasure (((volume : Measure (X → ℝ)).prod volume).withDensity w) :=
    hden ▸ (inferInstance : IsProbabilityMeasure
      ((gibbsLaw W).prod (centredGaussian (1 : Matrix X X ℝ))))
  rw [hden]
  refine measurePreserving_withDensity_of_map_le (w := w) hF hvol ?_ ?_
  · unfold w kineticEnergy
    have hh := hW.comp (measurable_fst : Measurable (Prod.fst : (X → ℝ) × (X → ℝ) → (X → ℝ)))
    fun_prop
  · intro z
    dsimp only [w]
    rw [hH z]

end Phi44.Proofs.Link
