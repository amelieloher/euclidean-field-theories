module

public import Phi44Eps.Proofs.S18A.Stationary.Finite
public import Phi44Eps.Defs.S18A.StaticCorrelation
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.S16.Laws.Covariance
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The sizes of the observation and of the noise in `L²`

Paper `paper/phi44eps.tex`, lines 7799–7806 (Step 4), where the sizes and the increments of the fields are bounded through their covariances. The field `h = S φ + ζ` has at a point the second moment `(S G S)(x,x) + S(x,x)`, and the
increment between two points is bounded in the same way: `eLpNorm_block_le` and `eLpNorm_block_sub_le`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.FrozenLimit

theorem eLpNorm_two_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 P) {t : ℝ} (ht : 0 ≤ t) (h : ∫ ω, f ω * f ω ∂P ≤ t ^ 2) : eLpNorm f 2 P ≤ .ofReal t := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ∫ ω, ‖f ω‖ ^ (2 : ℝ≥0∞).toReal ∂P = ∫ ω, f ω * f ω ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, sq]
  have h0 : 0 ≤ ∫ ω, f ω * f ω ∂P := integral_nonneg fun ω => mul_self_nonneg _
  rw [e, ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_iff.2 ⟨ht, h⟩

variable {X : Type} [Fintype X]

omit [Fintype X] in
theorem memLp_coord {P : Measure (X → ℝ)} (hP : HasExpMoments P) (x : X) : MemLp (fun φ : X → ℝ => φ x) 2 P := by
  have hp := hP.1
  refine (memLp_two_iff_integrable_sq (measurable_pi_apply x).aestronglyMeasurable).2 (((hP.2 {x} 2).const_mul 1).mono' ((measurable_pi_apply x).pow_const 2).aestronglyMeasurable (ae_of_all _ fun φ => ?_))
  rw [Real.norm_eq_abs, abs_pow, sum_singleton, one_mul, show 2 * |φ x| = |φ x| + |φ x| by ring, Real.exp_add, sq]
  have h1 : |φ x| ≤ Real.exp |φ x| := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  exact mul_le_mul h1 h1 (abs_nonneg _) (Real.exp_pos _).le

/-- A linear function of a field with nonnegative correlations. -/
theorem eLpNorm_linear_le {P : Measure (X → ℝ)} (hP : HasExpMoments P) (hG : ∀ x y, 0 ≤ pairMoment P x y) {χ s m t : ℝ} (hχ : ∀ x, ∑ y, pairMoment P x y ≤ χ) (hs : 0 ≤ s) (hχ0 : 0 ≤ χ) (ht : 0 ≤ t) {c : X → ℝ}
    (h1 : ∀ x, |c x| ≤ s) (h2 : ∑ x, |c x| ≤ m) (h3 : m * (s * χ) ≤ t ^ 2) : eLpNorm (fun φ : X → ℝ => ∑ x, c x * φ x) 2 P ≤ .ofReal t := by
  have hL := memLp_coord hP
  refine eLpNorm_two_le (memLp_finsetSum _ fun x _ => (hL x).const_mul _) ht (le_trans ?_ h3)
  have hi (x y : X) : Integrable (fun φ : X → ℝ => c x * φ x * (c y * φ y)) P := ((hL x).const_mul _).integrable_mul ((hL y).const_mul _)
  have e : ∫ φ : X → ℝ, (∑ x, c x * φ x) * (∑ y, c y * φ y) ∂P = ∑ x, ∑ y, c x * c y * pairMoment P x y := by
    simp only [sum_mul_sum]
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
    refine sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => hi x y]
    refine sum_congr rfl fun y _ => ?_
    rw [pairMoment, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only
    ring
  rw [e]
  calc ∑ x, ∑ y, c x * c y * pairMoment P x y ≤ ∑ x, |c x| * (s * χ) := by
        refine sum_le_sum fun x _ => ?_
        calc ∑ y, c x * c y * pairMoment P x y ≤ ∑ y, |c x| * (s * pairMoment P x y) := by
              refine sum_le_sum fun y _ => ?_
              rw [mul_assoc]
              refine (le_abs_self _).trans ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (hG x y)]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h1 y) (hG x y)) (abs_nonneg _)
          _ = |c x| * (s * ∑ y, pairMoment P x y) := by rw [mul_sum, mul_sum]
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hχ x) hs) (abs_nonneg _)
    _ = (∑ x, |c x|) * (s * χ) := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (mul_nonneg hs hχ0)

variable [DecidableEq X] {S : Matrix X X ℝ}

private theorem gauss_coord (S : Matrix X X ℝ) (x : X) : MemLp (fun z : X → ℝ => z x) 2 (centredGaussian S) ∧ ∫ z, z x ∂centredGaussian S = 0 := by
  have hν := ObsEnergy.isGaussian_centredGaussian S
  refine ⟨(memLp_pi_iff.1 (IsGaussian.memLp_id (centredGaussian S) 2 (by simp))) x, ?_⟩
  have h1 : Integrable (fun y : EuclideanSpace ℝ X => y) (multivariateGaussian 0 S) := IsGaussian.integrable_id
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) x).integral_comp_comm h1
  rw [integral_id_multivariateGaussian] at h2
  have hm : AEMeasurable (WithLp.ofLp : EuclideanSpace ℝ X → X → ℝ) (multivariateGaussian 0 S) := (WithLp.measurable_ofLp 2 _).aemeasurable
  rw [centredGaussian, integral_map hm (measurable_pi_apply x).aestronglyMeasurable]
  simpa using h2

private theorem gauss_pair (hS : S.PosSemidef) (x y : X) : ∫ z, z x * z y ∂centredGaussian S = S x y := by
  have hν := (ObsEnergy.isGaussian_centredGaussian S).toIsProbabilityMeasure
  have h := covariance_eq_sub (gauss_coord S x).1 (gauss_coord S y).1
  rw [ObsLaws.centredGaussian_cov hS, (gauss_coord S x).2, zero_mul, sub_zero] at h
  exact h.symm

theorem eLpNorm_noise_le (hS : S.PosSemidef) {t : ℝ} (ht : 0 ≤ t) (x : X) (h : S x x ≤ t ^ 2) : eLpNorm (fun z : X → ℝ => z x) 2 (centredGaussian S) ≤ .ofReal t :=
  eLpNorm_two_le (gauss_coord S x).1 ht (by rwa [gauss_pair hS])

theorem eLpNorm_noise_sub_le (hS : S.PosSemidef) {t : ℝ} (ht : 0 ≤ t) (x y : X) (h : (S x x - S x y) + (S y y - S y x) ≤ t ^ 2) : eLpNorm (fun z : X → ℝ => z x - z y) 2 (centredGaussian S) ≤ .ofReal t := by
  have hx := (gauss_coord S x).1
  have hy := (gauss_coord S y).1
  refine eLpNorm_two_le (hx.sub hy) ht (le_trans (le_of_eq ?_) h)
  have h1 := hx.integrable_mul hx
  have h2 := hx.integrable_mul hy
  have h3 := hy.integrable_mul hy
  have h4 := hy.integrable_mul hx
  have e (z : X → ℝ) : (z x - z y) * (z x - z y) = (z x * z x - z x * z y) + (z y * z y - z y * z x) := by ring
  refine (integral_congr_ae (ae_of_all _ e)).trans ?_
  have h5 : ∫ z : X → ℝ, z x * z x - z x * z y ∂centredGaussian S = _ := integral_sub h1 h2
  have h6 : ∫ z : X → ℝ, z y * z y - z y * z x ∂centredGaussian S = _ := integral_sub h3 h4
  have h7 : ∫ z : X → ℝ, (z x * z x - z x * z y) + (z y * z y - z y * z x) ∂centredGaussian S = _ := integral_add (h1.sub h2) (h3.sub h4)
  rw [h7, h5, h6, gauss_pair hS, gauss_pair hS, gauss_pair hS, gauss_pair hS]

/-- A linear function of `S φ + ζ`. -/
private theorem eLpNorm_sum_le {P : Measure (X → ℝ)} [IsProbabilityMeasure P] {f : (X → ℝ) → ℝ} (hf : Continuous f) (hadd : ∀ h h', f (h + h') = f h + f h') {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (h1 : eLpNorm (fun φ => f (S *ᵥ φ)) 2 P ≤ .ofReal t) (h2 : eLpNorm f 2 (centredGaussian S) ≤ .ofReal t') :
    eLpNorm f 2 ((P.prod (centredGaussian S)).map fun q => S *ᵥ q.1 + q.2) ≤ .ofReal (t + t') := by
  have hν := (ObsEnergy.isGaussian_centredGaussian S).toIsProbabilityMeasure
  have hs : Continuous fun q : (X → ℝ) × (X → ℝ) => S *ᵥ q.1 + q.2 := by fun_prop
  have hSc : Continuous fun φ : X → ℝ => f (S *ᵥ φ) := hf.comp (by fun_prop)
  rw [eLpNorm_map_measure hf.aestronglyMeasurable hs.measurable.aemeasurable]
  have e : f ∘ (fun q : (X → ℝ) × (X → ℝ) => S *ᵥ q.1 + q.2) = (fun q => f (S *ᵥ q.1)) + fun q => f q.2 := by
    funext q
    exact hadd _ _
  rw [e, ENNReal.ofReal_add ht ht']
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
  · exact (eLpNorm_comp_measurePreserving (g := fun φ => f (S *ᵥ φ)) hSc.aestronglyMeasurable measurePreserving_fst).trans_le h1
  · exact (eLpNorm_comp_measurePreserving (g := f) hf.aestronglyMeasurable measurePreserving_snd).trans_le h2

variable {P : Measure (X → ℝ)} {χ : ℝ}

/-- The size of `S φ + ζ` at a point. -/
theorem eLpNorm_block_le (hS : S.PosSemidef) (hP : HasExpMoments P) (hG : ∀ x y, 0 ≤ pairMoment P x y) (hχ : ∀ x, ∑ y, pairMoment P x y ≤ χ) (hχ0 : 0 ≤ χ) {s m t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X)
    (h1 : ∀ y, |S x y| ≤ s) (h2 : ∑ y, |S x y| ≤ m) (h3 : m * (s * χ) ≤ t ^ 2) (h4 : S x x ≤ t ^ 2) :
    eLpNorm (fun h : X → ℝ => h x) 2 ((P.prod (centredGaussian S)).map fun q => S *ᵥ q.1 + q.2) ≤ .ofReal (t + t) := by
  have hp := hP.1
  exact eLpNorm_sum_le (f := fun h => h x) (continuous_apply x) (fun _ _ => rfl) ht ht (eLpNorm_linear_le hP hG hχ hs hχ0 ht h1 h2 h3) (eLpNorm_noise_le hS ht x h4)

/-- The increment of `S φ + ζ` between two points. -/
theorem eLpNorm_block_sub_le (hS : S.PosSemidef) (hP : HasExpMoments P) (hG : ∀ x y, 0 ≤ pairMoment P x y) (hχ : ∀ x, ∑ y, pairMoment P x y ≤ χ) (hχ0 : 0 ≤ χ) {s m t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x x' : X)
    (h1 : ∀ y, |S x y - S x' y| ≤ s) (h2 : ∑ y, |S x y - S x' y| ≤ m) (h3 : m * (s * χ) ≤ t ^ 2) (h4 : (S x x - S x x') + (S x' x' - S x' x) ≤ t ^ 2) :
    eLpNorm (fun h : X → ℝ => h x - h x') 2 ((P.prod (centredGaussian S)).map fun q => S *ᵥ q.1 + q.2) ≤ .ofReal (t + t) := by
  have hp := hP.1
  refine eLpNorm_sum_le (f := fun h => h x - h x') (by fun_prop) (fun h h' => ?_) ht ht ?_ (eLpNorm_noise_sub_le hS ht x x' h4)
  · simp only [Pi.add_apply]
    ring
  · have e : (fun φ : X → ℝ => (S *ᵥ φ) x - (S *ᵥ φ) x') = fun φ => ∑ y, (S x y - S x' y) * φ y := by
      funext φ
      simp only [Matrix.mulVec, dotProduct, sub_mul, sum_sub_distrib]
    rw [e]
    exact eLpNorm_linear_le hP hG hχ hs hχ0 ht h1 h2 h3

end Phi44Eps.Proofs.FrozenLimit
