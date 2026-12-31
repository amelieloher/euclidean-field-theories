module

public import Phi44Eps.Proofs.S18A.Stationary.Finite
public import Phi44Eps.Proofs.S18A.Stationary.Reduce
public import Phi44Eps.Proofs.S18A.Stationary.Response
public import Phi44Eps.Defs.S18A.StaticCorrelation
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.GaussianParts.Standard
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Law
import Phi44Eps.Proofs.S16.Laws.Covariance
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S5.Field.Monotone
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The Laplace transforms of the observation and of the noise at finitely many points

Paper `paper/phi44eps.tex`, lines 7795–7797 (Step 4): "the field `h^{(0)}` is `D_{r,R}φ` plus an independent Gaussian field with covariance `D_{r,R}`, where `φ` has the law `𝔼_R`". So the Laplace transform of the values at the points `p z`, in
units `ρ⁻¹`, is `E_R[e^{⟨c,φ⟩}] e^{Q/2}` with `c(x) = ρ ∑ t(z) D(p z, x)` and `Q = ρ² ∑ t(z) t(z') D(p z, p z')` (`laplace_block`), and that of the noise is `e^{Q/2}` (`laplace_noise`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.FrozenLimit

section Gaussian

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The noise is centred. -/
private theorem noise_apply (S : Matrix X X ℝ) (x : X) : MemLp (fun z : X → ℝ => z x) 2 (centredGaussian S) ∧ ∫ z, z x ∂centredGaussian S = 0 := by
  have hν := ObsEnergy.isGaussian_centredGaussian S
  refine ⟨(memLp_pi_iff.1 (IsGaussian.memLp_id (centredGaussian S) 2 (by simp))) x, ?_⟩
  have h1 : Integrable (fun y : EuclideanSpace ℝ X => y) (multivariateGaussian 0 S) := IsGaussian.integrable_id
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) x).integral_comp_comm h1
  rw [integral_id_multivariateGaussian] at h2
  have hm : AEMeasurable (WithLp.ofLp : EuclideanSpace ℝ X → X → ℝ) (multivariateGaussian 0 S) := (WithLp.measurable_ofLp 2 _).aemeasurable
  rw [centredGaussian, integral_map hm (measurable_pi_apply x).aestronglyMeasurable]
  simpa using h2

/-- The exponential moments of a centred Gaussian vector. -/
private theorem noise_exp {S : Matrix X X ℝ} (hS : S.PosSemidef) (v : X → ℝ) :
    Integrable (fun z : X → ℝ => Real.exp (v ⬝ᵥ z)) (centredGaussian S) ∧ ∫ z, Real.exp (v ⬝ᵥ z) ∂centredGaussian S = Real.exp (v ⬝ᵥ (S *ᵥ v) / 2) := by
  have hν := ObsEnergy.isGaussian_centredGaussian S
  have hL (x : X) := (noise_apply S x).1
  let L : (X → ℝ) →L[ℝ] ℝ := ∑ x, v x • (ContinuousLinearMap.proj x : (X → ℝ) →L[ℝ] ℝ)
  have e : (fun z : X → ℝ => v ⬝ᵥ z) = L := by
    funext z
    simp only [L, dotProduct, _root_.sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hlaw : HasLaw (fun z : X → ℝ => v ⬝ᵥ z) (gaussianReal (∫ z, v ⬝ᵥ z ∂centredGaussian S) (Var[fun z : X → ℝ => v ⬝ᵥ z; centredGaussian S]).toNNReal) (centredGaussian S) := by
    rw [e]
    exact ⟨L.continuous.aemeasurable, IsGaussian.map_eq_gaussianReal L⟩
  have h0 : ∫ z, v ⬝ᵥ z ∂centredGaussian S = 0 := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun x _ => ((hL x).integrable one_le_two).const_mul _]
    simp only [integral_const_mul, (noise_apply S _).2, mul_zero, Finset.sum_const_zero]
  have hv : Var[fun z : X → ℝ => v ⬝ᵥ z; centredGaussian S] = v ⬝ᵥ (S *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [variance_fun_sum' fun x _ => (hL x).const_mul (v x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, ObsLaws.centredGaussian_cov hS]
    ring
  have h1 := mgf_gaussianReal hlaw 1
  rw [Real.coe_toNNReal _ (variance_nonneg _ _), h0, hv] at h1
  simp only [mgf, one_mul, mul_one, one_pow, zero_add] at h1
  refine ⟨?_, h1⟩
  by_contra hn
  rw [integral_undef hn] at h1
  exact (Real.exp_pos _).ne h1

end Gaussian

section Finite

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] {S : Matrix X X ℝ} {p : Z → X} {ρ : ℝ}

/-- The quadratic form of the noise at the points `p z`. -/
@[expose] noncomputable def noiseForm (S : Matrix X X ℝ) (p : Z → X) (ρ : ℝ) (t : Z → ℝ) : ℝ := ∑ z, ∑ z', t z * t z' * (ρ * ρ * S (p z) (p z'))

/-- The source that belongs to a combination of the values at the points `p z`. -/
@[expose] noncomputable def pull (S : Matrix X X ℝ) (p : Z → X) (ρ : ℝ) (t : Z → ℝ) : X → ℝ := fun x => ∑ z, t z * (ρ * S (p z) x)

/-- The combination of the values at the points as a linear function of the field. -/
private noncomputable def dual (p : Z → X) (ρ : ℝ) (t : Z → ℝ) : X → ℝ := fun x => ∑ z, if p z = x then t z * ρ else 0

private theorem dual_dotProduct (t : Z → ℝ) (h : X → ℝ) : dual p ρ t ⬝ᵥ h = ∑ z, t z * look p ρ h z := by
  simp only [dual, dotProduct, Finset.sum_mul, ite_mul, zero_mul, look]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc]

private theorem dual_mulVec (t : Z → ℝ) (φ : X → ℝ) : dual p ρ t ⬝ᵥ (S *ᵥ φ) = ∑ x, pull S p ρ t x * φ x := by
  rw [dual_dotProduct]
  simp only [look, Matrix.mulVec, dotProduct, pull, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring

private theorem dual_form (t : Z → ℝ) : dual p ρ t ⬝ᵥ (S *ᵥ dual p ρ t) = noiseForm S p ρ t := by
  have h (x : X) : (S *ᵥ dual p ρ t) x = ∑ z', S x (p z') * (t z' * ρ) := by
    simp only [dual, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [dual_dotProduct, noiseForm]
  simp only [look, h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => by ring

/-- **The Laplace transform of the noise.** -/
theorem laplace_noise (hS : S.PosSemidef) (t : Z → ℝ) : ∫ y, Real.exp (∑ z, t z * y z) ∂(centredGaussian S).map (look p ρ) = Real.exp (noiseForm S p ρ t / 2) := by
  have hm : Measurable fun y : Z → ℝ => Real.exp (∑ z, t z * y z) := by fun_prop
  rw [integral_map (measurable_look p ρ).aemeasurable hm.aestronglyMeasurable, ← dual_form, ← (noise_exp hS (dual p ρ t)).2]
  simp only [dual_dotProduct]

/-- **The Laplace transform of `S φ + ζ`.** -/
theorem laplace_sum (hS : S.PosSemidef) {P : Measure (X → ℝ)} [IsProbabilityMeasure P] (t : Z → ℝ) :
    ∫ y, Real.exp (∑ z, t z * y z) ∂((P.prod (centredGaussian S)).map fun q => S *ᵥ q.1 + q.2).map (look p ρ) = (∫ φ, Real.exp (∑ x, pull S p ρ t x * φ x) ∂P) * Real.exp (noiseForm S p ρ t / 2) := by
  have hγ := (ObsEnergy.isGaussian_centredGaussian S).toIsProbabilityMeasure
  have hm : Measurable fun y : Z → ℝ => Real.exp (∑ z, t z * y z) := by fun_prop
  have hs : Measurable fun q : (X → ℝ) × (X → ℝ) => S *ᵥ q.1 + q.2 := by
    refine Continuous.measurable ?_
    fun_prop
  rw [integral_map (measurable_look p ρ).aemeasurable hm.aestronglyMeasurable,
    integral_map hs.aemeasurable (f := fun h => Real.exp (∑ z, t z * look p ρ h z)) (hm.comp (measurable_look p ρ)).aestronglyMeasurable, ← dual_form, ← (noise_exp hS (dual p ρ t)).2, ← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  dsimp only
  rw [← dual_dotProduct, dotProduct_add, dual_mulVec, Real.exp_add]

omit [DecidableEq X] in
private theorem look_sum_le (t : ℝ) (s : Finset Z) (h : X → ℝ) : t * ∑ z ∈ s, |look p ρ h z| ≤ |t| * (Fintype.card Z * |ρ|) * ‖h‖ := by
  have h1 : ∑ z ∈ s, |look p ρ h z| ≤ ∑ _z : Z, |ρ| * ‖h‖ := by
    refine (Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [look, abs_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm h (p z)) (abs_nonneg _)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  calc t * ∑ z ∈ s, |look p ρ h z| ≤ |t| * ∑ z ∈ s, |look p ρ h z| := mul_le_mul_of_nonneg_right (le_abs_self t) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ ≤ |t| * (Fintype.card Z * (|ρ| * ‖h‖)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = _ := by ring

omit [DecidableEq X] in
private theorem hasExpMoments_look {P : Measure (X → ℝ)} [IsProbabilityMeasure P] (h : ∀ C : ℝ, Integrable (fun φ => Real.exp (C * ‖φ‖)) P) : HasExpMoments (P.map (look p ρ)) := by
  refine ⟨(Measure.isProbabilityMeasure_map_iff (measurable_look p ρ).aemeasurable).2 inferInstance, fun s C => ?_⟩
  have hm : Measurable fun y : Z → ℝ => Real.exp (C * ∑ z ∈ s, |y z|) := by fun_prop
  refine (integrable_map_measure hm.aestronglyMeasurable (measurable_look p ρ).aemeasurable).2 ((h (|C| * (Fintype.card Z * |ρ|))).mono' (hm.comp (measurable_look p ρ)).aestronglyMeasurable (ae_of_all _ fun φ => ?_))
  rw [Function.comp, Real.norm_eq_abs, Real.abs_exp]
  exact Real.exp_le_exp.2 (look_sum_le C s φ)

theorem hasExpMoments_noise (S : Matrix X X ℝ) (p : Z → X) (ρ : ℝ) : HasExpMoments ((centredGaussian S).map (look p ρ)) := by
  have hγ := (ObsEnergy.isGaussian_centredGaussian S).toIsProbabilityMeasure
  exact hasExpMoments_look (GaussianParts.integrable_exp_norm S)

theorem hasExpMoments_sum (S : Matrix X X ℝ) (p : Z → X) (ρ : ℝ) {P : Measure (X → ℝ)} (hP : HasExpMoments P) : HasExpMoments (((P.prod (centredGaussian S)).map fun q => S *ᵥ q.1 + q.2).map (look p ρ)) := by
  have hγ := (ObsEnergy.isGaussian_centredGaussian S).toIsProbabilityMeasure
  have hP' := hP.1
  have hs : Continuous fun q : (X → ℝ) × (X → ℝ) => S *ᵥ q.1 + q.2 := by fun_prop
  have hprob : IsProbabilityMeasure ((P.prod (centredGaussian S)).map fun q => S *ᵥ q.1 + q.2) := (Measure.isProbabilityMeasure_map_iff hs.measurable.aemeasurable).2 inferInstance
  refine hasExpMoments_look fun C => ?_
  have hm : Continuous fun φ : X → ℝ => Real.exp (C * ‖φ‖) := by fun_prop
  refine (integrable_map_measure hm.aestronglyMeasurable hs.measurable.aemeasurable).2 ?_
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ φ : X → ℝ, ‖S *ᵥ φ‖ ≤ K * ‖φ‖ :=
    ⟨‖(Matrix.mulVecLin S).toContinuousLinearMap‖, norm_nonneg _, fun φ => (Matrix.mulVecLin S).toContinuousLinearMap.le_opNorm φ⟩
  have h1 : Integrable (fun φ : X → ℝ => Real.exp (|C| * K * ∑ x, |φ x|)) P := hP.2 Finset.univ _
  refine (h1.mul_prod (GaussianParts.integrable_exp_norm S |C|)).mono' (hm.comp hs).aestronglyMeasurable (ae_of_all _ fun q => ?_)
  rw [Function.comp, Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 : ‖q.1‖ ≤ ∑ x, |q.1 x| := (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun x => Finset.single_le_sum (f := fun x => |q.1 x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  have h3 : ‖S *ᵥ q.1 + q.2‖ ≤ K * ∑ x, |q.1 x| + ‖q.2‖ := (norm_add_le _ _).trans (add_le_add ((hK _).trans (mul_le_mul_of_nonneg_left h2 hK0)) le_rfl)
  calc C * ‖S *ᵥ q.1 + q.2‖ ≤ |C| * ‖S *ᵥ q.1 + q.2‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
    _ ≤ |C| * (K * ∑ x, |q.1 x| + ‖q.2‖) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    _ = _ := by ring

end Finite

/-- The law of the observation `h_r` under `𝔼_R`. -/
theorem blockObsLaw_eq {n : ℕ} [NeZero n] (ε : ℝ) (g : ℝ≥0∞) (lam r : ℝ) {R : ℝ} (hR : 0 < R) :
    blockObsLaw n ε g lam r R = ((torusCutLaw n ε g lam R 0).prod (centredGaussian (blockWindow n ε r R))).map fun q => blockWindow n ε r R *ᵥ q.1 + q.2 := by
  rw [blockObsLaw, ObsEnergy.torusObsLaw_eq_map, ObsLaws.cutLawTop_ofReal hR]
  simp only [zero_add]
  rfl

theorem hasExpMoments_torusCutLaw {n : ℕ} [NeZero n] {g : ℝ≥0∞} (hg : 0 < g) (ε lam R : ℝ) : HasExpMoments (torusCutLaw n ε g lam R 0) := hasExpMoments_ferroLaw hg _ _ _

end Phi44Eps.Proofs.FrozenLimit
