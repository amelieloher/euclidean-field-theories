module

public import Phi44.Defs.P1.GaussianCoupling
public import Phi44.Proofs.P1.GFF.GaussianSeries
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Gaussian field readouts on the common white-noise probability space
of paper lines 3395–3399. -/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace Phi44.Proofs.W2

open Phi44.Proofs.GFF

variable {ι H H' : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

/-- The white-noise readout associated to a real Hilbert-space kernel. -/
@[expose] def sharedNoise (e : HilbertBasis ι ℝ H) :
    H →ₗᵢ[ℝ] Lp ℝ 2 (stdGaussianSeq ι) :=
  (whiteNoise ι).comp e.repr.toLinearIsometry

theorem sharedNoise_map (e : HilbertBasis ι ℝ H) (h : H) :
    (stdGaussianSeq ι).map (sharedNoise e h) = gaussianReal 0 (‖h‖₊ ^ 2) := by
  change (stdGaussianSeq ι).map (whiteNoise ι (e.repr h)) = _
  rw [map_whiteNoise, LinearIsometryEquiv.nnnorm_map]

private theorem measurable_finitePairing (v : Site →₀ ℝ) : Measurable (finsuppPairing v) := by
  unfold finsuppPairing Finsupp.sum
  exact Finset.measurable_sum _ fun x _ => (measurable_pi_apply x).const_mul _

/-- All lattice coordinates use the same isonormal process. -/
@[expose] def sharedGaussianField (e : HilbertBasis ι ℝ H) (k : Site → H) (ω : ι → ℝ) : Field :=
  fun x => sharedNoise e (k x) ω

theorem aemeasurable_sharedGaussianField (e : HilbertBasis ι ℝ H) (k : Site → H) :
    AEMeasurable (sharedGaussianField e k) (stdGaussianSeq ι) := by
  apply AEMeasurable.of_eval
  intro x
  exact (Lp.aestronglyMeasurable _).aemeasurable

/-- Finite site pairings commute almost surely with the isonormal readout. -/
theorem sharedGaussianField_pairing (e : HilbertBasis ι ℝ H) (k : Site → H) (v : Site →₀ ℝ) :
    (fun ω => finsuppPairing v (sharedGaussianField e k ω)) =ᵐ[stdGaussianSeq ι]
      ⇑(sharedNoise e (v.sum fun x r => r • k x)) := by
  classical
  unfold Finsupp.sum
  rw [map_sum]
  have hs (I : Finset Site) :
      (fun ω => ∑ x ∈ I, v x * sharedNoise e (k x) ω) =ᵐ[stdGaussianSeq ι]
        ⇑(∑ x ∈ I, sharedNoise e (v x • k x)) := by
    induction I using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (Lp.coeFn_zero ℝ 2 (stdGaussianSeq ι)).symm
    | @insert x I hx hI =>
      rw [Finset.sum_insert hx, map_smul]
      filter_upwards [hI, Lp.coeFn_smul (v x) (sharedNoise e (k x)),
        Lp.coeFn_add (v x • sharedNoise e (k x)) (∑ y ∈ I, sharedNoise e (v y • k y))] with ω h₁ h₂ h₃
      rw [Finset.sum_insert hx, h₁, h₃, Pi.add_apply, h₂]
      rfl
  exact hs v.support

private theorem kernel_quadratic (k : Site → H) (v : Site →₀ ℝ) :
    gaussianQuadratic (fun x y => ⟪k x, k y⟫) v =
      ‖v.sum fun x r => r • k x‖ ^ 2 := by
  unfold gaussianQuadratic Finsupp.sum
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  apply Finset.sum_congr rfl
  intro x _
  rw [inner_sum]
  exact Finset.sum_congr rfl fun y _ => by
    rw [real_inner_smul_left, real_inner_smul_right]
    ring

/-- The field formed by these kernels has their Gram matrix as its covariance. -/
theorem sharedGaussianField_law (e : HilbertBasis ι ℝ H) (k : Site → H) :
    IsCenteredGaussianField ((stdGaussianSeq ι).map (sharedGaussianField e k))
      (fun x y => ⟪k x, k y⟫) := by
  have hm := aemeasurable_sharedGaussianField e k
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm).2 inferInstance, fun x y => real_inner_comm _ _,
    fun v => ⟨by rw [kernel_quadratic]; positivity, ?_⟩⟩
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_finitePairing v).aemeasurable hm]
  simp only [Function.comp_def]
  rw [Measure.map_congr (sharedGaussianField_pairing e k v), sharedNoise_map, kernel_quadratic]
  congr 1
  ext
  rw [Real.coe_toNNReal _ (sq_nonneg _), NNReal.coe_pow, coe_nnnorm]

variable [CompleteSpace H]

/-- Applying a test to an adjoint Gaussian series gives the corresponding
readout of the very same white noise. -/
theorem sharedNoise_adjointSeries (e : HilbertBasis ι ℝ H) (A : H' →L[ℝ] H)
    (hA : Summable fun i => ‖A.adjoint (e i)‖ ^ 2) (u : H') :
    (innerSL ℝ u).compLp (seriesLp (fun i => A.adjoint (e i)) hA) = sharedNoise e (A u) := by
  rw [compLp_seriesLp _ hA, seriesLp_real]
  change whiteNoise ι _ = whiteNoise ι (e.repr (A u))
  apply congrArg (whiteNoise ι)
  ext i
  simp only [innerSL_apply_apply, HilbertBasis.repr_apply_apply]
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

end Phi44.Proofs.W2
