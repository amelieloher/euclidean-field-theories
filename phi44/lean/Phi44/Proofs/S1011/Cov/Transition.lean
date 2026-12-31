module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Data.Matrix.Mul
import Phi44.Proofs.S1011.Cov.IndependentNoise

/-! Second-moment propagation through one step of the observation chain (paper line 3065). -/

namespace Phi44.Proofs

open MeasureTheory Matrix
open scoped Matrix ENNReal

/-- The matrix of mixed second moments of the coordinates of a finite-dimensional field. -/
@[expose] public noncomputable def covariance_secondMoments {X : Type*}
    (μ : Measure (X → ℝ)) : Matrix X X ℝ :=
  fun x y => ∫ φ, φ x * φ y ∂μ

private theorem linobs_memLp {X Y : Type*} [Fintype X] {μ : Measure (X → ℝ)}
    (hμ : ∀ x : X, MemLp (fun φ => φ x) 2 μ) (A : Matrix Y X ℝ) (i : Y) :
    MemLp (fun φ => (A *ᵥ φ) i) 2 μ := by
  simp only [mulVec, dotProduct]
  exact memLp_finsetSum _ fun x _ => (hμ x).const_mul (A i x)

/-- A linear map followed by addition of independent centered noise propagates second moments
by matrix multiplication, with an additive contribution from the noise. -/
public theorem covariance_transition_moments {X Y : Type*} [Fintype X] [Fintype Y]
    {μ : Measure (X → ℝ)} {ν : Measure (Y → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ x : X, MemLp (fun φ => φ x) 2 μ)
    (hν : ∀ y : Y, MemLp (fun ξ => ξ y) 2 ν)
    (hmean : ∀ y : Y, ∫ ξ, ξ y ∂ν = 0)
    (A : Matrix Y X ℝ) :
    covariance_secondMoments ((μ.prod ν).map (fun p => A *ᵥ p.1 + p.2)) =
      A * covariance_secondMoments μ * Aᵀ + covariance_secondMoments ν := by
  classical
  have hm : Measurable (fun p : (X → ℝ) × (Y → ℝ) => A *ᵥ p.1 + p.2) := by
    apply Measurable.of_eval
    intro i
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (Finset.measurable_sum _ fun x _ =>
      (measurable_const.mul ((measurable_pi_apply x).comp measurable_fst) :
        Measurable (fun p : (X → ℝ) × (Y → ℝ) => A i x * p.1 x))).add
        ((measurable_pi_apply i).comp measurable_snd)
  ext i j
  have hobs (k : Y) := linobs_memLp hμ A k
  have hi (k : Y) : Integrable (fun φ => (A *ᵥ φ) k) μ := (hobs k).integrable (by norm_num)
  have hz (k : Y) : Integrable (fun ξ => ξ k) ν := (hν k).integrable (by norm_num)
  have hp : Integrable (fun φ => (A *ᵥ φ) i * (A *ᵥ φ) j) μ :=
    (hobs i).integrable_mul (hobs j)
  have hq : Integrable (fun ξ => ξ i * ξ j) ν := (hν i).integrable_mul (hν j)
  have ha := (covariance_independent_noise_moment (hi i) (hi j) (hz i) (hz j) hp hq
    (hmean i) (hmean j)).2
  have hmeas : Measurable (fun φ : Y → ℝ => φ i * φ j) :=
    (measurable_pi_apply i).mul (measurable_pi_apply j)
  simp only [covariance_secondMoments, Matrix.add_apply]
  rw [integral_map hm.aemeasurable hmeas.aestronglyMeasurable]
  change (∫ p, ((A *ᵥ p.1) i + p.2 i) * ((A *ᵥ p.1) j + p.2 j) ∂(μ.prod ν)) = _
  rw [ha]
  congr 1
  simp only [mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  have hxy (x y : X) : Integrable (fun φ => A i x * φ x * (A j y * φ y)) μ :=
    ((hμ x).const_mul _).integrable_mul ((hμ y).const_mul _)
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ (fun y _ => integrable_finsetSum _ (fun x _ => hxy x y))]
  apply Finset.sum_congr rfl
  intro y _
  rw [integral_finsetSum _ (fun x _ => hxy x y)]
  apply Finset.sum_congr rfl
  intro x _
  have he (φ : X → ℝ) : A i x * φ x * (A j y * φ y) =
      (A i x * (φ x * φ y)) * A j y := by ring
  simp_rw [he, integral_mul_const, integral_const_mul, covariance_secondMoments]

end Phi44.Proofs
