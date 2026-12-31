module

public import SigmaModel.Statements.Stable.Comparison
import SigmaModel.Proofs.Stable.Covariance.Coordinates
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# Polynomial covariance from labelled monomials

`RotorPolynomialReduction`, L6501, L6503–L6507 and L6554–L6555.
-/

public section

open Finset MeasureTheory MvPolynomial ProbabilityTheory

namespace SigmaModel

noncomputable section

/-- Give each of the occurrences of a variable in a monomial its own label. -/
private def monomialOccurrences {σ : Type*} [Fintype σ] (d : σ →₀ ℕ) :
    Fin (d.sum fun _ e => e) ≃ (Σ i : σ, Fin (d i)) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sigma, Finsupp.sum_fintype]
    · simp
    · intro _
      rfl)).symm

private theorem prod_monomialOccurrences {σ M : Type*} [Fintype σ] [CommMonoid M]
    (d : σ →₀ ℕ) (f : σ → M) :
    (∏ j, f (monomialOccurrences d j).1) = d.prod (fun i e => f i ^ e) := by
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero (f i))]
  calc
    (∏ j, f (monomialOccurrences d j).1) = ∏ j : (Σ i : σ, Fin (d i)), f j.1 :=
      Fintype.prod_equiv (monomialOccurrences d) _ _ (fun _ => rfl)
    _ = ∏ i, f i ^ d i := by rw [Fintype.prod_sigma' (fun i (_ : Fin (d i)) => f i)]; simp

private def monomialValue {V : Type*} {n : ℕ} (A : Finset V) (d : (A × Fin n) →₀ ℕ)
    (ω : Config V n) : ℝ :=
  ∏ j, (ω (monomialOccurrences d j).1.1 : Amb n) (monomialOccurrences d j).1.2

private theorem spinPolynomial_sum {V : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Finset V) (p : MvPolynomial (A × Fin n) 𝕜) (ω : Config V n) :
    Bg.spinPolynomial A p ω = ∑ d ∈ p.support, p.coeff d * (monomialValue A d ω : 𝕜) := by
  rw [Bg.spinPolynomial, MvPolynomial.eval_eq]
  apply sum_congr rfl
  intro d _
  rw [monomialValue, RCLike.ofReal_prod,
    prod_monomialOccurrences d (fun i => ((ω i.1 : Amb n) i.2 : 𝕜))]
  rfl

private theorem integral_weighted_sum {Ω ι 𝕜 : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [RCLike 𝕜] (μ : Measure Ω)
    [IsFiniteMeasure μ] (s : Finset ι) (c : ι → 𝕜) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ x, ∑ i ∈ s, c i * (f i x : 𝕜) ∂μ) =
      ∑ i ∈ s, c i * ((∫ x, f i x ∂μ) : 𝕜) := by
  rw [integral_finsetSum]
  · simp only [integral_const_mul, integral_ofReal]
  · intro i hi
    exact (continuous_const.mul (RCLike.continuous_ofReal.comp (hf i hi)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem star_mul_weighted_sums {ι κ 𝕜 : Type*} [RCLike 𝕜]
    (s : Finset ι) (t : Finset κ) (c : ι → 𝕜) (d : κ → 𝕜) (f : ι → ℝ) (g : κ → ℝ) :
    star (∑ i ∈ s, c i * (f i : 𝕜)) * (∑ j ∈ t, d j * (g j : 𝕜)) =
      ∑ ij ∈ s ×ˢ t, (star (c ij.1) * d ij.2) * ((f ij.1 * g ij.2 : ℝ) : 𝕜) := by
  simp only [RCLike.star_def, map_sum, map_mul, RCLike.conj_ofReal, sum_mul, mul_sum,
    sum_product]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

private theorem covariance_weighted_sums {Ω ι κ 𝕜 : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [RCLike 𝕜]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset ι) (t : Finset κ)
    (c : ι → 𝕜) (d : κ → 𝕜) (f : ι → Ω → ℝ) (g : κ → Ω → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) (hg : ∀ j ∈ t, Continuous (g j)) :
    let F := fun x => ∑ i ∈ s, c i * (f i x : 𝕜)
    let G := fun x => ∑ j ∈ t, d j * (g j x : 𝕜)
    (∫ x, star (F x) * G x ∂μ) - star (∫ x, F x ∂μ) * (∫ x, G x ∂μ) =
      ∑ ij ∈ s ×ˢ t, (star (c ij.1) * d ij.2) * (covariance (f ij.1) (g ij.2) μ : 𝕜) := by
  dsimp only
  simp_rw [star_mul_weighted_sums s t c d (fun i => f i _) (fun j => g j _)]
  rw [integral_weighted_sum, integral_weighted_sum μ s c f hf,
    integral_weighted_sum μ t d g hg]
  · simp only [integral_ofReal]
    rw [star_mul_weighted_sums, ← sum_sub_distrib]
    apply sum_congr rfl
    intro ij hij
    obtain ⟨hi, hj⟩ := mem_product.mp hij
    have hf' := (hf _ hi).memLp_of_hasCompactSupport (μ := μ) (p := 2)
      (HasCompactSupport.of_compactSpace _)
    have hg' := (hg _ hj).memLp_of_hasCompactSupport (μ := μ) (p := 2)
      (HasCompactSupport.of_compactSpace _)
    rw [covariance_eq_sub hf' hg', RCLike.ofReal_sub, RCLike.ofReal_mul, mul_sub]
    rfl
  · intro ij hij
    exact (hf _ (mem_product.mp hij).1).mul (hg _ (mem_product.mp hij).2)

theorem RotorPolynomialReduction.proof : RotorPolynomialReduction.Stmt := by
  classical
  intro m C _ hbound n hn V _ _ g hg A B hAB 𝕜 _ p q hp hq
  let := g.isProbabilityMeasure_law (by omega : 0 < n)
  have hcont (S : Finset V) (d : (S × Fin n) →₀ ℕ) : Continuous (monomialValue S d) :=
    continuous_finsetProd _ fun j _ =>
      RotorCovariance.continuous_coordinate (V := V) (monomialOccurrences d j).1.1
        (monomialOccurrences d j).1.2
  let R := ∑ x ∈ A, ∑ y ∈ B, g.correlation n x y
  dsimp only
  simp_rw [spinPolynomial_sum]
  rw [covariance_weighted_sums (g.law n) p.support q.support p.coeff q.coeff
    (monomialValue A) (monomialValue B) (fun i _ => hcont A i) (fun j _ => hcont B j)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ ij ∈ p.support ×ˢ q.support,
        ‖p.coeff ij.1‖ * ‖q.coeff ij.2‖ * (C / (n : ℝ) * R) := by
      apply sum_le_sum
      intro ij hij
      obtain ⟨hi, hj⟩ := mem_product.mp hij
      have h := hbound n hn V g hg A B hAB _ _ ((le_totalDegree hi).trans hp)
        ((le_totalDegree hj).trans hq) (fun k => (monomialOccurrences ij.1 k).1)
        (fun k => (monomialOccurrences ij.2 k).1)
      rw [norm_mul, norm_mul, norm_star, RCLike.norm_ofReal]
      exact mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by
      change _ = C / (n : ℝ) * rotorCoeffNorm p * rotorCoeffNorm q * R
      rw [← sum_mul, sum_product]
      rw [← sum_mul_sum p.support q.support (fun i => ‖p.coeff i‖) (fun j => ‖q.coeff j‖)]
      rw [rotorCoeffNorm, rotorCoeffNorm]
      ring

end

end SigmaModel
