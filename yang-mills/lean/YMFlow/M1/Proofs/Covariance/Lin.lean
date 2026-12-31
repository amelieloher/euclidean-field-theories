module

public import YMFlow.M1.Proofs.Covariance.GField
import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc10

/-!
# Covariance: the law of a finite linear combination of the coordinates of a Gaussian field
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open MeasureTheory ProbabilityTheory YMFlow
open scoped Matrix

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- A finite linear combination of the coordinates is a centred real Gaussian variable, and its
variance is the quadratic form of the covariance (version with `Fin l`). -/
theorem lin_law_fin [IsProbabilityMeasure P] {Y : Ω → Field ℤ (Lie N)} {Γ}
    (hY : IsCentredGaussianField P Y Γ) {l : ℕ} (es : Fin l → Link ℤ) (as : Fin l → LieIdx N)
    (c : Fin l → ℝ) :
    0 ≤ ∑ k, ∑ k', c k * c k' * Γ (es k, as k) (es k', as k') ∧
    P.map (fun ω => ∑ k, c k * Lib.Misc.yc Y (es k) (as k) ω) =
      gaussianReal 0 (∑ k, ∑ k', c k * c k' * Γ (es k, as k) (es k', as k')).toNNReal := by
  classical
  obtain ⟨hpsd, hlaw⟩ := hY.2 l es
  set w : EuclideanSpace ℝ (Fin l × LieIdx N) :=
    WithLp.toLp 2 (fun q => if as q.1 = q.2 then c q.1 else 0) with hw
  have hv : w ⬝ᵥ (covMatGen Γ es) *ᵥ w =
      ∑ k, ∑ k', c k * c k' * Γ (es k, as k) (es k', as k') := by
    simp only [dotProduct, Matrix.mulVec, covMatGen, hw, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ∀ (f : LieIdx N → ℝ), ∑ a, (if as k = a then c k else 0) * f a = c k * f (as k) := by
      intro f
      simp [ite_mul, Finset.sum_ite_eq]
    have h2 : ∀ (a : LieIdx N), ∑ k', ∑ a', Γ (es k, a) (es k', a') * (if as k' = a' then c k' else 0) =
        ∑ k', c k' * Γ (es k, a) (es k', as k') := by
      intro a
      refine Finset.sum_congr rfl fun k' _ => ?_
      simp [Finset.sum_ite_eq, mul_comm]
    simp only [h2]
    rw [h1 (fun a => ∑ k', c k' * Γ (es k, a) (es k', as k')), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k' _ => by ring
  have hnn : 0 ≤ w ⬝ᵥ (covMatGen Γ es) *ᵥ w := by
    have := hpsd.dotProduct_mulVec_nonneg w
    simpa using this
  rw [hv] at hnn
  refine ⟨hnn, ?_⟩
  have hm := Lib.Misc.measurable_coordVecC hY.1 es
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin l × LieIdx N)) := innerSL ℝ w
  have hfun : (fun ω => ∑ k, c k * Lib.Misc.yc Y (es k) (as k) ω) = L ∘ fun ω => coordVec (Y ω) es := by
    funext ω
    simp only [Function.comp, L, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, hw, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [coordVec, Lib.Misc.yc, mul_ite, mul_zero]
    rw [Finset.sum_eq_single (as k)]
    · simp [mul_comm]
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  rw [hfun, ← Measure.map_map L.continuous.measurable hm, hlaw,
    IsGaussian.map_eq_gaussianReal L]
  have hmean : (multivariateGaussian 0 (covMatGen Γ es))[L] = 0 := by
    have : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin l × LieIdx N)) (covMatGen Γ es))[L] =
        L (∫ x, x ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin l × LieIdx N)) (covMatGen Γ es))) :=
      L.integral_comp_id_comm IsGaussian.integrable_id
    rw [this, integral_id_multivariateGaussian, map_zero]
  have hvar : Var[L; multivariateGaussian 0 (covMatGen Γ es)] = w ⬝ᵥ (covMatGen Γ es) *ᵥ w := by
    rw [← covarianceBilin_multivariateGaussian hpsd]
    rw [covarianceBilin_self IsGaussian.memLp_two_id]
    rfl
  rw [hmean, hvar, hv]

/-- The same for an arbitrary finite index set. -/
theorem lin_law [IsProbabilityMeasure P] {Y : Ω → Field ℤ (Lie N)} {Γ}
    (hY : IsCentredGaussianField P Y Γ) {J : Type} [Fintype J] (es : J → Link ℤ)
    (as : J → LieIdx N) (c : J → ℝ) :
    0 ≤ ∑ j, ∑ j', c j * c j' * Γ (es j, as j) (es j', as j') ∧
    P.map (fun ω => ∑ j, c j * Lib.Misc.yc Y (es j) (as j) ω) =
      gaussianReal 0 (∑ j, ∑ j', c j * c j' * Γ (es j, as j) (es j', as j')).toNNReal := by
  classical
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  have h := lin_law_fin hY (fun k => es (e.symm k)) (fun k => as (e.symm k)) (fun k => c (e.symm k))
  have e1 : ∀ f : J → ℝ, ∑ k, f (e.symm k) = ∑ j, f j := fun f => Equiv.sum_comp e.symm f
  have e2 : (∑ k, ∑ k', c (e.symm k) * c (e.symm k') *
      Γ (es (e.symm k), as (e.symm k)) (es (e.symm k'), as (e.symm k'))) =
      ∑ j, ∑ j', c j * c j' * Γ (es j, as j) (es j', as j') := by
    rw [← e1 (fun j => ∑ j', c j * c j' * Γ (es j, as j) (es j', as j'))]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact e1 (fun j' => c (e.symm k) * c j' * Γ (es (e.symm k), as (e.symm k)) (es j', as j'))
  rw [e2] at h
  refine ⟨h.1, ?_⟩
  rw [← h.2]
  congr 1
  funext ω
  exact (e1 (fun j => c j * Lib.Misc.yc Y (es j) (as j) ω)).symm

end YMFlow.M1.Covariance
