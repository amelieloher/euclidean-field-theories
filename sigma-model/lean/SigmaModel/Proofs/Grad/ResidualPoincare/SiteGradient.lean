module

public import SigmaModel.Defs.Grad.Metric
public import SigmaModel.Proofs.Grad.ResidualPoincare.Cutoff
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# GradResidualPoincare: the site gradient (P2:L3499–3503, L3597–3599)

The squared derivative of a test along the tangent image of a bounded linear map is controlled
by the site gradient, and the total site gradient is again a smooth test.
-/

public section

namespace SigmaModel.GradResidualPoincare

open SigmaModel.Compact SigmaModel.Grad Filter Set
open scoped Topology

variable {X : Type*} [Fintype X] {n : ℕ}

/-- The squared derivatives along the images of a coordinate basis are bounded by the site
gradient, if the linear map takes tangent values at the site. -/
theorem sum_sq_derivative_le [DecidableEq X] {d : ℕ} (f : Config X n → ℝ) (q : Config X n)
    (x : X) (A : Amb d →ₗ[ℝ] Amb n) (hA : ∀ v, inner ℝ (q x : Amb n) (A v) = 0)
    {K : ℝ} (hK : ∀ v, ‖A v‖ ≤ K * ‖v‖) :
    ∑ k : Fin d, (derivative f q (Pi.single x (A (EuclideanSpace.single k 1))))^2 ≤
      K^2 * siteDerivativeSq f q x := by
  set ℓ : Amb n →ₗ[ℝ] ℝ := (derivative f q).toLinearMap ∘ₗ
    LinearMap.single ℝ (fun _ : X => Amb n) x with hℓ
  have hℓa : ∀ v, ℓ v = derivative f q (Pi.single x v) := fun v => rfl
  set a : Fin d → ℝ := fun k => ℓ (A (EuclideanSpace.single k 1)) with ha
  set S : ℝ := ∑ k, a k ^ 2 with hS
  set Q : ℝ := siteDerivativeSq f q x with hQ
  change S ≤ K^2 * Q
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set w : Amb d := WithLp.toLp 2 a with hw
  have hwsum : w = ∑ k, a k • EuclideanSpace.single k (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w]
    simp [hw]
  have hwn : ‖w‖^2 = S := by
    rw [EuclideanSpace.real_norm_sq_eq]
  have hℓw : ℓ (A w) = S := by
    rw [hwsum, map_sum, map_sum, hS]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, pow_two]
  set v := A w with hv
  have hsum : v = ∑ j, v j • Bg.spinProj (q x : Amb n) (EuclideanSpace.single j 1) := by
    have h1 : ∑ j, v j • EuclideanSpace.single j (1 : ℝ) = v := by
      conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
      simp
    have h2 : ∑ j, v j * inner ℝ (q x : Amb n) (EuclideanSpace.single j (1 : ℝ)) = 0 := by
      have := congrArg (fun u => inner ℝ (q x : Amb n) u) h1
      simp only [inner_sum, real_inner_smul_right] at this
      rw [this, hv, hA]
    simp only [Bg.spinProj, smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [h1, h2, zero_smul, sub_zero]
  have hℓv : ℓ v = ∑ j, v j * ℓ (Bg.spinProj (q x : Amb n) (EuclideanSpace.single j 1)) := by
    conv_lhs => rw [hsum]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  have hcs : (ℓ v)^2 ≤ ‖v‖^2 * Q := by
    rw [hℓv, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hvn : ‖v‖^2 ≤ K^2 * S := by
    rw [← hwn, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hK w) 2
  have hSS : S * S ≤ (K^2 * Q) * S := by
    have h := hcs.trans (mul_le_mul_of_nonneg_right hvn hQ0)
    rw [hℓw] at h
    nlinarith [h]
  rcases hS0.eq_or_lt with h | h
  · rw [← h]
    positivity
  · exact le_of_mul_le_mul_right hSS h

/-- The total site gradient of a smooth test is a smooth test. -/
theorem contDiffOn_sum_siteDerivativeSq [DecidableEq X] (f : Config X n → ℝ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart Set.univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (normalizedExtension (fun q => ∑ x, siteDerivativeSq f q x))
      (ambientChart Set.univ) := by
  have hU : IsOpen (ambientChart (Set.univ : Set (Config X n))) :=
    CompactLocalCentres.isOpen_ambientChart _ isOpen_univ
  intro v hv
  refine ContDiffAt.contDiffWithinAt ?_
  have hnz : ∀ x, v x ≠ 0 := hv.1
  let H : (X → Amb n) → (X → Amb n) := fun w x => hat (w x)
  have hH : ContDiffAt ℝ (⊤ : ℕ∞) H v := contDiffAt_pi.mpr fun x => contDiffAt_hat_apply hnz x
  have hHv : H v ∈ ambientChart (Set.univ : Set (Config X n)) :=
    CompactLocalCentres.ambientChart_coe _ (fun x => unitSpin (v x) (hnz x)) trivial
  have hD : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (normalizedExtension f)) (H v) :=
    (hf.fderiv_of_isOpen hU (by exact_mod_cast le_refl (⊤ : ℕ∞))).contDiffAt (hU.mem_nhds hHv)
  have hD' : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => fderiv ℝ (normalizedExtension f) (H w)) v :=
    ContDiffAt.comp (g := fderiv ℝ (normalizedExtension f)) (f := H) v hD hH
  have hP : ∀ (x : X) (j : Fin n), ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : X → Amb n => (Pi.single x (Bg.spinProj (hat (w x))
        (EuclideanSpace.single j 1)) : X → Amb n)) v := by
    intro x j
    have hh := contDiffAt_hat_apply hnz x
    have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : X → Amb n => Bg.spinProj (hat (w x))
        (EuclideanSpace.single j 1)) v := by
      unfold Bg.spinProj
      exact contDiffAt_const.sub ((hh.inner ℝ contDiffAt_const).smul hh)
    exact (ContinuousLinearMap.single ℝ (fun _ : X => Amb n) x).contDiff.contDiffAt.comp v hp
  have hsum : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : X → Amb n => ∑ x, ∑ j : Fin n,
      (fderiv ℝ (normalizedExtension f) (H w) (Pi.single x (Bg.spinProj (hat (w x))
        (EuclideanSpace.single j 1))))^2) v :=
    ContDiffAt.sum fun x _ => ContDiffAt.sum fun j _ => (hD'.clm_apply (hP x j)).pow 2
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hv] with w hw
  unfold normalizedExtension
  rw [dite_eq_left hw.1]
  rfl

end SigmaModel.GradResidualPoincare
