module

public import SigmaModel.Statements.Bg.Sphere.Basic
public import SigmaModel.Defs.Grad.Cost

/-!
# Spin derivatives of complex tests

General facts used for `GradHistoryBlock` (P2:L3529–3551): the squared gradient of a complex test
at one site is a sum over the projected coordinate directions, and it controls the derivative
along every tangent velocity.
-/

public section

open SigmaModel.Compact SigmaModel.Grad

namespace SigmaModel.GradHistoryBlock

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

/-- The `j`-th projected coordinate direction at the spin of the site `x`. -/
@[expose] noncomputable def spinDir (q : Config X n) (x : X) (j : Fin n) : X → Amb n :=
  Pi.single x (Bg.spinProj (q x : Amb n) (EuclideanSpace.single j 1))

omit [Fintype X] in
theorem tangent_spinDir (q : Config X n) (x : X) (j : Fin n) : Tangent q (spinDir q x j) := by
  intro y
  by_cases h : y = x
  · subst h
    have h1 : ‖(q y : Amb n)‖ = 1 := by simp
    rw [spinDir, Pi.single_eq_same, Bg.spinProj, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, h1]
    ring
  · rw [spinDir, Pi.single_eq_of_ne h, inner_zero_right]

theorem countSq_spinDir_le (q : Config X n) (x : X) (j : Fin n) :
    countSq (spinDir q x j) ≤ 1 := by
  have h1 : ‖(q x : Amb n)‖ = 1 := by simp
  have h2 : ‖Bg.spinProj (q x : Amb n) (EuclideanSpace.single j 1)‖ ^ 2 ≤ 1 := by
    have h3 : inner ℝ (EuclideanSpace.single j (1 : ℝ)) (q x : Amb n) = (q x : Amb n) j := by
      rw [EuclideanSpace.inner_single_left]
      simp
    rw [Bg.spinProj, norm_sub_sq_real, inner_smul_right, norm_smul, h1, mul_one,
      Real.norm_eq_abs, sq_abs, real_inner_comm (EuclideanSpace.single j (1 : ℝ)), h3,
      PiLp.norm_single, norm_one, one_pow]
    nlinarith [sq_nonneg ((q x : Amb n) j)]
  refine le_of_eq_of_le ?_ h2
  rw [countSq, Finset.sum_eq_single x]
  · rw [spinDir, Pi.single_eq_same]
  · intro y _ hy
    rw [spinDir, Pi.single_eq_of_ne hy, norm_zero, zero_pow two_ne_zero]
  · simp

/-- The squared site gradient of a differentiable complex test. -/
theorem complexSiteSq_eq (g : Config X n → ℂ) (q : Config X n) (x : X)
    (h : DifferentiableAt ℝ (normalizedExtension g) (Bg.ambientConfig q)) :
    complexSiteSq g q x =
      ∑ j, ‖fderiv ℝ (normalizedExtension g) (Bg.ambientConfig q) (spinDir q x j)‖ ^ 2 := by
  have hcomp (L : ℂ →L[ℝ] ℝ) (v : X → Amb n) :
      derivative (fun q => L (g q)) q v =
        L (fderiv ℝ (normalizedExtension g) (Bg.ambientConfig q) v) := by
    have he : normalizedExtension (fun q => L (g q)) = L ∘ normalizedExtension g := by
      funext v
      unfold normalizedExtension
      rw [Function.comp_apply]
      split_ifs
      · rfl
      · exact (map_zero L).symm
    unfold derivative
    rw [he, (L.hasFDerivAt.comp _ h.hasFDerivAt).fderiv]
    rfl
  have hre := hcomp Complex.reCLM
  have him := hcomp Complex.imCLM
  simp only [Complex.reCLM_apply] at hre
  simp only [Complex.imCLM_apply] at him
  unfold complexSiteSq siteDerivativeSq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hre, him, Complex.sq_norm, Complex.normSq_apply, ← pow_two, ← pow_two]
  rfl

/-- A linear map along a tangent velocity supported on a set of sites is bounded by the velocity
and the values on the projected coordinate directions of those sites. -/
theorem norm_sq_apply_le (L : (X → Amb n) →L[ℝ] ℂ) (q : Config X n) (S : Finset X)
    (w : X → Amb n) (hw : Tangent q w) (hS : ∀ x ∉ S, w x = 0) :
    ‖L w‖ ^ 2 ≤ (∑ x ∈ S, ‖w x‖ ^ 2) * ∑ x ∈ S, ∑ j, ‖L (spinDir q x j)‖ ^ 2 := by
  set σ := fun x => ∑ j, ‖L (spinDir q x j)‖ ^ 2 with hσ
  have hσ0 (x : X) : 0 ≤ σ x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsite (x : X) : ‖L (Pi.single x (w x))‖ ≤ ‖w x‖ * Real.sqrt (σ x) := by
    have hexp : w x =
        ∑ j, (w x) j • Bg.spinProj (q x : Amb n) (EuclideanSpace.single j 1) := by
      have h1 : ∑ j, (w x) j • EuclideanSpace.single j (1 : ℝ) = w x := by
        conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (w x)]
        simp
      simp only [Bg.spinProj, smul_sub, smul_smul]
      rw [Finset.sum_sub_distrib, h1, ← Finset.sum_smul]
      have h2 : ∑ j, (w x) j * inner ℝ (q x : Amb n) (EuclideanSpace.single j (1 : ℝ)) =
          inner ℝ (q x : Amb n) (w x) := by
        conv_rhs => rw [← h1]
        rw [inner_sum]
        exact Finset.sum_congr rfl fun j _ => (inner_smul_right _ _ _).symm
      rw [h2, hw x, zero_smul, sub_zero]
    have h3 : Pi.single x (w x) = ∑ j, (w x) j • spinDir q x j := by
      conv_lhs => rw [hexp]
      change LinearMap.single ℝ (fun _ : X => Amb n) x (∑ j, _) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
    rw [h3, map_sum, EuclideanSpace.norm_eq]
    refine (norm_sum_le _ _).trans ?_
    simp only [map_smul, norm_smul]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hwS : w = ∑ x ∈ S, Pi.single x (w x) := by
    conv_lhs => rw [← Finset.univ_sum_single w]
    exact (Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by
      rw [hS x hx, Pi.single_zero]).symm
  have h4 : ‖L w‖ ≤ ∑ x ∈ S, ‖w x‖ * Real.sqrt (σ x) := by
    conv_lhs => rw [hwS, map_sum]
    exact norm_sum_le_of_le _ fun x _ => hsite x
  refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ?_
  refine (Finset.sum_mul_sq_le_sq_mul_sq S _ _).trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hσ0 x)

end SigmaModel.GradHistoryBlock

end
