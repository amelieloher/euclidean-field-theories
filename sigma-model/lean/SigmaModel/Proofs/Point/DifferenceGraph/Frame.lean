module

public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Frame
public import SigmaModel.Defs.Gradient

/-! Reconstruction of the exterior tangent gradient from rotation derivatives,
as in L7431–L7435. -/

public section

open scoped InnerProductSpace

namespace SigmaModel.DifferenceGraph

open Bg

noncomputable section

variable {n : ℕ}

/-- Synthesis of a tangent vector from its rotation-frame coefficients. -/
@[expose] def synth (q : Sph n) (a : RotPlane n → ℂ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i => ∑ τ, (planeGenerator τ q i : ℂ) * a τ

private theorem analysis_bound (q : Sph n) (v : EuclideanSpace ℂ (Fin n)) :
    ∑ τ : RotPlane n, ‖∑ i, (planeGenerator τ q i : ℂ) * v i‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have h (a : Fin n → ℝ) :
      ∑ τ : RotPlane n, (∑ i, planeGenerator τ q i * a i) ^ 2 =
        ∑ i, a i ^ 2 - (∑ i, q.val i * a i) ^ 2 := by
    classical
    calc
      _ = ∑ τ : RotPlane n, ∑ i, ∑ j,
          (planeGenerator τ q i * planeGenerator τ q j) * (a i * a j) := by
        apply Finset.sum_congr rfl
        intro τ _
        rw [pow_two, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∑ i, ∑ j, ((if i = j then 1 else 0) - q.val i * q.val j) *
          (a i * a j) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_mul, Harmonics.sum_plane_products]
      _ = _ := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        have hdiag : (∑ i : Fin n, ∑ j : Fin n,
            (if i = j then (1 : ℝ) else 0) * (a i * a j)) = ∑ i, a i ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          simp [ite_mul, pow_two]
        have hprod : (∑ i : Fin n, ∑ j : Fin n, q.val i * q.val j * (a i * a j)) =
            (∑ i, q.val i * a i) ^ 2 := by
          rw [pow_two, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        rw [hdiag, hprod]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  rw [Finset.sum_add_distrib]
  simp only [← pow_two, h, PiLp.norm_sq_eq_of_L2, Complex.sq_norm, Complex.normSq_apply]
  rw [Finset.sum_add_distrib]
  simp only [pow_two]
  linarith [sq_nonneg (∑ i, q.val i * (v i).re), sq_nonneg (∑ i, q.val i * (v i).im)]

/-- The synthesis map has norm at most one, also for complex coefficients. -/
theorem synth_bound (q : Sph n) (a : RotPlane n → ℂ) :
    ‖synth q a‖ ^ 2 ≤ ∑ τ, ‖a τ‖ ^ 2 := by
  let v := synth q a
  let b : EuclideanSpace ℂ (RotPlane n) :=
    WithLp.toLp 2 fun τ => ∑ i, (planeGenerator τ q i : ℂ) * v i
  let A : EuclideanSpace ℂ (RotPlane n) := WithLp.toLp 2 a
  have he : inner ℂ A b = inner ℂ v v := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, A, b, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have hv : v i = ∑ τ, (planeGenerator τ q i : ℂ) * a τ := rfl
    rw [show (starRingEnd ℂ) (v i) = ∑ τ,
        (planeGenerator τ q i : ℂ) * (starRingEnd ℂ) (a τ) by
      rw [hv, map_sum]; simp only [map_mul, Complex.conj_ofReal]]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    ring
  have hb : ‖b‖ ≤ ‖v‖ := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2]
    exact analysis_bound q v
  have hc := norm_inner_le_norm (𝕜 := ℂ) A b
  rw [he, inner_self_eq_norm_sq_to_K, Complex.norm_pow] at hc
  change ‖(‖v‖ : ℂ)‖ ^ 2 ≤ _ at hc
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v)] at hc
  have h := hc.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg A))
  have hv : ‖v‖ ≤ ‖A‖ := by
    by_contra! hlt
    nlinarith [mul_pos (sub_pos.mpr hlt) (lt_of_le_of_lt (norm_nonneg A) hlt)]
  calc
    ‖v‖ ^ 2 ≤ ‖A‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv _
    _ = _ := PiLp.norm_sq_eq_of_L2 _ _

/-- The coefficients of the spherical gradient are recovered from the rotation derivatives. -/
theorem local_grad_synth {ι : Type*} [DecidableEq ι] (F : LocalFun ι n) (q : Config ι n)
    (x : F.sites) :
    F.grad q x = synth (q x) (fun τ =>
      fderiv ℝ F.toFun (fun y => (q y : Amb n))
        (Pi.single x (planeGenerator τ (q x : Amb n)))) := by
  classical
  let L := fderiv ℝ F.toFun (fun y => (q y : Amb n))
  have hl (τ : RotPlane n) :
      L (Pi.single x (planeGenerator τ (q x : Amb n))) =
      ∑ j, (planeGenerator τ (q x : Amb n) j : ℂ) * F.ambGrad q x j := by
    have hs (v : Amb n) : Pi.single x v =
        ∑ j, v j • Pi.single (M := fun _ : F.sites => Amb n) x
          (EuclideanSpace.single j (1 : ℝ)) := by
      ext y i : 2
      by_cases hy : y = x
      · subst y
        simp [EuclideanSpace.single, Pi.single_apply]
      · simp [Pi.single_eq_of_ne hy]
    rw [hs, map_sum]
    simp only [LocalFun.ambGrad, x.property, dite_true, L, map_smul, Complex.real_smul]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    congr 1
    funext y
    by_cases hy : y = x
    · subst y
      simp
    · simp only [Pi.single, Function.update, dite_eq_right hy, Pi.zero_apply]
  ext i
  change F.ambGrad q x i - ((q x : Amb n) i : ℂ) *
      ∑ j, ((q x : Amb n) j : ℂ) * F.ambGrad q x j =
    ∑ τ, (planeGenerator τ (q x : Amb n) i : ℂ) *
      L (Pi.single x (planeGenerator τ (q x : Amb n)))
  simp_rw [hl, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Harmonics.sum_plane_products, Complex.ofReal_sub, Complex.ofReal_mul]
  simp only [sub_mul, Finset.sum_sub_distrib]
  simp [apply_ite]

end

end SigmaModel.DifferenceGraph
