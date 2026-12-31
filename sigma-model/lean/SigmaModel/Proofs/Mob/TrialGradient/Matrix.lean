module

public import SigmaModel.Proofs.Mob.TrialGradient.Energy
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation

/-! Scalar contractions of the direction Gram matrix, L5533–L5539. -/

public section

open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace SigmaModel.MobTrialGradientProof

open Matrix

noncomputable section

theorem entry_le_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |A i j| ≤ ‖A‖ := by
  let v := EuclideanSpace.single j (1:ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  have h := A.l2_opNorm_mulVec v
  rw [hv, mul_one] at h
  let w : Amb n := WithLp.toLp 2 (A.mulVec v.ofLp)
  have hw : w i = A i j := by
    change (A.mulVec v.ofLp) i = _
    simp [v, EuclideanSpace.single, Matrix.col]
  have h' := PiLp.norm_apply_le w i
  rw [hw, Real.norm_eq_abs] at h'
  exact h'.trans h

theorem projection_diag {n : ℕ} (e : Amb n) (i : Fin n) :
    mobProjection e i i = 1 - (e i)^2 := by
  simp [mobProjection, Matrix.vecMulVec_apply, pow_two]

theorem gram_diag_error {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (e v : Amb n)
    (he : ‖e‖ ≤ 1) (hv : ‖v‖ ≤ 1) (i : Fin n) :
    |G i i - mobProjection v i i| ≤ ‖G - mobProjection e‖ + 2 * ‖e-v‖ := by
  have h := entry_le_norm (G - mobProjection e) i i
  rw [Matrix.sub_apply] at h
  have h1 : |e i| ≤ 1 := (show |e i| ≤ ‖e‖ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le e i).trans he
  have h2 : |v i| ≤ 1 := (show |v i| ≤ ‖v‖ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i).trans hv
  have h3 : |e i - v i| ≤ ‖e-v‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (e-v) i
  have h4 : |mobProjection e i i - mobProjection v i i| ≤ 2*‖e-v‖ := by
    rw [projection_diag, projection_diag, show 1 - e i ^ 2 - (1 - v i ^ 2) =
      -(e i-v i)*(e i+v i) by ring, abs_mul, abs_neg]
    have hh := (abs_add_le (e i) (v i)).trans (show |e i| + |v i| ≤ 2 by linarith)
    nlinarith [mul_le_mul h3 hh (abs_nonneg _) (norm_nonneg (e-v))]
  exact (abs_sub_le (G i i) (mobProjection e i i) (mobProjection v i i)).trans
    (add_le_add h h4)

theorem rotation_sq {n : ℕ} (hn : 0 < n) (e : Amb n) (he : ‖e‖ = 1) :
    ‖toEuclideanLin (mobTrialRotation e) e‖^2 =
      mobProjection e ⟨0,hn⟩ ⟨0,hn⟩ := by
  classical
  let i : Fin n := ⟨0,hn⟩
  let v : Amb n := EuclideanSpace.single i 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hve : inner ℝ v e = e i := by simp [v, EuclideanSpace.inner_single_left]
  have hdot (u w : Amb n) : (u : Fin n → ℝ) ⬝ᵥ (w : Fin n → ℝ) = inner ℝ u w := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hv' : (WithLp.toLp 2 (fun j : Fin n => if j.val = 0 then (1:ℝ) else 0)) = v := by
    apply PiLp.ext
    intro j
    by_cases hj : j = i
    · subst j
      simp [v,i]
    · have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [v, hj, hj']
  have hrot : toEuclideanLin (mobTrialRotation e) e = v - (e i) • e := by
    unfold mobTrialRotation
    rw [hv']
    change WithLp.toLp 2 ((vecMulVec v e - vecMulVec e v).mulVec e.ofLp) = _
    rw [sub_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, hdot, hdot,
      real_inner_self_eq_norm_sq, he, one_pow, hve]
    simp [WithLp.toLp_sub, WithLp.toLp_smul, op_smul_eq_smul]
  rw [hrot, projection_diag, norm_sub_sq_real, norm_smul, he, hv, mul_one,
    real_inner_smul_right, hve, Real.norm_eq_abs, sq_abs]
  ring

theorem continuous_mobGram {ι : Type} [Fintype ι] {n : ℕ}
    (t : ℝ) (y : (ι → Amb n) → Amb n) (hy : ContDiff ℝ Bg.FiniteGap.SmoothOrder y) :
    Continuous (mobGram t y) := by
  have hj : Continuous (mobJacobian y) := by
    apply continuous_matrix
    intro i a
    let f := fun u => y u i
    let l := EuclideanSpace.proj (𝕜 := ℝ) i
    have hf : ContDiff ℝ Bg.FiniteGap.SmoothOrder f := l.contDiff.comp hy
    have hh := Bg.Codifferential.continuous_frameDeriv hf a
    have he (q : Config ι n) : mobJacobian y q i a =
        Bg.Codifferential.frameDeriv f q a := by
      unfold Bg.Codifferential.frameDeriv
      have h := l.hasFDerivAt.comp (ambient q)
        (hy.differentiable (by simp) _).hasFDerivAt
      rw [show fderiv ℝ f (ambient q) = _ from h.fderiv]
      rfl
    exact hh.congr (fun q => (he q).symm)
  have hI : Continuous (mobDirectionAdjoint t y) := by
    unfold mobDirectionAdjoint
    exact (continuous_const (y := Real.sqrt (t * Fintype.card ι))).smul hj.matrix_transpose
  exact hI.matrix_transpose.matrix_mul hI

end

end SigmaModel.MobTrialGradientProof
