module

public import Phi44Eps.Statements.S16.Facts
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S9.Chain.Coarse
import Phi44Eps.Proofs.S16.Windows.Bounds
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances

/-!
# The algebra of the windows `D_{s,R}` on a torus

Paper `paper/phi44eps.tex`, lines 5994–5997 and 6305. All matrices `D_{s,R}` on a torus are convolution operators, so they commute, and a product of commuting positive semidefinite
matrices is positive semidefinite. Consequences, for `s < s' ≤ R`: the covariance `D_{s',R}(1 - D_{s',R} D_{s,R}⁻¹)` of e.obs.backward is positive semidefinite, and the covariance of
`ζ̂` in e.obs.hatzeta is `Σ_R D_{ρ,R} Σ_ρ⁻¹ ≤ 2 d_ρ Σ_R` for `ρ ≥ 2s₀`.
-/

public section

open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs.ObsLaws

/-! ### Commuting matrices -/

section General

variable {X : Type*} [Fintype X] [DecidableEq X]

open scoped Matrix.Norms.L2Operator in
theorem posSemidef_mul_of_commute {A B : Matrix X X ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) (h : Commute A B) : (A * B).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.1 (h.mul_nonneg (Matrix.nonneg_iff_posSemidef.2 hA) (Matrix.nonneg_iff_posSemidef.2 hB))

theorem commute_inv {A B : Matrix X X ℝ} (hA : IsUnit A.det) (h : Commute A B) : Commute A⁻¹ B := by
  change A⁻¹ * B = B * A⁻¹
  calc A⁻¹ * B = A⁻¹ * (B * A) * A⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_assoc B, Matrix.mul_nonsing_inv _ hA, Matrix.mul_one]
    _ = B * A⁻¹ := by rw [← h.eq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul]

theorem isUnit_det {A : Matrix X X ℝ} (hA : A.PosDef) : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).1 hA.isUnit

/-- `Q (1 - Q T⁻¹) = Q P T⁻¹` if `T = P + Q`. -/
theorem mul_one_sub {P Q T : Matrix X X ℝ} (hT : IsUnit T.det) (h : T = P + Q) : Q * (1 - Q * T⁻¹) = Q * P * T⁻¹ := by
  have h1 : (1 : Matrix X X ℝ) - Q * T⁻¹ = P * T⁻¹ := by
    rw [← Matrix.mul_nonsing_inv _ hT, ← Matrix.sub_mul]
    congr 1
    rw [h]
    abel
  rw [h1, Matrix.mul_assoc]

theorem conj_eq {P Q T : Matrix X X ℝ} (hP : IsUnit P.det) (hT : IsUnit T.det) (h : T = P + Q) (hPQ : Commute P Q) (hPs : Pᵀ = P) (hTs : Tᵀ = T) :
    T * P⁻¹ * (Q * (1 - Q * T⁻¹)) * (T * P⁻¹)ᵀ = T * Q * P⁻¹ := by
  have hPT : Commute P T := h ▸ (Commute.refl P).add_right hPQ
  have h1 : Commute P⁻¹ Q := commute_inv hP hPQ
  have h2 : Commute P⁻¹ T := commute_inv hP hPT
  rw [mul_one_sub hT h, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hPs, hTs, h2.eq]
  calc T * P⁻¹ * (Q * P * T⁻¹) * (T * P⁻¹) = T * (P⁻¹ * Q) * P * (T⁻¹ * T) * P⁻¹ := by simp only [Matrix.mul_assoc]
    _ = T * Q * (P⁻¹ * P) * P⁻¹ := by rw [Matrix.nonsing_inv_mul _ hT, h1.eq]; simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = T * Q * P⁻¹ := by rw [Matrix.nonsing_inv_mul _ hP, Matrix.mul_one]

theorem inv_smul_smul {P : Matrix X X ℝ} (hP : IsUnit P.det) {θ : ℝ} (hθ : θ ≠ 0) : (θ⁻¹ • P)⁻¹ = θ • P⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hθ, one_smul, Matrix.mul_nonsing_inv _ hP])

/-- If `Q ≤ q (P + Q)` with `0 ≤ q ≤ 1/2`, then `(P + Q) Q P⁻¹ ≤ 2q (P + Q)`, for commuting positive matrices. -/
theorem posSemidef_hat {P Q T : Matrix X X ℝ} (hP : P.PosDef) (hT : T.PosSemidef) (h : T = P + Q) (hPQ : Commute P Q) {q : ℝ} (hq : 0 ≤ q) (hq2 : q ≤ 1 / 2)
    (hQ : (q • T - Q).PosSemidef) : ((2 * q) • T - T * Q * P⁻¹).PosSemidef := by
  have hu := isUnit_det hP
  have hPT : Commute P T := h ▸ (Commute.refl P).add_right hPQ
  have hTQ : Commute T Q := h ▸ hPQ.add_left (Commute.refl Q)
  have h1 : ((2 * q) • P - Q).PosSemidef := by
    have h2 : (2 * q) • P - Q = (1 - q)⁻¹ • ((q • T - Q) + (q * (1 - 2 * q)) • P) := by
      have h3 : 1 - q ≠ 0 := by linarith
      rw [h]
      ext x y
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      field_simp
      ring
    rw [h2]
    exact (hQ.add (hP.posSemidef.smul (mul_nonneg hq (by linarith)))).smul (inv_nonneg.2 (by linarith))
  have hTP : Commute T P⁻¹ := (commute_inv hu hPT).symm
  have h4 : (T * P⁻¹).PosSemidef := posSemidef_mul_of_commute hT hP.inv.posSemidef hTP
  have h5 : Commute (T * P⁻¹) ((2 * q) • P - Q) :=
    Commute.sub_right ((hPT.symm.mul_left (commute_inv hu (Commute.refl P))).smul_right _) (hTQ.mul_left (commute_inv hu hPQ))
  have h6 : (2 * q) • T - T * Q * P⁻¹ = T * P⁻¹ * ((2 * q) • P - Q) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc T P⁻¹ P, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, Matrix.mul_assoc T Q, Matrix.mul_assoc T P⁻¹, (commute_inv hu hPQ).eq]
  rw [h6]
  exact posSemidef_mul_of_commute h4 h1 h5

end General

/-! ### The windows -/

section Window

variable {N : ℕ} [NeZero N] {ε : ℝ}

theorem commute_window (s s' : ℝ) (R R' : ℝ≥0∞) : Commute (torusWindowMatrix N ε s R) (torusWindowMatrix N ε s' R') :=
  Matrix.circulant_mul_comm (torusWindowKernel N ε s R) (torusWindowKernel N ε s' R')

theorem window_self {t : ℝ} (ht : 0 < t) : torusWindowMatrix N ε t (.ofReal t) = 0 := by
  funext x y
  rw [torusWindowMatrix, torusWindowKernel_ofReal N ε t ht, sub_self]
  rfl

theorem posSemidef_window {s : ℝ} {R : ℝ≥0∞} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hs : 0 < s) (hR : .ofReal s ≤ R) : (torusWindowMatrix N ε s R).PosSemidef := by
  rcases hR.lt_or_eq with h | h
  · exact (ObsEnergy.torusWindowMatrix_posDef hε (by linarith) hs h).posSemidef
  · rw [← h, window_self hs]
    exact Matrix.PosSemidef.zero

/-- The covariance of e.obs.backward is positive semidefinite. -/
theorem posSemidef_backward {s s' : ℝ} {R : ℝ≥0∞} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hs : 0 < s) (hss : s < s') (hR : .ofReal s' ≤ R) :
    (torusWindowMatrix N ε s' R * (1 - torusWindowMatrix N ε s' R * (torusWindowMatrix N ε s R)⁻¹)).PosSemidef := by
  have hs' := hs.trans hss
  have hlt : ENNReal.ofReal s < ENNReal.ofReal s' := (ENNReal.ofReal_lt_ofReal_iff hs').2 hss
  have hT := ObsEnergy.torusWindowMatrix_posDef (N := N) hε (by linarith) hs (hlt.trans_le hR)
  have hu := isUnit_det hT
  rw [mul_one_sub hu (Chain.window_add ε s hs' R)]
  refine posSemidef_mul_of_commute (posSemidef_mul_of_commute (posSemidef_window hε hε1 hs' hR) (posSemidef_window hε hε1 hs hlt.le) (commute_window _ _ _ _)) hT.inv.posSemidef ?_
  exact ((commute_inv hu (commute_window _ _ _ _)).mul_right (commute_inv hu (commute_window _ _ _ _))).symm

end Window

/-! ### The noise `ζ̂` -/

private theorem d_eq (M : ObsModel) (h0 : 0 < M.s₀) {ρ : ℝ} (hρ : 0 < ρ) : (M.s₀ / ρ) ^ M.α * M.θ = M.d ρ := by
  change (M.s₀ / ρ) ^ M.α * (M.s₀ ^ (-M.α) / _) = ρ ^ (-M.α) / _
  rw [Real.div_rpow h0.le hρ.le, Real.rpow_neg h0.le, Real.rpow_neg hρ.le]
  have h1 := (Real.rpow_pos_of_pos h0 M.α).ne'
  have h2 := (Real.rpow_pos_of_pos hρ M.α).ne'
  field_simp

theorem θ_pos {M : ObsModel} (hM : M.IsAdmissible) : 0 < M.θ :=
  div_pos (Real.rpow_pos_of_pos hM.s₀_pos _) (Real.Gamma_pos_of_pos (by unfold alphaExp; linarith [hM.ε_le]))

/-- The covariance of `ζ̂` (line 6305). -/
theorem hatNoise_cov {M : ObsModel} (hM : M.IsAdmissible) {R : ℝ≥0∞} {ρ : ℝ} (hρ : 2 * M.s₀ ≤ ρ) (hR : .ofReal ρ < R) :
    let A : M.Mat := M.mobility R * (M.mobility (.ofReal ρ))⁻¹
    A * (M.window ρ R * (1 - M.window ρ R * (M.window M.s₀ R)⁻¹)) * Aᵀ = M.mobility R * M.window ρ R * (M.mobility (.ofReal ρ))⁻¹ ∧
      M.mobility R * M.window ρ R * (M.mobility (.ofReal ρ))⁻¹ ≤ (2 * M.d ρ) • M.mobility R := by
  have h0 := hM.s₀_pos
  have hsρ : M.s₀ < ρ := by linarith
  have hρ0 : 0 < ρ := h0.trans hsρ
  have hθ := θ_pos hM
  have hε1 : M.ε < 1 := by linarith [hM.ε_le]
  have hlt : ENNReal.ofReal M.s₀ < ENNReal.ofReal ρ := (ENNReal.ofReal_lt_ofReal_iff hρ0).2 hsρ
  have hP : (M.window M.s₀ (.ofReal ρ)).PosDef := ObsEnergy.torusWindowMatrix_posDef hM.ε_nonneg hε1 h0 hlt
  have hT : (M.window M.s₀ R).PosDef := ObsEnergy.torusWindowMatrix_posDef hM.ε_nonneg hε1 h0 (hlt.trans hR)
  have hadd : M.window M.s₀ R = M.window M.s₀ (.ofReal ρ) + M.window ρ R := Chain.window_add M.ε M.s₀ hρ0 R
  have hPQ : Commute (M.window M.s₀ (.ofReal ρ)) (M.window ρ R) := commute_window _ _ _ _
  have hPu := isUnit_det hP
  have hA : M.mobility R * (M.mobility (.ofReal ρ))⁻¹ = M.window M.s₀ R * (M.window M.s₀ (.ofReal ρ))⁻¹ := by
    rw [ObsModel.mobility, ObsModel.mobility, inv_smul_smul hPu hθ.ne', Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hθ.ne', one_smul]
  have hB : M.mobility R * M.window ρ R * (M.mobility (.ofReal ρ))⁻¹ = M.window M.s₀ R * M.window ρ R * (M.window M.s₀ (.ofReal ρ))⁻¹ := by
    rw [ObsModel.mobility, ObsModel.mobility, inv_smul_smul hPu hθ.ne', Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hθ.ne', one_smul]
  have hsymm {S : M.Mat} (hS : S.PosDef) : Sᵀ = S := by simpa using hS.isHermitian.eq
  refine ⟨?_, ?_⟩
  · rw [hA, hB]
    exact conj_eq hPu (isUnit_det hT) hadd hPQ (hsymm hP) (hsymm hT)
  · rw [hB, Matrix.le_iff, ObsModel.mobility, smul_smul]
    have hα : 1 ≤ M.α := by
      change 1 ≤ (3 + M.ε) / 2
      linarith [hM.ε_nonneg]
    have hq : (M.s₀ / ρ) ^ M.α ≤ 1 / 2 := by
      have h1 : M.s₀ / ρ ≤ 1 / 2 := by
        rw [div_le_iff₀ hρ0]
        linarith
      exact (Real.rpow_le_rpow_of_exponent_ge (div_pos h0 hρ0) (h1.trans (by norm_num)) hα).trans (by rwa [Real.rpow_one])
    have hc : 2 * M.d ρ * M.θ⁻¹ = 2 * (M.s₀ / ρ) ^ M.α := by
      rw [← d_eq M h0 hρ0]
      field_simp
    rw [hc]
    exact posSemidef_hat hP hT.posSemidef hadd hPQ (Real.rpow_nonneg (div_pos h0 hρ0).le _) hq
      (Matrix.le_iff.1 (obsWindowBounds M hM M.s₀ ρ R h0 hsρ hR.le).2.2.1)

end Phi44Eps.Proofs.ObsLaws
