module

public import YMFlow.M2.Proofs.FixedField.S4.TEnv1
public import YMFlow.M2.Proofs.FixedField.S4.Nest

/-!
# l.fixedfield, helper: the torus envelope formula

With `TEnv1`: the mixed second derivative of `b ↦ 𝒢(βc(b))` at `0` is
`Qe_{b₁b₂} - Σ Qe_{b₂z_i} 𝒞_{ii'} Qe_{z_{i'}b₁}`, `𝒞 = CfieldT(e^B, U_*(e^B))` (`env_torus`): the `z`-Hessian of
`Qe` at `0` is `critHessT` (`SigOK.critHessT_eq`), invertible since it is at least `c_H > 0`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.S4

open YMFlow S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}
variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}

/-- A matrix which is at least `c₀ > 0` is invertible. -/
theorem det_ne_zero_of_hessGe {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {c₀ : ℝ}
    (h : ∀ a : ι → ℝ, c₀ * ∑ p, a p ^ 2 ≤ ∑ p, ∑ p', a p * M p p' * a p') (hc : 0 < c₀) : M.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have h1 := h v
  have h2 : ∑ p, ∑ p', v p * M p p' * v p' = 0 := by
    have : ∀ p, ∑ p', v p * M p p' * v p' = v p * (M.mulVec v) p := fun p => by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p' _ => by ring
    simp only [this, hMv, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  rw [h2] at h1
  have h3 : ∑ p, v p ^ 2 = 0 := by
    have h4 : 0 ≤ ∑ p, v p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
    nlinarith
  apply hv
  funext p
  have := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg (v p)).1 h3 p (Finset.mem_univ _)
  simpa using this

/-- The basis of the free coordinates. -/
def bsF (K : Construction N ε) (Lc : ℕ+) : Module.Basis (FreeT K.b (K.fineSide Lc) × LieIdx N) ℝ (FE K Lc) :=
  (EuclideanSpace.basisFun _ ℝ).toBasis

theorem iotaF_bsF (i : FreeT K.b (K.fineSide Lc) × LieIdx N) :
    iotaF K Lc (bsF K Lc i) = atLink i.1.1 (lieBasis N i.2) := by
  rw [iotaF_eq_sum, Finset.sum_eq_single i]
  · simp [bsF]
  · intro j _ hj; simp [bsF, hj]
  · simp

variable {g g' : Link (Torus Lc)} {u u' : Lie N}
  {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)}
  {H : HaarChart N} {δ C r r' cH : ℝ} {B : Field (Torus Lc) (Lie N)}

/-- `𝒞` in the free coordinates. -/
def CmF (K : Construction N ε) (W : Fin (q + 1) → LocalAction N c Cj)
    (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)) (B : Field (Torus Lc) (Lie N)) :
    Matrix (FreeT K.b (K.fineSide Lc) × LieIdx N) (FreeT K.b (K.fineSide Lc) × LieIdx N) ℝ :=
  fun i i' => CfieldT K (W 0) (expField B) (Ustar (expField B)) ((eqvF K Lc).symm i) ((eqvF K Lc).symm i')

namespace GoodB

variable (hg : GoodB K W Ustar H δ C r r' cH g g' u u' B)
include hg

theorem Qe_zero (z : FE K Lc) :
    Qe K W Ustar g g' u u' B (z, 0) = PsiS K W Ustar B 1 (iotaF K Lc z) := by
  unfold Qe PsiS
  rw [hg.b0, Lfull_one, one_smul]

theorem hess_eq (i j : FreeT K.b (K.fineSide Lc) × LieIdx N) :
    fderiv ℝ (fderiv ℝ (Qe K W Ustar g g' u u' B)) 0 (bsF K Lc i, 0) (bsF K Lc j, 0) =
      critHessT K (W 0) (expField B) (Ustar (expField B)) ((eqvF K Lc).symm i) ((eqvF K Lc).symm j) := by
  have hs := hg.sig hg.hB.1 hg.hB.2
  have h1 := fd2_comp_clm (Q := Qe K W Ustar g g' u u' B)
    (ContinuousLinearMap.inl ℝ (FE K Lc) (ℝ × ℝ)) (x := 0)
    (by rw [map_zero]; exact hg.Qe_smooth.of_le (by norm_num)) (bsF K Lc i) (bsF K Lc j)
  rw [map_zero] at h1
  simp only [ContinuousLinearMap.inl_apply] at h1
  rw [← h1]
  have hf : (Qe K W Ustar g g' u u' B ∘ ContinuousLinearMap.inl ℝ (FE K Lc) (ℝ × ℝ)) =
      PsiS K W Ustar B 1 ∘ iotaF K Lc := by
    funext z; exact hg.Qe_zero z
  rw [hf, fd2_comp_clm (iotaF K Lc) (by rw [map_zero]; exact hs.smooth.of_le (by norm_num)),
    map_zero, iotaF_bsF, iotaF_bsF]
  have h2 := hs.critHessT_eq ((eqvF K Lc).symm i) ((eqvF K Lc).symm j)
  simp only [GoodB.vs_one] at h2
  have hU : U0 K Ustar B 1 = Ustar (expField B) := by simp [U0, Vs]
  rw [hU] at h2
  rw [h2]
  rfl

theorem cm_mul :
    CmF K W Ustar B * (Matrix.of fun i j => fderiv ℝ (fderiv ℝ (Qe K W Ustar g g' u u' B)) 0
      (bsF K Lc i, 0) (bsF K Lc j, 0)) = 1 := by
  have hs := hg.sig hg.hB.1 hg.hB.2
  set Hc := critHessT K (W 0) (expField B) (Ustar (expField B)) with hHc
  have hge : HessGeT Hc cH := by
    have h := hg.hT.hessT _ hs.vs _ (hg.hT.crit _ hs.vs).2.1
    rw [GoodB.vs_one] at h
    exact h
  have hdet : Hc.det ≠ 0 := det_ne_zero_of_hessGe hge hg.hcH
  have hinv : Hc⁻¹ * Hc = 1 := Matrix.nonsing_inv_mul Hc (isUnit_iff_ne_zero.2 hdet)
  have hM : (Matrix.of fun i j => fderiv ℝ (fderiv ℝ (Qe K W Ustar g g' u u' B)) 0
      (bsF K Lc i, 0) (bsF K Lc j, 0)) = Hc.submatrix (eqvF K Lc).symm (eqvF K Lc).symm := by
    ext i j; rw [Matrix.of_apply, hg.hess_eq]; rfl
  have hC : CmF K W Ustar B = Hc⁻¹.submatrix (eqvF K Lc).symm (eqvF K Lc).symm := by
    ext i j; rfl
  rw [hM, hC, Matrix.submatrix_mul_equiv, hinv, Matrix.submatrix_one_equiv]

/-- **The envelope formula on the torus.** -/
theorem env_torus :
    fderiv ℝ (fun b => fderiv ℝ (fun b => Gc K W Ustar (βc g g' u u' B b)) b (0, 1)) 0 (1, 0) =
      fderiv ℝ (fderiv ℝ (Qe K W Ustar g g' u u' B)) 0 (0, (1, 0)) (0, (0, 1)) -
        ∑ i, ∑ i', fderiv ℝ (fderiv ℝ (Qe K W Ustar g g' u u' B)) 0 (bsF K Lc i, 0) (0, (0, 1)) *
          CmF K W Ustar B i i' *
          fderiv ℝ (fderiv ℝ (Qe K W Ustar g g' u u' B)) 0 (bsF K Lc i', 0) (0, (1, 0)) := by
  have he : (fun b => fderiv ℝ (fun b => Gc K W Ustar (βc g g' u u' B b)) b (0, 1)) =ᶠ[𝓝 0]
      fun b => fderiv ℝ (fun b => Qe K W Ustar g g' u u' B (ae K Ustar g g' u u' B b, b)) b (0, 1) := by
    have h0 : (fun b => Gc K W Ustar (βc g g' u u' B b)) =ᶠ[𝓝 (0 : ℝ × ℝ)]
        fun b => Qe K W Ustar g g' u u' B (ae K Ustar g g' u u' B b, b) := hg.Gc_eq
    have h1 := h0.fderiv (𝕜 := ℝ)
    exact h1.mono fun b hb => congrArg (fun L => L ((0 : ℝ), (1 : ℝ))) hb
  rw [he.fderiv_eq]
  exact envelope (hg.Qe_smooth.of_le (by norm_num)) (hg.ae_smooth.of_le (by norm_num)) hg.ae_zero hg.crit
    (bsF K Lc) (CmF K W Ustar B) hg.cm_mul

end GoodB

end YMFlow.M2.Proofs.FixedField.S4
