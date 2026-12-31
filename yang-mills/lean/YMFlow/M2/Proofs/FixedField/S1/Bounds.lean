module

public import YMFlow.M2.Proofs.FixedField.S1.Coer

/-!
# l.fixedfield, Step 1: the bounds of `ExpData` (`ball_sub`, `bound_F1`, `bound_χ`, `small_χ`)
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Metric Set

open YMFlow.Lib.Resolvent (absSU_mul)
open YMFlow.Lib.SUChart (absSU_expSU_le coordE)

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}
  {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} {B : Field (Torus Lc) (Lie N)}
  {H : HaarChart N} {δ C r r' cH σ : ℝ}

theorem norm_iotaF_le (a : FE K Lc) : ‖iotaF K Lc a‖ ≤ ‖a‖ := by
  have h := norm_le_crd (A := iotaF K Lc a) (fun e he => iotaF_tree K Lc a he)
  rwa [crd_iotaF] at h

theorem SigOK.ball_sub (h : SigOK K W Ustar B H δ C r r' cH σ) {a : FE K Lc} (ha : ‖a‖ ≤ r / 2) :
    a ∈ Rg K Ustar B (3 * r) r σ := by
  intro f
  have hf : ‖coordE _ N a f‖ ≤ r / 2 := by
    rw [← iotaF_free K Lc a f]; exact (norm_le_pi_norm _ _).trans ((norm_iotaF_le a).trans ha)
  refine ⟨by linarith [h.hr], ?_⟩
  refine (absSU_mul h.hN _ _).trans ?_
  have h1 := absSU_expSU_le h.hN (coordE _ N a f)
  have h2 := h.hT.half _ h.vs f.1
  have : absSU (U0 K Ustar B σ f.1) ≤ r / 2 := h2
  linarith

theorem SigOK.Wd_abs (h : SigOK K W Ustar B H δ C r r' cH σ) (hrδ2 : 3 * C ^ 2 * r ≤ δ) {a : FE K Lc}
    (ha : a ∈ Rg K Ustar B (3 * r) r σ) (k : Fin (q + 1)) : |Wd K W Ustar B k (σ, a)| ≤ 2 * C := by
  obtain ⟨d1, d2, d3⟩ := h.rad_le hrδ2
  obtain ⟨-, hn0, -, -⟩ := h.Ast_spec hrδ2
  obtain ⟨-, hn1, -, -⟩ := h.A_spec ha
  have hCr : 0 ≤ C * r := mul_nonneg (by linarith [h.hR.one_le_C]) h.hr.le
  rw [Wd_eq h.hR h.hT h.hrδ h.vs (h.iota_norm ha) k]
  have e1 := (h.hR.psi_bound k _ (by linarith [h.hR.δ_pos] : ‖Bch (iotaF K Lc a, Lfull K Ustar B σ)‖ ≤ 2 * δ)).1
  have e0 := (h.hR.psi_bound k _ (by linarith [h.hR.δ_pos] : ‖Ast K Ustar B σ‖ ≤ 2 * δ)).1
  have : Ast K Ustar B σ = Bch ((0 : Fld K Lc), Lfull K Ustar B σ) := rfl
  rw [this] at e0
  rw [abs_le] at e1 e0 ⊢
  constructor <;> linarith

theorem SigOK.Wd_lip (h : SigOK K W Ustar B H δ C r r' cH σ) (hrδ2 : 3 * C ^ 2 * r ≤ δ) {a : FE K Lc}
    (ha : ‖a‖ ≤ r / 2) (k : Fin (q + 1)) : |Wd K W Ustar B k (σ, a)| ≤ C ^ 2 * ‖a‖ := by
  obtain ⟨d1, d2, d3⟩ := h.rad_le hrδ2
  have hL := h.normL
  have hC := h.hR.one_le_C
  have hr := h.hr
  have hι : ‖iotaF K Lc a‖ ≤ 3 * r := (norm_iotaF_le a).trans (by linarith)
  rw [Wd_eq h.hR h.hT h.hrδ h.vs hι k]
  set g : Fld K Lc → ℝ := fun Y => psiW (W k).toLocalTerms (Bch (Y, Lfull K Ustar B σ))
  have hY : ∀ Y ∈ closedBall (0 : Fld K Lc) (3 * r),
      ‖((Y, Lfull K Ustar B σ) : Fld K Lc × Fld K Lc)‖ ≤ 3 * r := fun Y hY => by
    rw [mem_closedBall, dist_zero_right] at hY
    rw [Prod.norm_def]; exact max_le hY (by linarith)
  have hd : ∀ Y ∈ closedBall (0 : Fld K Lc) (3 * r), HasFDerivAt g
      ((fderiv ℝ (psiW (W k).toLocalTerms) (Bch (Y, Lfull K Ustar B σ))).comp
        ((fderiv ℝ (Bch (N := N)) (Y, Lfull K Ustar B σ)).comp
          ((ContinuousLinearMap.id ℝ (Fld K Lc)).prod 0))) Y := by
    intro Y hYm
    have hp2 : ‖((Y, Lfull K Ustar B σ) : Fld K Lc × Fld K Lc)‖ ≤ 2 * δ := by linarith [hY Y hYm]
    have hb : ‖Bch ((Y, Lfull K Ustar B σ) : Fld K Lc × Fld K Lc)‖ ≤ 2 * δ := by
      have := (h.hR.bch_norm_le hp2).trans (mul_le_mul_of_nonneg_left (hY Y hYm) (by linarith))
      nlinarith
    have hB1 := ((h.hR.bch_smooth _ hp2).differentiableAt (by norm_num)).hasFDerivAt
    have hB : HasFDerivAt (fun Y => Bch ((Y, Lfull K Ustar B σ) : Fld K Lc × Fld K Lc))
        ((fderiv ℝ (Bch (N := N)) (Y, Lfull K Ustar B σ)).comp
          ((ContinuousLinearMap.id ℝ (Fld K Lc)).prod 0)) Y :=
      HasFDerivAt.comp (g := Bch (N := N))
        (f := fun x : Fld K Lc => ((x, Lfull K Ustar B σ) : Fld K Lc × Fld K Lc)) Y hB1
        ((hasFDerivAt_id (𝕜 := ℝ) Y).prodMk (hasFDerivAt_const (Lfull K Ustar B σ) Y))
    exact (((h.hR.psi_smooth k _ hb).differentiableAt (by norm_num)).hasFDerivAt).comp Y hB
  have hbd : ∀ Y ∈ closedBall (0 : Fld K Lc) (3 * r), ‖fderiv ℝ g Y‖ ≤ C * C := by
    intro Y hYm
    rw [(hd Y hYm).fderiv]
    have hp2 : ‖((Y, Lfull K Ustar B σ) : Fld K Lc × Fld K Lc)‖ ≤ 2 * δ := by linarith [hY Y hYm]
    have hb : ‖Bch ((Y, Lfull K Ustar B σ) : Fld K Lc × Fld K Lc)‖ ≤ 2 * δ := by
      have := (h.hR.bch_norm_le hp2).trans (mul_le_mul_of_nonneg_left (hY Y hYm) (by linarith))
      nlinarith
    have h1 : ‖(ContinuousLinearMap.id ℝ (Fld K Lc)).prod (0 : Fld K Lc →L[ℝ] Fld K Lc)‖ ≤ 1 := by
      have e : (ContinuousLinearMap.id ℝ (Fld K Lc)).prod (0 : Fld K Lc →L[ℝ] Fld K Lc) =
          ContinuousLinearMap.inl ℝ (Fld K Lc) (Fld K Lc) := rfl
      rw [e]; exact ContinuousLinearMap.norm_inl_le_one ℝ (Fld K Lc) (Fld K Lc)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul (h.hR.psi_bound k _ hb).2 ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
      (norm_nonneg _) (by linarith)
    have := h.hR.bch_deriv _ hp2
    nlinarith [norm_nonneg (fderiv ℝ (Bch (N := N)) (Y, Lfull K Ustar B σ)),
      norm_nonneg ((ContinuousLinearMap.id ℝ (Fld K Lc)).prod (0 : Fld K Lc →L[ℝ] Fld K Lc))]
  have hm := (convex_closedBall (0 : Fld K Lc) (3 * r)).norm_image_sub_le_of_norm_fderiv_le
    (fun Y hY => (hd Y hY).differentiableAt) hbd (x := 0) (y := iotaF K Lc a)
    (by simp [hr.le]) (by rw [mem_closedBall, dist_zero_right]; exact hι)
  rw [sub_zero, Real.norm_eq_abs] at hm
  calc _ ≤ C * C * ‖iotaF K Lc a‖ := hm
    _ ≤ C ^ 2 * ‖a‖ := by rw [sq]; exact mul_le_mul_of_nonneg_left (norm_iotaF_le a) (by nlinarith)

end YMFlow.M2.Proofs.FixedField.S1
