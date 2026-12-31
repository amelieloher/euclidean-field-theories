module

public import YMFlow.M2.Proofs.FixedField.S1.Flat2

/-!
# l.fixedfield, Step 1: `Dφ_σ(A*)` vanishes on the fields which vanish on the tree
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Metric

open YMFlow.Lib.SUChart (expSU_neg_mul)
open YMFlow.Lib.Taylor (Fphi)

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}
  {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} {B : Field (Torus Lc) (Lie N)}
  {H : HaarChart N} {δ C r r' cH σ : ℝ}

theorem SigOK.gam_smooth (h : SigOK K W Ustar B H δ C r r' cH σ) (hrδ2 : 3 * C ^ 2 * r ≤ δ) :
    ContDiffAt ℝ 6 (gam K Ustar B σ) (Ast K Ustar B σ) := by
  obtain ⟨d1, d2, d3⟩ := h.rad_le hrδ2
  obtain ⟨-, hn, -, -⟩ := h.Ast_spec hrδ2
  have hL := h.normL
  have hp : ‖((Ast K Ustar B σ, -Lfull K Ustar B σ) : Fld K Lc × Fld K Lc)‖ ≤ 2 * δ := by
    rw [Prod.norm_def, norm_neg]; exact max_le (by linarith [h.hR.δ_pos]) (by linarith [h.hR.δ_pos])
  exact cdComp (g := Bch (N := N)) (h.hR.bch_smooth _ hp) (contDiffAt_id.prodMk contDiffAt_const) rfl

theorem SigOK.phi_eventually (h : SigOK K W Ustar B H δ C r r' cH σ) (hrδ2 : 3 * C ^ 2 * r ≤ δ) :
    phiS K W B σ =ᶠ[𝓝 (Ast K Ustar B σ)] fun A => PsiS K W Ustar B σ (gam K Ustar B σ A) := by
  obtain ⟨d1, d2, d3⟩ := h.rad_le hrδ2
  obtain ⟨-, hn, -, -⟩ := h.Ast_spec hrδ2
  have hL := h.normL
  have hr := h.hr
  have hC := h.hR.one_le_C
  have ht : Tendsto (gam K Ustar B σ) (𝓝 (Ast K Ustar B σ)) (𝓝 0) := by
    have := (h.gam_smooth hrδ2).continuousAt.tendsto
    rwa [h.gam_Ast hrδ2] at this
  have e1 := ht.eventually (closedBall_mem_nhds (0 : Fld K Lc) hr)
  have e2 := closedBall_mem_nhds (Ast K Ustar B σ) hr
  filter_upwards [e1, e2] with A hA1 hA2
  rw [dist_zero_right] at hA1
  rw [mem_closedBall, dist_eq_norm] at hA2
  have hA : ‖A‖ ≤ δ := by
    have := norm_le_insert' A (Ast K Ustar B σ); linarith
  have hp : ‖((gam K Ustar B σ A, Lfull K Ustar B σ) : Fld K Lc × Fld K Lc)‖ ≤ r := by
    rw [Prod.norm_def]; exact max_le hA1 hL
  have hp2 : ‖((gam K Ustar B σ A, Lfull K Ustar B σ) : Fld K Lc × Fld K Lc)‖ ≤ 2 * δ := by linarith
  have hb : ‖Bch ((gam K Ustar B σ A, Lfull K Ustar B σ) : Fld K Lc × Fld K Lc)‖ ≤ δ := by
    have := (h.hR.bch_norm_le hp2).trans (mul_le_mul_of_nonneg_left hp (by linarith)); linarith
  have heq : Bch ((gam K Ustar B σ A, Lfull K Ustar B σ) : Fld K Lc × Fld K Lc) = A := by
    funext e
    refine h.hR.inj _ _ ((norm_le_pi_norm _ e).trans hb) ((norm_le_pi_norm _ e).trans hA) ?_
    rw [h.hR.bch_mul _ hp2 e, (h.gam_spec hA).1 e, mul_assoc, expSU_neg_mul, mul_one]
  show Fphi K (W 0) Lc (A, σ • B) = Fphi K (W 0) Lc (Bch (gam K Ustar B σ A, Lfull K Ustar B σ), σ • B)
  rw [heq]

/-- `Dγ(A*)d` vanishes where `d` does on the tree. -/
theorem SigOK.dgam_tree (h : SigOK K W Ustar B H δ C r r' cH σ) (hrδ2 : 3 * C ^ 2 * r ≤ δ) {d : Fld K Lc}
    {e : Link (Torus (K.fineSide Lc))} (hde : d e = 0) :
    fderiv ℝ (gam K Ustar B σ) (Ast K Ustar B σ) d e = 0 := by
  have hF : HasFDerivAt (gam K Ustar B σ) (fderiv ℝ (gam K Ustar B σ) (Ast K Ustar B σ))
      (Ast K Ustar B σ + (0 : ℝ) • d) := by
    rw [zero_smul, add_zero]
    exact ((h.gam_smooth hrδ2).differentiableAt (by norm_num)).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => Ast K Ustar B σ + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add (Ast K Ustar B σ)
  have hd := (hasDerivAt_pi.1 (hF.comp_hasDerivAt (0 : ℝ) hl)) e
  have hc : (fun t : ℝ => (gam K Ustar B σ ∘ fun t => Ast K Ustar B σ + t • d) t e) =
      fun _ => gam K Ustar B σ (Ast K Ustar B σ) e := by
    funext t
    simp [gam, Bch, hde]
  rw [hc] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem SigOK.flat_crit (h : SigOK K W Ustar B H δ C r r' cH σ) (hrδ2 : 3 * C ^ 2 * r ≤ δ) {d : Fld K Lc}
    (hd : ∀ e, inTreeT K.b e → d e = 0) : fderiv ℝ (phiS K W B σ) (Ast K Ustar B σ) d = 0 := by
  rw [(h.phi_eventually hrδ2).fderiv_eq]
  have hP : DifferentiableAt ℝ (PsiS K W Ustar B σ) (gam K Ustar B σ (Ast K Ustar B σ)) := by
    rw [h.gam_Ast hrδ2]; exact h.smooth.differentiableAt (by norm_num)
  have hG := (h.gam_smooth hrδ2).differentiableAt (by norm_num)
  rw [show (fun A => PsiS K W Ustar B σ (gam K Ustar B σ A)) = PsiS K W Ustar B σ ∘ gam K Ustar B σ from rfl,
    fderiv_comp _ hP hG, ContinuousLinearMap.comp_apply, h.gam_Ast hrδ2]
  have ht : ∀ e, inTreeT K.b e → fderiv ℝ (gam K Ustar B σ) (Ast K Ustar B σ) d e = 0 :=
    fun e he => h.dgam_tree hrδ2 (hd e he)
  rw [← iotaF_crd ht, h.fderiv_iota]

end YMFlow.M2.Proofs.FixedField.S1
