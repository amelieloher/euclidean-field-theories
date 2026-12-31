module

public import YMFlow.M2.Proofs.FixedField.S1.Smooth
public import YMFlow.M2.Proofs.FixedField.S1.Dir

/-!
# l.fixedfield, Step 1: the left coordinates at `U₀(σ)`

`Ψ_σ(Y) = Fphi(Bch(Y, L(σ)), σB)` equals `Φ(exp(Y)U₀(σ), V_σ)` near `Y = 0`; it is `C⁶` at `0`, its derivative
vanishes on the fields which vanish on the tree (criticality of `U₀(σ)`), and its second derivative at `0`
in the directions `(lieBasis α at e)` is `critHessT`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Metric

open YMFlow.Lib.Taylor (Fphi torusPhi_eq_Fphi)

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) {Lc : ℕ+}
  (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)) (B : Field (Torus Lc) (Lie N))

/-- `Ψ_σ(Y) = Fphi(Bch(Y, L(σ)), σB)`. -/
def PsiS (σ : ℝ) (Y : Fld K Lc) : ℝ := Fphi K (W 0) Lc (Bch (Y, Lfull K Ustar B σ), σ • B)

variable {K W Ustar B} {H : HaarChart N} {δ C r r' cH σ : ℝ}

/-- The hypotheses at one `σ`. -/
structure SigOK (K : Construction N ε) (W : Fin (q + 1) → LocalAction N c Cj)
    (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)) (B : Field (Torus Lc) (Lie N))
    (H : HaarChart N) (δ C r r' cH σ : ℝ) : Prop where
  hN : 0 < N
  hR : Rad K W Lc H δ C
  hT : CritT K (W 0) Lc r r' cH Ustar
  hrδ : 3 * C * r ≤ δ
  hr : 0 < r
  hσ : |σ| * ‖B‖ ≤ r'
  hσδ : |σ| * ‖B‖ ≤ 2 * δ

theorem SigOK.vs (h : SigOK K W Ustar B H δ C r r' cH σ) : ∀ f, absSU (Vs B σ f) ≤ r' :=
  fun f => absSU_Vs_le h.hN h.hσ f

theorem SigOK.expMul_eq (h : SigOK K W Ustar B H δ C r r' cH σ) {Y : Fld K Lc} (hY : ‖Y‖ ≤ δ) :
    expMul Y (U0 K Ustar B σ) = expField (Bch (Y, Lfull K Ustar B σ)) := by
  have hL := Lfull_norm h.hR h.hT h.hrδ h.vs
  have hr := h.hr
  have hC := h.hR.one_le_C
  have hp : ‖((Y, Lfull K Ustar B σ) : Fld K Lc × Fld K Lc)‖ ≤ 2 * δ := by
    rw [Prod.norm_def]; refine max_le (by linarith [h.hR.δ_pos]) (by nlinarith [h.hrδ, h.hR.δ_pos])
  funext e
  show expSU (Y e) * U0 K Ustar B σ e = expSU (Bch (Y, Lfull K Ustar B σ) e)
  rw [h.hR.bch_mul _ hp e, (Lfull_exp h.hR h.hT h.hrδ h.vs e).1]

theorem SigOK.phi_eq (h : SigOK K W Ustar B H δ C r r' cH σ) {Y : Fld K Lc} (hY : ‖Y‖ ≤ δ) :
    torusPhi K (W 0) (expMul Y (U0 K Ustar B σ)) (Vs B σ) = PsiS K W Ustar B σ Y := by
  rw [h.expMul_eq hY]
  exact torusPhi_eq_Fphi K (W 0) Lc _ _

theorem SigOK.eventuallyEq (h : SigOK K W Ustar B H δ C r r' cH σ) :
    (fun Y => torusPhi K (W 0) (expMul Y (U0 K Ustar B σ)) (Vs B σ)) =ᶠ[𝓝 0] PsiS K W Ustar B σ := by
  have hb : ∀ᶠ Y in 𝓝 (0 : Fld K Lc), ‖Y‖ ≤ δ := by
    have := (continuous_norm (E := Fld K Lc)).tendsto 0
    rw [norm_zero] at this
    exact this.eventually (ge_mem_nhds h.hR.δ_pos)
  exact hb.mono fun Y hY => h.phi_eq hY

theorem SigOK.smooth (h : SigOK K W Ustar B H δ C r r' cH σ) :
    ContDiffAt ℝ 6 (PsiS K W Ustar B σ) 0 := by
  have hL := Lfull_norm h.hR h.hT h.hrδ h.vs
  have hr := h.hr
  have hC := h.hR.one_le_C
  have hp : ‖(((0 : Fld K Lc), Lfull K Ustar B σ) : Fld K Lc × Fld K Lc)‖ ≤ r := by
    rw [Prod.norm_def]; exact max_le (by simpa using hr.le) hL
  have hp2 : ‖(((0 : Fld K Lc), Lfull K Ustar B σ) : Fld K Lc × Fld K Lc)‖ ≤ 2 * δ := by
    nlinarith [h.hrδ, h.hR.δ_pos]
  have hb := h.hR.bch_norm_le hp2
  have hm : ContDiffAt ℝ 6 (fun Y : Fld K Lc => (Bch (Y, Lfull K Ustar B σ), σ • B)) 0 :=
    (cdComp (h.hR.bch_smooth _ hp2) (contDiffAt_id.prodMk contDiffAt_const) rfl).prodMk contDiffAt_const
  have hF : ‖((Bch ((0 : Fld K Lc), Lfull K Ustar B σ), σ • B) : Fld K Lc × Field (Torus Lc) (Lie N))‖ ≤
      2 * δ := by
    have hn := norm_nonneg (((0 : Fld K Lc), Lfull K Ustar B σ) : Fld K Lc × Fld K Lc)
    rw [Prod.norm_def]
    refine max_le (by nlinarith [h.hrδ, h.hR.δ_pos]) ?_
    rw [norm_smul, Real.norm_eq_abs]; exact h.hσδ
  exact cdComp (g := Fphi K (W 0) Lc) (h.hR.phi_smooth _ hF) hm rfl
/-- The derivative of `Ψ_σ` at `0` in a free direction is zero (criticality). -/
theorem SigOK.fderiv_atLink (h : SigOK K W Ustar B H δ C r r' cH σ) {e : Link (Torus (K.fineSide Lc))}
    (he : ¬ inTreeT K.b e) (X : Lie N) : fderiv ℝ (PsiS K W Ustar B σ) 0 (atLink e X) = 0 := by
  have hF : HasFDerivAt (PsiS K W Ustar B σ) (fderiv ℝ (PsiS K W Ustar B σ) 0)
      ((0 : ℝ) • atLink e X) := by
    rw [zero_smul]; exact (h.smooth.differentiableAt (by norm_num)).hasFDerivAt
  have hd := hF.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const (atLink e X))
  simp only [one_smul] at hd
  have hc := (h.hT.crit _ h.vs).2.2 e he X
  have heq : (fun s : ℝ => torusPhi K (W 0) (expMul (s • atLink e X) (U0 K Ustar B σ)) (Vs B σ)) =ᶠ[𝓝 0]
      fun s => PsiS K W Ustar B σ (s • atLink e X) := by
    have ht : Tendsto (fun s : ℝ => s • atLink e X) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ => s • atLink e X) := continuous_id.smul continuous_const
      simpa using hc.tendsto (0 : ℝ)
    exact ht.eventually h.eventuallyEq
  exact (hc.congr_of_eventuallyEq heq.symm).unique hd |>.symm

end YMFlow.M2.Proofs.FixedField.S1
