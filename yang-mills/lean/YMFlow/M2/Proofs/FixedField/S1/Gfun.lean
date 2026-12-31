module

public import YMFlow.M2.Proofs.FixedField.S1.Smooth

/-!
# l.fixedfield, Step 1: `g(σ) = Φ(U₀(σ), V_σ)` and `w_h(σ) = W_h(U₀(σ))` are smooth at `σ = 0`
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Metric

open YMFlow.Lib.Taylor (Fphi)

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) {Lc : ℕ+}
  (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)) (B : Field (Torus Lc) (Lie N))
  (H : HaarChart N)

/-- `g(σ) = Φ(U₀(σ), V_σ)`. -/
def gfun (σ : ℝ) : ℝ := torusPhi K (W 0) (U0 K Ustar B σ) (Vs B σ)

/-- `w_h(σ) = W_h(U₀(σ))`. -/
def wfun (h : Fin (q + 1)) (σ : ℝ) : ℝ := (W h).onTorus (U0 K Ustar B σ)

variable {K W Ustar B H} {δ C r r' cH σ : ℝ}

theorem gfun_eq (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar) (hrδ : 3 * C * r ≤ δ)
    (hσ : ∀ f, absSU (Vs B σ f) ≤ r') :
    gfun K W Ustar B σ = Fphi K (W 0) Lc (Bch (0, Lfull K Ustar B σ), σ • B) := by
  have hL := fun e => (Lfull_exp hR hT hrδ hσ e).1
  have hTr := U0_tree hT hσ
  have h0 : ‖iotaF K Lc (0 : FE K Lc)‖ ≤ 3 * r := by
    rw [map_zero, norm_zero]; linarith [(norm_nonneg _).trans (Lfull_norm hR hT hrδ hσ)]
  have e0 := phi_Uz_eq K (W 0) Lc (U0 K Ustar B σ) (Lfull K Ustar B σ) 0 B σ hL hTr
    (hR.bch_mul _ (rep_ok hR hT hrδ hσ h0))
  rw [Uz_zero K Lc _ hTr, map_zero] at e0
  exact e0

theorem wfun_eq (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar) (hrδ : 3 * C * r ≤ δ)
    (hσ : ∀ f, absSU (Vs B σ f) ≤ r') (h : Fin (q + 1)) :
    wfun K W Ustar B h σ = psiW (W h).toLocalTerms (Bch (0, Lfull K Ustar B σ)) := by
  have hL := fun e => (Lfull_exp hR hT hrδ hσ e).1
  have hTr := U0_tree hT hσ
  have h0 : ‖iotaF K Lc (0 : FE K Lc)‖ ≤ 3 * r := by
    rw [map_zero, norm_zero]; linarith [(norm_nonneg _).trans (Lfull_norm hR hT hrδ hσ)]
  have e0 := W_Uz_eq K (W h).toLocalTerms Lc (U0 K Ustar B σ) (Lfull K Ustar B σ) 0 hL hTr
    (hR.bch_mul _ (rep_ok hR hT hrδ hσ h0))
  rw [Uz_zero K Lc _ hTr, map_zero] at e0
  exact e0

theorem eventually_vs (hN : 0 < N) (hr' : 0 < r') : ∀ᶠ σ in 𝓝 (0 : ℝ), ∀ f, absSU (Vs B σ f) ≤ r' := by
  have h1 : Tendsto (fun σ : ℝ => |σ| * ‖B‖) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun σ : ℝ => |σ| * ‖B‖) := continuous_abs.mul continuous_const
    simpa using hc.tendsto (0 : ℝ)
  exact (h1.eventually (ge_mem_nhds hr')).mono fun σ hσ f => absSU_Vs_le hN hσ f

theorem contDiffAt_section {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ × FE K Lc → F}
    {n : WithTop ℕ∞} (hG : ContDiffAt ℝ n G 0) : ContDiffAt ℝ n (fun σ : ℝ => G (σ, 0)) 0 :=
  cdComp hG (contDiff_id.prodMk contDiff_const).contDiffAt (by simp)

theorem contDiffAt_gfun (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hrδ : 3 * C * r ≤ δ) (hr' : 0 < r') : ContDiffAt ℝ 6 (gfun K W Ustar B) 0 := by
  obtain ⟨-, hb2⟩ := contDiffAt_bchs (B := B) hN hR hT hrδ hr'
  obtain ⟨-, n2⟩ := norm_pair0 (B := B) hN hR hT hrδ hr'
  have hs : ContDiffAt ℝ 6 (fun p : ℝ × FE K Lc => p.1 • B) 0 := contDiffAt_fst.smul contDiffAt_const
  have hF := hR.phi_smooth (Bch ((0 : Fld K Lc), Lfull K Ustar B 0), (0 : Field (Torus Lc) (Lie N)))
    (by rw [Prod.norm_def]; simpa using n2)
  have h1 := contDiffAt_section (cdComp hF (hb2.prodMk hs) (by simp))
  refine h1.congr_of_eventuallyEq ((eventually_vs (B := B) hN hr').mono fun σ hσ => ?_)
  exact gfun_eq hR hT hrδ hσ

theorem contDiffAt_wfun (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hrδ : 3 * C * r ≤ δ) (hr' : 0 < r') (h : Fin (q + 1)) : ContDiffAt ℝ 6 (wfun K W Ustar B h) 0 := by
  obtain ⟨-, hb2⟩ := contDiffAt_bchs (B := B) hN hR hT hrδ hr'
  obtain ⟨-, n2⟩ := norm_pair0 (B := B) hN hR hT hrδ hr'
  have h1 := contDiffAt_section (cdComp (hR.psi_smooth h _ n2) hb2 (by simp))
  refine h1.congr_of_eventuallyEq ((eventually_vs (B := B) hN hr').mono fun σ hσ => ?_)
  exact wfun_eq hR hT hrδ hσ h

end YMFlow.M2.Proofs.FixedField.S1
