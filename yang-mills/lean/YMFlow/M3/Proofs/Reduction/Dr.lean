module

public import YMFlow.M3.Proofs.Reduction.Es

/-!
# l.reduction, helper: the derivative of `R ↦ [t²]ℱ_R(𝒢_R,𝒩_R)` in `log R`

On `[log 2, ∞)` the lines are affine in `r = log R`, `𝒢 = 𝒢_2 + (r - log 2)𝒢̇`, `𝒩 = 𝒩_2 + (r - log 2)𝒩̇`, and the
weight is `χ_{e^r}`; the first line and the graphs are differentiable along such lines (`hd_LT`, `hd_Psi`), with the
derivative `∂L[𝒢̇,𝒩̇] + ℱ^{-2χ^{⟨1⟩}} + ∂ℱ^{χ_R}[𝒢̇,𝒩̇]` (`deriv_F`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow Set

variable {N : ℕ} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ}

theorem log_exp_half {r : ℝ} : Real.log (Real.exp r / 2) = r - Real.log 2 := by
  rw [Real.log_div (Real.exp_pos r).ne' two_ne_zero, Real.log_exp]

section Fund

variable {W0 : LocalTerms N c₀ Cj₀} (W1 : LocalTerms N c₁ Cj₁) {X : Lie N} {G : ℝ → TKer N (Link ℤ) (Link ℤ)}
  {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (hF : IsFundSol W0 X G S) {χ : ℝ → ℝ} (hχ : IsCutoff χ)
include hF hχ

/-- **The derivative in `log R`.** -/
theorem deriv_F (H : HaarChart N) {R : ℝ} (hR : 2 ≤ R) :
    HasDerivWithinAt (fun r => functionalF W0 W1 H X χ (Real.exp r) (G (Real.exp r)) (nOf X (S (Real.exp r))) 2)
      ((VI.dL (vOne W0 W1 H X) (Lib.Ward.tl (G R).labFF) (Lib.Ward.tl (GdotKer X).labFF) (Lib.Ward.tl (nOf X (S R)).labGF)
          (Lib.Ward.tl (NdotKer X).labGF) +
        VI.PsiT (vOne W0 W1 H X) (fun x => -2 * chiBr χ R 1 x) (Lib.Ward.tl (G R).labFF) (Lib.Ward.tl (nOf X (S R)).labGF) +
        VI.PsiVT (vOne W0 W1 H X) (chiR χ R) (Lib.Ward.tl (G R).labFF) (Lib.Ward.tl (GdotKer X).labFF) (Lib.Ward.tl (nOf X (S R)).labGF)
          (Lib.Ward.tl (NdotKer X).labGF)) 2) (Ici (Real.log 2)) (Real.log R) := by
  have hR0 : 0 < R := by linarith
  set v := vOne W0 W1 H X with hv
  have h := str_one W0 W1 H X
  obtain ⟨K, C, hC, hl⟩ := lbs W1 hF
  set gl : ℝ → FLab N → FLab N → Lib.Ward.T3 := fun r a b =>
    Lib.Ward.tl (G 2).labFF a b + (r - Real.log 2) • Lib.Ward.tl (GdotKer X).labFF a b with hgl
  set nl : ℝ → GLab N → FLab N → Lib.Ward.T3 := fun r a b =>
    Lib.Ward.tl (nOf X (S 2)).labGF a b + (r - Real.log 2) • Lib.Ward.tl (NdotKer X).labGF a b with hnl
  have eG : ∀ r, Real.log 2 ≤ r → Lib.Ward.tl (G (Real.exp r)).labFF = gl r := fun r hr => by
    have h2 : 2 ≤ Real.exp r := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]; exact Real.exp_le_exp.2 hr
    rw [g_aff hF h2, log_exp_half]
  have eN : ∀ r, Real.log 2 ≤ r → Lib.Ward.tl (nOf X (S (Real.exp r))).labGF = nl r := fun r hr => by
    have h2 : 2 ≤ Real.exp r := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]; exact Real.exp_le_exp.2 hr
    rw [n_aff hF h2, log_exp_half]
  have r1 : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  -- the functional along the lines
  have eq : EqOn (fun r => functionalF W0 W1 H X χ (Real.exp r) (G (Real.exp r)) (nOf X (S (Real.exp r))) 2)
      (fun r => (VI.LT v (gl r) (nl r) + VI.PsiT v (chiR χ (Real.exp r)) (gl r) (nl r)) 2) (Ici (Real.log 2)) := by
    intro r hr
    have hr' : Real.log 2 ≤ r := hr
    have h2 : 2 ≤ Real.exp r := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]; exact Real.exp_le_exp.2 hr'
    have he0 : 0 < Real.exp r := Real.exp_pos r
    obtain ⟨lg, ln⟩ := lb_R hF hl h2
    have hA : 0 ≤ C * (1 + Real.log (Real.exp r / 2)) := mul_nonneg hC (by linarith [log_half_nonneg h2])
    have L := VI.lSm_poly h Lib.Ward.isWt_link Lib.Ward.isWt_pt (gg_g hF h2) (gg_g hF h2) (Lib.Ward.gg_n hF W1 h2) (Lib.Ward.gg_n hF W1 h2)
    show functionalLocal W0 W1 H X (G (Real.exp r)) (nOf X (S (Real.exp r))) 2 +
      functionalPsi W0 X (chiR χ (Real.exp r)) (G (Real.exp r)) (nOf X (S (Real.exp r))) 2 = _
    rw [VI.local_eq W0 W1 H X _ _ L.l1 L.l2 L.l5,
      VI.psi_eq W0 W1 H X _ _ _ (VI.cubT_sm h Lib.Ward.isWt_link he0.le (Lib.Misc.chiR_abs hχ _) (fun x hx => Lib.Misc.chiR_zero hχ he0 hx.le)
        hA hA hA lg lg lg)
      (VI.ghT_sm h Lib.Ward.isWt_link Lib.Ward.isWt_pt he0.le (Lib.Misc.chiR_abs hχ _) (fun x hx => Lib.Misc.chiR_zero hχ he0 hx.le) hA hA hA ln ln lg),
      eG r hr', eN r hr']
    rfl
  -- the derivative along the lines
  have nL : ∀ i : FLab N, 0 ≤ Lib.Ward.wS linkSites i := fun i => zero_le_one.trans (Lib.Ward.wS_one_le _ i)
  obtain ⟨Ld, Ln, Lr⟩ := VI.lb_near h hC hl.1 hl.2.1 hl.2.2.1 hl.2.2.2 (Real.log 2) (Real.log R)
  have hA : 0 ≤ C * (2 + |Real.log R - Real.log 2|) := mul_nonneg hC (by positivity)
  have Dg : ∀ r a b, HD (fun r => gl r a b) (Lib.Ward.tl (GdotKer X).labFF a b) r := fun r a b => HD.aff _ _ _ r
  have Dn : ∀ r a b, HD (fun r => nl r a b) (Lib.Ward.tl (NdotKer X).labGF a b) r := fun r a b => HD.aff _ _ _ r
  have d1 := VI.hd_LT h Lib.Ward.isWt_link Lib.Ward.isWt_pt hA Dg Dn Ld Ln Lr 2
  obtain ⟨B0, hB0, hb⟩ := chiBr_bd hχ
  have Bψ : ∀ r ∈ Ioo (Real.log R - 1) (Real.log R + 1), ∀ x,
      |chiR χ (Real.exp r) x| ≤ 1 + 2 * B0 ∧ |-2 * chiBr χ (Real.exp r) 1 x| ≤ 1 + 2 * B0 := fun r _ x => by
    refine ⟨(Lib.Misc.chiR_abs hχ _ x).trans (by linarith), ?_⟩
    rw [abs_mul, abs_neg, abs_two]
    linarith [(hb _ (Real.exp_pos r) x).1]
  have Zψ : ∀ r ∈ Ioo (Real.log R - 1) (Real.log R + 1), ∀ x, 2 * Real.exp (Real.log R + 1) < enorm4 x →
      chiR χ (Real.exp r) x = 0 ∧ -2 * chiBr χ (Real.exp r) 1 x = 0 := fun r hr x hx => by
    have hle : Real.exp r ≤ Real.exp (Real.log R + 1) := Real.exp_le_exp.2 hr.2.le
    refine ⟨Lib.Misc.chiR_zero hχ (Real.exp_pos r) (by linarith), ?_⟩
    rw [(hb _ (Real.exp_pos r) x).2 (by linarith), mul_zero]
  have d2 := VI.hd_Psi h Lib.Ward.isWt_link Lib.Ward.isWt_pt hA (Real.exp_pos _).le Dg Dn Ld Ln Lr
    (fun x r => hasDerivAt_chiR hχ x r) Bψ Zψ 2
  have eR : Real.exp (Real.log R) = R := Real.exp_log hR0
  have gR : gl (Real.log R) = Lib.Ward.tl (G R).labFF := by rw [← eG _ r1, eR]
  have nR : nl (Real.log R) = Lib.Ward.tl (nOf X (S R)).labGF := by rw [← eN _ r1, eR]
  have d := (d1.add d2).hasDerivWithinAt (s := Ici (Real.log 2))
  refine (d.congr_of_mem eq r1).congr_deriv ?_
  simp only [Lib.Ward.T3.add_apply]
  rw [gR, nR, eR]
  ring

end Fund

end YMFlow.M3.Proofs.Reduction
