module

public import YMFlow.M2.Proofs.FixedField.S1.Flat3
public import YMFlow.M2.Proofs.FixedField.S1.Convex1
public import YMFlow.Lib.Laplace.RQ17

/-!
# l.fixedfield, Step 1: coercivity `c‖a‖² ≤ F0(σ,a)` on the region

On the segment `A_t = A* + t(A(a) - A*)` (in the `2r`-box, zero on the tree) the second derivative of
`φ_σ` is at least `cH` (x.critfield, `hessExpT`), `Dφ_σ(A*) = 0`, so `F0(σ,a) = φ_σ(A(a)) - φ_σ(A*) ≥
(cH/2)‖crd(A(a) - A*)‖²`; and `ιa = γ(A(a)) - γ(A*)`, `‖Dγ‖ ≤ C`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Metric Set

open YMFlow.Lib.Taylor (Fphi torusPhi_eq_Fphi)

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}
  {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} {B : Field (Torus Lc) (Lie N)}
  {H : HaarChart N} {δ C r r' cH σ : ℝ}

theorem seg_norm {A₀ A₁ : Fld K Lc} {ρ : ℝ} (h0 : ∀ e, ‖A₀ e‖ ≤ ρ) (h1 : ∀ e, ‖A₁ e‖ ≤ ρ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (e : Link (Torus (K.fineSide Lc))) : ‖(A₀ + t • (A₁ - A₀)) e‖ ≤ ρ := by
  have : (A₀ + t • (A₁ - A₀)) e = (1 - t) • A₀ e + t • A₁ e := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]; module
  rw [this]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2]),
    abs_of_nonneg ht.1]
  nlinarith [h0 e, h1 e, ht.1, ht.2, norm_nonneg (A₀ e), norm_nonneg (A₁ e)]

theorem SigOK.phi_smooth_at (h : SigOK K W Ustar B H δ C r r' cH σ) {A : Fld K Lc} (hA : ‖A‖ ≤ 2 * δ) :
    ContDiffAt ℝ 6 (phiS K W B σ) A := by
  have hp : ‖((A, σ • B) : Fld K Lc × Field (Torus Lc) (Lie N))‖ ≤ 2 * δ := by
    rw [Prod.norm_def, norm_smul, Real.norm_eq_abs]; exact max_le hA h.hσδ
  exact cdComp (g := Fphi K (W 0) Lc) (h.hR.phi_smooth _ hp) (contDiffAt_id.prodMk contDiffAt_const) rfl

theorem SigOK.hess_seg (h : SigOK K W Ustar B H δ C r r' cH σ) {A₀ : Fld K Lc}
    (hT0 : ∀ e, inTreeT K.b e → A₀ e = 0) (hb : ∀ e, ‖A₀ e‖ ≤ 2 * r) (w : FE K Lc) :
    cH * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (phiS K W B σ)) A₀ (iotaF K Lc w) (iotaF K Lc w) := by
  have hn : ‖A₀‖ ≤ 2 * δ := by
    refine (pi_norm_le_iff_of_nonneg (by linarith [h.hR.δ_pos])).2 fun e => (hb e).trans ?_
    have := h.hrδ; have := h.hR.one_le_C; nlinarith [h.hr]
  have hc := h.phi_smooth_at hn
  have hfun : (fun A => torusPhi K (W 0) (expField A) (Vs B σ)) = phiS K W B σ := by
    funext A; exact torusPhi_eq_Fphi K (W 0) Lc A (σ • B)
  refine quad_lb _ (hessExpT K (W 0) (Vs B σ) A₀) (fun p p' => ?_) (h.hT.hessE _ h.vs A₀ hT0 hb) w
  rw [hessExpT, YMFlow.Lib.Laplace.dirDeriv_two _ _ (by rw [hfun]; exact hc.of_le (by norm_num)), hfun]
  rfl

theorem SigOK.phi_gap (h : SigOK K W Ustar B H δ C r r' cH σ) (hrδ2 : 3 * C ^ 2 * r ≤ δ) {a : FE K Lc}
    (ha : a ∈ Rg K Ustar B (3 * r) r σ) :
    phiS K W B σ (Ast K Ustar B σ) +
        cH * ‖crd K Lc (Bch (iotaF K Lc a, Lfull K Ustar B σ) - Ast K Ustar B σ)‖ ^ 2 / 2 ≤
      phiS K W B σ (Bch (iotaF K Lc a, Lfull K Ustar B σ)) := by
  obtain ⟨-, -, hT0, hb0⟩ := h.Ast_spec hrδ2
  obtain ⟨-, -, hT1, hb1⟩ := h.A_spec ha
  set As := Ast K Ustar B σ
  set A := Bch (iotaF K Lc a, Lfull K Ustar B σ)
  have hdT : ∀ e, inTreeT K.b e → (A - As) e = 0 := fun e he => by
    simp [Pi.sub_apply, hT0 e he, hT1 e he]
  have hw := iotaF_crd hdT
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 6 (phiS K W B σ) (As + t • (A - As)) ∧
      (∀ e, inTreeT K.b e → (As + t • (A - As)) e = 0) ∧ ∀ e, ‖(As + t • (A - As)) e‖ ≤ 2 * r := by
    intro t ht
    have hb := seg_norm hb0 hb1 ht
    refine ⟨h.phi_smooth_at ((pi_norm_le_iff_of_nonneg (by linarith [h.hR.δ_pos])).2 fun e =>
      (hb e).trans ?_), fun e he => by simp [hT0 e he, hT1 e he], hb⟩
    have := h.hrδ; have := h.hR.one_le_C; nlinarith [h.hr]
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => As + t • (A - As)) (A - As) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const (A - As)).const_add As
  have key := convex_lb (h := fun t => phiS K W B σ (As + t • (A - As)))
    (h' := fun t => fderiv ℝ (phiS K W B σ) (As + t • (A - As)) (A - As))
    (h'' := fun t => fderiv ℝ (fderiv ℝ (phiS K W B σ)) (As + t • (A - As)) (A - As) (A - As))
    (m := cH * ‖crd K Lc (A - As)‖ ^ 2)
    (fun t ht => by
      have := (((hseg t ht).1.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt t (hl t)
      exact this)
    (fun t ht => by
      have hF := ((((hseg t ht).1.fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).hasFDerivAt).comp_hasDerivAt t (hl t)
      have := (ContinuousLinearMap.apply ℝ ℝ (A - As)).hasFDerivAt.comp_hasDerivAt t hF
      exact this)
    (by simpa using h.flat_crit hrδ2 hdT)
    (fun t ht => by
      have := h.hess_seg (hseg t ht).2.1 (hseg t ht).2.2 (crd K Lc (A - As))
      rwa [hw] at this)
  simpa using key

theorem SigOK.lip (h : SigOK K W Ustar B H δ C r r' cH σ) (hrδ2 : 3 * C ^ 2 * r ≤ δ) {a : FE K Lc}
    (ha : a ∈ Rg K Ustar B (3 * r) r σ) :
    ‖iotaF K Lc a‖ ≤ C * ‖Bch (iotaF K Lc a, Lfull K Ustar B σ) - Ast K Ustar B σ‖ := by
  obtain ⟨d1, d2, d3⟩ := h.rad_le hrδ2
  obtain ⟨-, hn0, -, -⟩ := h.Ast_spec hrδ2
  obtain ⟨-, hn1, -, -⟩ := h.A_spec ha
  have hL := h.normL
  have hCr : 0 ≤ C * r := mul_nonneg (by linarith [h.hR.one_le_C]) h.hr.le
  have hd : ∀ x ∈ closedBall (0 : Fld K Lc) δ, HasFDerivAt (gam K Ustar B σ)
      ((fderiv ℝ (Bch (N := N)) (x, -Lfull K Ustar B σ)).comp
        ((ContinuousLinearMap.id ℝ (Fld K Lc)).prod 0)) x := by
    intro x hx
    rw [mem_closedBall, dist_zero_right] at hx
    have hp : ‖((x, -Lfull K Ustar B σ) : Fld K Lc × Fld K Lc)‖ ≤ 2 * δ := by
      rw [Prod.norm_def, norm_neg]; exact max_le (by linarith [h.hR.δ_pos]) (by linarith [h.hR.δ_pos])
    have hB := ((h.hR.bch_smooth _ hp).differentiableAt (by norm_num)).hasFDerivAt
    exact hB.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const _ x))
  have hbd : ∀ x ∈ closedBall (0 : Fld K Lc) δ, ‖fderiv ℝ (gam K Ustar B σ) x‖ ≤ C := by
    intro x hx
    rw [(hd x hx).fderiv]
    have hx' := hx
    rw [mem_closedBall, dist_zero_right] at hx'
    have hp : ‖((x, -Lfull K Ustar B σ) : Fld K Lc × Fld K Lc)‖ ≤ 2 * δ := by
      rw [Prod.norm_def, norm_neg]; exact max_le (by linarith [h.hR.δ_pos]) (by linarith [h.hR.δ_pos])
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 : ‖(ContinuousLinearMap.id ℝ (Fld K Lc)).prod (0 : Fld K Lc →L[ℝ] Fld K Lc)‖ ≤ 1 := by
      have e : (ContinuousLinearMap.id ℝ (Fld K Lc)).prod (0 : Fld K Lc →L[ℝ] Fld K Lc) =
          ContinuousLinearMap.inl ℝ (Fld K Lc) (Fld K Lc) := rfl
      rw [e]; exact ContinuousLinearMap.norm_inl_le_one ℝ (Fld K Lc) (Fld K Lc)
    have h2 := h.hR.bch_deriv _ hp
    nlinarith [norm_nonneg (fderiv ℝ (Bch (N := N)) (x, -Lfull K Ustar B σ)),
      norm_nonneg ((ContinuousLinearMap.id ℝ (Fld K Lc)).prod (0 : Fld K Lc →L[ℝ] Fld K Lc))]
  have hm := (convex_closedBall (0 : Fld K Lc) δ).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hd x hx).differentiableAt) hbd
    (x := Ast K Ustar B σ) (y := Bch (iotaF K Lc a, Lfull K Ustar B σ))
    (by rw [mem_closedBall, dist_zero_right]; linarith) (by rw [mem_closedBall, dist_zero_right]; linarith)
  rwa [h.gam_A hrδ2 ha, h.gam_Ast hrδ2, sub_zero] at hm

theorem SigOK.coer (h : SigOK K W Ustar B H δ C r r' cH σ) (hrδ2 : 3 * C ^ 2 * r ≤ δ) (hcH : 0 < cH)
    {a : FE K Lc} (ha : a ∈ Rg K Ustar B (3 * r) r σ) :
    cH / (2 * ((Fintype.card (FreeT K.b (K.fineSide Lc)) : ℝ) + 1) * C ^ 2) * ‖a‖ ^ 2 ≤
      F0 K W Ustar B (σ, a) := by
  have hF := F0_eq h.hR h.hT h.hrδ h.vs (h.iota_norm ha)
  have hg := h.phi_gap hrδ2 ha
  have hlip := h.lip hrδ2 ha
  set d := Bch (iotaF K Lc a, Lfull K Ustar B σ) - Ast K Ustar B σ
  obtain ⟨-, -, hT0, -⟩ := h.Ast_spec hrδ2
  obtain ⟨-, -, hT1, -⟩ := h.A_spec ha
  have hdT : ∀ e, inTreeT K.b e → d e = 0 := fun e he => by
    simp [d, Pi.sub_apply, hT0 e he, hT1 e he]
  have hdw := norm_le_crd hdT
  have hcard := norm_sq_le_card a
  set n := (Fintype.card (FreeT K.b (K.fineSide Lc)) : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hC := h.hR.one_le_C
  have h1 : ‖iotaF K Lc a‖ ^ 2 ≤ C ^ 2 * ‖crd K Lc d‖ ^ 2 := by
    have := hlip.trans (mul_le_mul_of_nonneg_left hdw (by linarith))
    calc ‖iotaF K Lc a‖ ^ 2 ≤ (C * ‖crd K Lc d‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = _ := by ring
  have h2 : ‖a‖ ^ 2 ≤ n * C ^ 2 * ‖crd K Lc d‖ ^ 2 := by nlinarith
  have hF' : F0 K W Ustar B (σ, a) = phiS K W B σ (Bch (iotaF K Lc a, Lfull K Ustar B σ)) -
      phiS K W B σ (Ast K Ustar B σ) := hF
  rw [hF']
  have hpos : 0 < 2 * (n + 1) * C ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  have hw0 := sq_nonneg ‖crd K Lc d‖
  nlinarith [mul_le_mul_of_nonneg_left h2 hcH.le]

end YMFlow.M2.Proofs.FixedField.S1
