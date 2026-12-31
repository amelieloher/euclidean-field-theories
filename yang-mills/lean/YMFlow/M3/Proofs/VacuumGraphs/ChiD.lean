module

public import YMFlow.M3.Proofs.VacuumGraphs.JacAlg
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Laplace.RY1

/-!
# The tree gauge fixing near `0` and its derivative (B:21-27)

With the local inverse `Λ` of `Ξ(φ, w) = Γ_{exp(-φ)}(j w)` (`exists_inv_Xi`): for `t` near `0`,
`(φ(t), w(t)) = Λ(L t)` and the internal gauge transformation `g(t) = exp(φ(t))` satisfy
`Γ_{g(t)}(L t) = j w(t)` (`gam_gT`). Near a point `t₀`, `g(t) = g(t₀) exp(-ψ̂(t))` with `ψ̂(t₀) = 0`, so
`j w(t) = Γ_{g(t₀)}(Γ_{exp(-ψ̂(t))}(L t))`; the chain rule gives `j Dw = 𝒟(j w(t₀)) Ad_{g(t₀)} Dψ̂ + Q L` with
`Q = DΓ_{g(t₀)}(L t₀)`, and `jac_alg` gives `|det Q| |dt[𝒟(L t₀) | L]| = |dt[𝒟(0) | j]| |det Dw(t₀)|`
(`chi_local`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow.Lib.Haar (Og Bg isOpen_Og expSU_logSU_of_Og logSU_expSU_of_Bg lgam contDiffAt_lgam jMat jfld)
open YMFlow.Lib.Laplace (IntLab dMat dt gam garg gexp gfld jfld_tree lMat lfld one_mem_Og phT wT zero_mem_Bg)

open YMFlow Filter Topology Set Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {TT : Type}

open scoped Matrix.Norms.Frobenius in
theorem continuous_garg (U : Field (Torus L) (SU N)) (e : Link (Torus L)) :
    Continuous fun p : (Pt (Torus L) → Lie N) × Field (Torus L) (Lie N) => garg U (gexp p.1) p.2 e := by
  refine continuous_induced_rng.2 ?_
  have : ((↑) ∘ fun p : (Pt (Torus L) → Lie N) × Field (Torus L) (Lie N) => garg U (gexp p.1) p.2 e) =
      fun p => gmat U p.1 p.2 e := by
    funext p; exact garg_gexp_coe U p.1 p.2 e
  rw [this]
  exact (contDiff_gmat U e).continuous

theorem eventually_garg (U : Field (Torus L) (SU N)) {α : Type} {l : Filter α}
    {p : α → (Pt (Torus L) → Lie N) × Field (Torus L) (Lie N)} {X : Field (Torus L) (Lie N)}
    (hp : Tendsto p l (𝓝 (0, X))) (hX : ∀ e, expSU (X e) ∈ Og N) :
    ∀ᶠ a in l, ∀ e, garg U (gexp (p a).1) (p a).2 e ∈ Og N := by
  refine eventually_all.2 fun e => hp.eventually ((continuous_garg U e).continuousAt.eventually_mem
    (isOpen_Og.mem_nhds ?_))
  show garg U (gexp 0) X e ∈ Og N
  rw [garg_gexp_zero]; exact hX e

theorem gexp_neg_apply (ψ : Pt (Torus L) → Lie N) (x : Pt (Torus L)) : gexp (-ψ) x = expSU (ψ x) := by
  simp only [gexp, Pi.neg_apply, neg_neg]

theorem gexp_neg_mul (ψ : Pt (Torus L) → Lie N) : gexp (-ψ) * gexp ψ = 1 := by
  funext x
  rw [Pi.mul_apply, gexp_neg_apply, Pi.one_apply, gexp, show expSU (ψ x) = expSU (-(-ψ x)) by rw [neg_neg]]
  exact YMFlow.Lib.SUChart.expSU_neg_mul _

variable (U : Field (Torus L) (SU N)) (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT)
  (Λ : Field (Torus L) (Lie N) → (IntLab b L N → ℝ) × (FreeLinkT b L N → ℝ))

/-- **`Γ_{g(t)}(L t) = j w(t)`**. -/
theorem gam_gT {t : FreeLinkT b L N → ℝ} (h1 : Xi U b (Λ (lfld b tg G U t)) = lfld b tg G U t)
    (h4 : ∀ e, jfld b L N (wT U tg G Λ t) e ∈ Bg N)
    (h5 : ∀ e, garg U (gexp (gfld b L N (phT U tg G Λ t))) (jfld b L N (wT U tg G Λ t)) e ∈ Og N) :
    gam U (YMFlow.Lib.Laplace.gT U tg G Λ t) (lfld b tg G U t) = jfld b L N (wT U tg G Λ t) := by
  have hx : lfld b tg G U t = gam U (gexp (gfld b L N (phT U tg G Λ t))) (jfld b L N (wT U tg G Λ t)) := by
    exact h1.symm
  calc gam U (YMFlow.Lib.Laplace.gT U tg G Λ t) (lfld b tg G U t)
      = gam U (YMFlow.Lib.Laplace.gT U tg G Λ t) (gam U (gexp (gfld b L N (phT U tg G Λ t))) (jfld b L N (wT U tg G Λ t))) := by
        rw [← hx]
    _ = gam U (YMFlow.Lib.Laplace.gT U tg G Λ t * gexp (gfld b L N (phT U tg G Λ t))) (jfld b L N (wT U tg G Λ t)) :=
        gam_gam U _ _ _ fun e => expSU_logSU_of_Og (h5 e)
    _ = gam U 1 (jfld b L N (wT U tg G Λ t)) := by rw [YMFlow.Lib.Laplace.gT, gexp_neg_mul]
    _ = jfld b L N (wT U tg G Λ t) := gam_one U _ fun e => logSU_expSU_of_Bg (h4 e)

variable {U tg G Λ}

/-- The conditions near `0`. -/
theorem eventually_good (hΛ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Λ 0) (hΛ0 : Λ 0 = 0)
    (hΛi : ∀ᶠ X in 𝓝 0, Xi U b (Λ X) = X) :
    ∀ᶠ t in 𝓝 (0 : FreeLinkT b L N → ℝ),
      Xi U b (Λ (lfld b tg G U t)) = lfld b tg G U t ∧ DifferentiableAt ℝ Λ (lfld b tg G U t) ∧
      (∀ e, lfld b tg G U t e ∈ Bg N) ∧ (∀ e, jfld b L N (wT U tg G Λ t) e ∈ Bg N) ∧
      (∀ e, garg U (gexp (gfld b L N (phT U tg G Λ t))) (jfld b L N (wT U tg G Λ t)) e ∈ Og N) ∧
      ∀ e, garg U (YMFlow.Lib.Laplace.gT U tg G Λ t) (lfld b tg G U t) e ∈ Og N := by
  have hl : Tendsto (lfld b tg G U) (𝓝 0) (𝓝 0) :=
    (lfld b tg G U).continuous_of_finiteDimensional.tendsto' 0 0 (map_zero _)
  have hΛl : Tendsto (fun t => Λ (lfld b tg G U t)) (𝓝 0) (𝓝 0) := by
    have := hΛ.continuousAt.tendsto.comp hl
    rwa [hΛ0] at this
  have hw : Tendsto (fun t => jfld b L N (wT U tg G Λ t)) (𝓝 0) (𝓝 0) := by
    have hc := ((jfld b L N).continuous_of_finiteDimensional.comp continuous_snd).tendsto'
      (0 : (IntLab b L N → ℝ) × (FreeLinkT b L N → ℝ)) 0 (by simp)
    exact hc.comp hΛl
  have hφ : Tendsto (fun t => gfld b L N (phT U tg G Λ t)) (𝓝 0) (𝓝 0) := by
    have hc := ((gfld b L N).continuous_of_finiteDimensional.comp continuous_fst).tendsto'
      (0 : (IntLab b L N → ℝ) × (FreeLinkT b L N → ℝ)) 0 (by simp)
    exact hc.comp hΛl
  have hz : ∀ e : Link (Torus L), expSU ((0 : Field (Torus L) (Lie N)) e) ∈ Og N := fun e =>
    zero_mem_Bg.2
  have h1 := hl.eventually hΛi
  have h2 := hl.eventually (((hΛ.of_le (m := 1) (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).eventually
    (by exact_mod_cast (ENat.coe_ne_top 1))).mono
    fun X hX => (hX.differentiableAt one_ne_zero : DifferentiableAt ℝ Λ X))
  have h3 := hl.eventually (eventually_Bg (zero_mem_Bg_field (N := N) (L := L)))
  have h4 := hw.eventually (eventually_Bg (zero_mem_Bg_field (N := N) (L := L)))
  have h5 := eventually_garg U (hφ.prodMk_nhds hw) hz
  have hφn : Tendsto (fun t => -gfld b L N (phT U tg G Λ t)) (𝓝 0) (𝓝 0) := by simpa using hφ.neg
  have h6 := eventually_garg U (hφn.prodMk_nhds hl) hz
  filter_upwards [h1, h2, h3, h4, h5, h6] with t a1 a2 a3 a4 a5 a6
  exact ⟨a1, a2, a3, a4, a5, a6⟩

/-- **The Jacobian identity of the gauge fixing at the points near `0`.** -/
theorem chi_local (hΛ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Λ 0) (hΛ0 : Λ 0 = 0)
    (hΛi : ∀ᶠ X in 𝓝 0, Xi U b (Λ X) = X) :
    ∀ᶠ t₀ in 𝓝 (0 : FreeLinkT b L N → ℝ),
      DifferentiableAt ℝ (wT U tg G Λ) t₀ ∧
      gam U (YMFlow.Lib.Laplace.gT U tg G Λ t₀) (lfld b tg G U t₀) = jfld b L N (wT U tg G Λ t₀) ∧
      (∀ e, garg U (YMFlow.Lib.Laplace.gT U tg G Λ t₀) (lfld b tg G U t₀) e ∈ Og N) ∧ (∀ e, lfld b tg G U t₀ e ∈ Bg N) ∧
      ∀ e : FLabT L N ≃ IntLab b L N ⊕ FreeLinkT b L N,
        |(fderiv ℝ (gam U (YMFlow.Lib.Laplace.gT U tg G Λ t₀)) (lfld b tg G U t₀)).det| *
          |dt e (fromCols (dMat b U (lfld b tg G U t₀)) (lMat b tg G U))| =
        |dt e (fromCols (dMat b U 0) (jMat b L N))| * |(fderiv ℝ (wT U tg G Λ) t₀).det| := by
  have hg := eventually_good (tg := tg) (G := G) hΛ hΛ0 hΛi
  filter_upwards [eventually_eventually_nhds.2 hg] with t₀ hnear
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hnear.self_of_nhds
  set X₀ := lfld b tg G U t₀ with hX₀
  set g₀ := YMFlow.Lib.Laplace.gT U tg G Λ t₀ with hg₀
  set X₁ := jfld b L N (wT U tg G Λ t₀) with hX₁
  have hR1 : gam U g₀ X₀ = X₁ := gam_gT U tg G Λ a1 a4 a5
  -- the derivatives of the coordinates
  set lC := LinearMap.toContinuousLinearMap (lfld b tg G U)
  set jC := LinearMap.toContinuousLinearMap (jfld b L N)
  set gC := LinearMap.toContinuousLinearMap (gfld b L N)
  have hlC : HasFDerivAt (lfld b tg G U) lC t₀ := by
    have := lC.hasFDerivAt (x := t₀); rwa [LinearMap.coe_toContinuousLinearMap'] at this
  have hΛl : HasFDerivAt (fun t => Λ (lfld b tg G U t)) ((fderiv ℝ Λ X₀).comp lC) t₀ :=
    a2.hasFDerivAt.comp t₀ hlC
  have hw : HasFDerivAt (wT U tg G Λ) ((ContinuousLinearMap.snd ℝ (IntLab b L N → ℝ) (FreeLinkT b L N → ℝ)).comp
      ((fderiv ℝ Λ X₀).comp lC)) t₀ :=
    (ContinuousLinearMap.snd ℝ (IntLab b L N → ℝ) (FreeLinkT b L N → ℝ)).hasFDerivAt.comp t₀ hΛl
  set φ' := (ContinuousLinearMap.fst ℝ (IntLab b L N → ℝ) (FreeLinkT b L N → ℝ)).comp ((fderiv ℝ Λ X₀).comp lC)
  have hφ : HasFDerivAt (phT U tg G Λ) φ' t₀ :=
    (ContinuousLinearMap.fst ℝ (IntLab b L N → ℝ) (FreeLinkT b L N → ℝ)).hasFDerivAt.comp t₀ hΛl
  have hgφ : HasFDerivAt (fun t => gfld b L N (phT U tg G Λ t)) (gC.comp φ') t₀ := by
    have := gC.hasFDerivAt (x := phT U tg G Λ t₀)
    rw [LinearMap.coe_toContinuousLinearMap'] at this
    exact this.comp t₀ hφ
  -- `ψ̂(t)` with `g(t) = g(t₀) exp(-ψ̂(t))`
  obtain ⟨ψh, hψh⟩ : ∃ ψh : (FreeLinkT b L N → ℝ) → Pt (Torus L) → Lie N,
      ψh = fun t x => -lgam (g₀ x)⁻¹ 1 (gfld b L N (phT U tg G Λ t) x) := ⟨_, rfl⟩
  have hg₀x : ∀ x, g₀ x = expSU (gfld b L N (phT U tg G Λ t₀) x) := fun x => gexp_neg_apply _ x
  have hmem : ∀ x, (g₀ x)⁻¹ * expSU (gfld b L N (phT U tg G Λ t₀) x) * 1 ∈ Og N := fun x => by
    rw [hg₀x, inv_mul_cancel, mul_one]; exact one_mem_Og
  set D : Pt (Torus L) → (FreeLinkT b L N → ℝ) →L[ℝ] Lie N := fun x =>
    -((fderiv ℝ (lgam (g₀ x)⁻¹ 1) (gfld b L N (phT U tg G Λ t₀) x)).comp
      ((ContinuousLinearMap.proj x).comp (gC.comp φ'))) with hD
  have hψ : HasFDerivAt ψh (ContinuousLinearMap.pi D) t₀ := by
    rw [hψh]
    refine hasFDerivAt_pi.2 fun x => ?_
    have h1 := ((contDiffAt_lgam (hmem x)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun t => gfld b L N (phT U tg G Λ t) x)
        ((ContinuousLinearMap.proj x).comp (gC.comp φ')) t₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Pt (Torus L) => Lie N) x).hasFDerivAt.comp t₀ hgφ
    exact (h1.comp t₀ h2).neg
  have hψ0 : ψh t₀ = 0 := by
    funext x
    simp only [hψh, lgam, hg₀x, inv_mul_cancel, mul_one, YMFlow.Lib.SUChart.logSU_one, neg_zero, Pi.zero_apply]
  have hΨ : ∀ v x, InCoarseT b x → ContinuousLinearMap.pi D v x = 0 := by
    intro v x hx
    have hc : (fun t => ψh t x) = fun _ => (0 : Lie N) := by
      funext t
      rw [hψh]
      simp only [gfld_coarse _ hx, hg₀x, lgam, inv_mul_cancel, mul_one, YMFlow.Lib.SUChart.logSU_one, neg_zero]
    have h1 := hasFDerivAt_pi.1 hψ x
    rw [hc] at h1
    have h2 := h1.unique (hasFDerivAt_const 0 t₀)
    rw [ContinuousLinearMap.pi_apply, h2]
    rfl
  -- the relation near `t₀`
  have hR2 : ∀ᶠ t in 𝓝 t₀, YMFlow.Lib.Laplace.gT U tg G Λ t = g₀ * gexp (ψh t) := by
    have hc : ∀ x, ContinuousAt (fun t => (g₀ x)⁻¹ * expSU (gfld b L N (phT U tg G Λ t) x) * 1) t₀ := fun x =>
      ((continuousAt_const.mul (YMFlow.Lib.SUChart.continuous_expSU.continuousAt.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Pt (Torus L) => Lie N) x).continuous.continuousAt.comp
          hgφ.continuousAt))).mul continuousAt_const)
    filter_upwards [eventually_all.2 fun x => (hc x).eventually_mem (isOpen_Og.mem_nhds (hmem x))] with t ht
    funext x
    rw [Pi.mul_apply, gexp, hψh]
    simp only [neg_neg]
    rw [Lib.Haar.expSU_lgam (ht x), YMFlow.Lib.Laplace.gT, gexp_neg_apply]
    group
  have hR3 : ∀ᶠ t in 𝓝 t₀, ∀ e, garg U (gexp (ψh t)) (lfld b tg G U t) e ∈ Og N := by
    have ht : Tendsto (fun t => (ψh t, lfld b tg G U t)) (𝓝 t₀) (𝓝 (0, X₀)) := by
      have := hψ.continuousAt.tendsto
      rw [hψ0] at this
      exact this.prodMk_nhds hlC.continuousAt.tendsto
    have hX : ∀ e, expSU (X₀ e) ∈ Og N := fun e => (a3 e).2
    exact eventually_garg U (p := fun t => (ψh t, lfld b tg G U t)) (X := X₀) ht hX
  have hRel : (fun t => jfld b L N (wT U tg G Λ t)) =ᶠ[𝓝 t₀]
      fun t => gam U g₀ (Gm2 U (ψh t, lfld b tg G U t)) := by
    filter_upwards [hnear, hR2, hR3] with t ht h2t h3t
    obtain ⟨b1, -, -, b4, b5, -⟩ := ht
    rw [← gam_gT U tg G Λ b1 b4 b5, h2t, ← gam_gam U g₀ (gexp (ψh t)) _ fun e => expSU_logSU_of_Og (h3t e)]
    rfl
  -- the chain rule
  have hp : HasFDerivAt (fun t => (ψh t, lfld b tg G U t)) ((ContinuousLinearMap.pi D).prod lC) t₀ :=
    hψ.prodMk hlC
  have hX0 : Gm2 U (ψh t₀, lfld b tg G U t₀) = X₀ := by rw [hψ0]; exact Gm_zero U X₀ a3
  have hGd : HasFDerivAt (Gm2 U) (fderiv ℝ (Gm2 U) (0, X₀)) (ψh t₀, lfld b tg G U t₀) := by
    rw [hψ0]
    exact ((contDiffAt_Gm U 0 X₀ (garg_mem_of_Bg U a3)).differentiableAt (by simp)).hasFDerivAt
  have hQ : HasFDerivAt (gam U g₀) (fderiv ℝ (gam U g₀) X₀) (Gm2 U (ψh t₀, lfld b tg G U t₀)) := by
    rw [hX0]; exact ((contDiffAt_gam U g₀ X₀ a6).differentiableAt (by simp)).hasFDerivAt
  have hR := hQ.comp t₀ (hGd.comp t₀ hp)
  have hL : HasFDerivAt (fun t => jfld b L N (wT U tg G Λ t)) (jC.comp (fderiv ℝ (wT U tg G Λ) t₀)) t₀ := by
    have := jC.hasFDerivAt (x := wT U tg G Λ t₀)
    rw [LinearMap.coe_toContinuousLinearMap'] at this
    exact this.comp t₀ hw.differentiableAt.hasFDerivAt
  have huniq := hL.unique (hR.congr_of_eventuallyEq hRel)
  refine ⟨hw.differentiableAt, hR1, a6, a3, fun e => ?_⟩
  refine jac_alg U tg G (fderiv ℝ (gam U g₀) X₀) (fderiv ℝ (wT U tg G Λ) t₀) (ContinuousLinearMap.pi D) g₀
    a3 a4 (fun e he => jfld_tree _ he) hΨ (fun a => ?_) (fun v => ?_) e
  · rw [DL_apply U X₀ a3, DL_apply U X₁ a4, ContinuousLinearMap.coe_coe, fderiv_gam_D U g₀ X₀ a6 a3, hR1]
  · have hv := congrArg (fun T : (FreeLinkT b L N → ℝ) →L[ℝ] Field (Torus L) (Lie N) => T v) huniq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, jC,
      LinearMap.coe_toContinuousLinearMap'] at hv
    rw [ContinuousLinearMap.coe_coe, hv, fderiv_Gm_zero U X₀ a3, map_add, DL_apply U X₁ a4,
      fderiv_gam_D U g₀ X₀ a6 a3, hR1]
    rfl

end YMFlow.M3.Proofs.VacuumGraphs
