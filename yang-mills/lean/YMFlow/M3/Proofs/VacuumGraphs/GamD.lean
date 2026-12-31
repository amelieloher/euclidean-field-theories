module

public import YMFlow.M3.Proofs.VacuumGraphs.Gam
public import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.Ward.Ward05
public import YMFlow.Lib.Haar.RZ1
public import YMFlow.Lib.Laplace.RY1

/-!
# Derivatives of the gauge action in the chart (B:17, B:27)

* `Og`, `Bg` (library `YMFlow.Lib.Haar.RZ1`): open neighbourhoods of `1 ∈ SU(N)` and `0 ∈ 𝔰𝔲(N)` where `exp ∘ log = id`,
  `log` is smooth, and `log ∘ exp = id` with `exp(Bg) ⊆ Og`.
* `lgam a c Z = log(a e^Z c)` (library): `(Γ_g X)_e = lgam (g_x) (U_e g_y⁻¹ U_e⁻¹) (X_e)` (`gam_apply`), smooth (`contDiffAt_lgam`);
  the derivative of `Γ_g` is block diagonal (`hasFDerivAt_gam`).
* `hasDerivAt_Gm`: `s ↦ Γ_{exp(-sφ)}(X)` has the derivative `𝒟_U(X)φ` at `0`.
* `fderiv_gam_D`: `DΓ_g(X)𝒟_U(X)φ = 𝒟_U(Γ_g X)(Ad_g φ)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow.Lib.Haar (Og Bg isOpen_Og expSU_logSU_of_Og logSU_expSU_of_Bg lgam contDiffAt_lgam)
open YMFlow.Lib.Laplace (gam gam_apply garg garg_eq gexp)

open YMFlow Filter Topology Set
open scoped Matrix.Norms.Frobenius

variable {N : ℕ}

variable {L : ℕ+} (U : Field (Torus L) (SU N))

theorem contDiffAt_gam (g : Gauge (Torus L) N) (X : Field (Torus L) (Lie N))
    (h : ∀ e, garg U g X e ∈ Og N) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gam U g) X := by
  refine contDiffAt_pi.2 fun e => ?_
  have h' : g e.1 * expSU (X e) * (U e * (g e.tgt)⁻¹ * (U e)⁻¹) ∈ Og N := by
    have := h e; rwa [garg_eq, mul_assoc (g e.1 * expSU (X e)), mul_assoc (g e.1 * expSU (X e))] at this
  have e1 : (fun X' : Field (Torus L) (Lie N) => gam U g X' e) =
      (lgam (g e.1) (U e * (g e.tgt)⁻¹ * (U e)⁻¹)) ∘ fun X' => X' e := by
    funext X'; simp only [Function.comp, gam_apply]
  rw [e1]
  exact (contDiffAt_lgam h').comp X (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus L) => Lie N) e).contDiff.contDiffAt

/-- The matrix of `garg U (gexp ψ) X e`. -/
def gmat (ψ : Pt (Torus L) → Lie N) (X : Field (Torus L) (Lie N)) (e : Link (Torus L)) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((expSU (-ψ e.1) : SU N) : Matrix (Fin N) (Fin N) ℂ) * ((expSU (X e) : SU N) : Matrix (Fin N) (Fin N) ℂ) *
    ((U e : SU N) : Matrix (Fin N) (Fin N) ℂ) * ((expSU (ψ e.tgt) : SU N) : Matrix (Fin N) (Fin N) ℂ) *
      (((U e)⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ)

theorem garg_gexp_coe (ψ : Pt (Torus L) → Lie N) (X : Field (Torus L) (Lie N)) (e : Link (Torus L)) :
    ((garg U (gexp ψ) X e : SU N) : Matrix (Fin N) (Fin N) ℂ) = gmat U ψ X e := by
  have h : (expSU (-ψ e.tgt))⁻¹ = expSU (ψ e.tgt) := by rw [YMFlow.Lib.SUChart.expSU_neg, inv_inv]
  rw [garg_eq]
  simp only [gexp, h]
  rfl

theorem contDiff_gmat (e : Link (Torus L)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : (Pt (Torus L) → Lie N) × Field (Torus L) (Lie N) => gmat U p.1 p.2 e) := by
  unfold gmat
  have h1 := YMFlow.Lib.SUChart.contDiff_expSU_mat (N := N)
    (F := fun p : (Pt (Torus L) → Lie N) × Field (Torus L) (Lie N) => -p.1 e.1)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Pt (Torus L) => Lie N) e.1).contDiff.comp contDiff_fst).neg
  have h2 := YMFlow.Lib.SUChart.contDiff_expSU_mat (N := N)
    (F := fun p : (Pt (Torus L) → Lie N) × Field (Torus L) (Lie N) => p.2 e)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Link (Torus L) => Lie N) e).contDiff.comp contDiff_snd)
  have h3 := YMFlow.Lib.SUChart.contDiff_expSU_mat (N := N)
    (F := fun p : (Pt (Torus L) → Lie N) × Field (Torus L) (Lie N) => p.1 e.tgt)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Pt (Torus L) => Lie N) e.tgt).contDiff.comp contDiff_fst)
  exact (((h1.mul h2).mul contDiff_const).mul h3).mul contDiff_const

/-- `(ψ, X) ↦ Γ_{exp(-ψ)}(X)` is smooth where its values lie in `Og`. -/
theorem contDiffAt_Gm (ψ : Pt (Torus L) → Lie N) (X : Field (Torus L) (Lie N))
    (h : ∀ e, garg U (gexp ψ) X e ∈ Og N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : (Pt (Torus L) → Lie N) × Field (Torus L) (Lie N) => Gm U p.1 p.2) (ψ, X) := by
  refine contDiffAt_pi.2 fun e => ?_
  have e1 : (fun p : (Pt (Torus L) → Lie N) × Field (Torus L) (Lie N) => Gm U p.1 p.2 e) =
      fun p => YMFlow.Lib.Misc.logG N (gmat U p.1 p.2 e) := by
    funext p; rw [Gm, gam, YMFlow.Lib.Misc.logSU_eq, garg_gexp_coe]
  rw [e1]
  have hn : ‖gmat U ψ X e - 1‖ < 1 := by rw [← garg_gexp_coe]; exact (h e).2
  exact ContDiffAt.comp (g := YMFlow.Lib.Misc.logG N) (ψ, X) (YMFlow.Lib.Misc.contDiffAt_logG _ hn)
    (contDiff_gmat U e).contDiffAt

theorem garg_one (X : Field (Torus L) (Lie N)) (e : Link (Torus L)) : garg U 1 X e = expSU (X e) := by
  rw [garg_eq]; simp

theorem garg_gexp_zero (X : Field (Torus L) (Lie N)) (e : Link (Torus L)) :
    garg U (gexp 0) X e = expSU (X e) := by
  rw [gexp_zero, garg_one]

/-- **`s ↦ Γ_{exp(-sφ)}(X)` has the derivative `𝒟_U(X)φ` at `0`** (where `exp(X_e) ∈ Og`). -/
theorem hasDerivAt_Gm (X : Field (Torus L) (Lie N)) (hX : ∀ e, expSU (X e) ∈ Og N) (φ : Pt (Torus L) → Lie N) :
    HasDerivAt (fun s : ℝ => Gm U (s • φ) X) (gaugeDerivD U X φ) 0 := by
  have hd : DifferentiableAt ℝ (fun p : (Pt (Torus L) → Lie N) × Field (Torus L) (Lie N) => Gm U p.1 p.2)
      ((0 : ℝ) • φ, X) := by
    refine (contDiffAt_Gm U _ X fun e => ?_).differentiableAt (by simp)
    rw [zero_smul, garg_gexp_zero]; exact hX e
  have hl : HasDerivAt (fun s : ℝ => (s • φ, X)) (φ, (0 : Field (Torus L) (Lie N))) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const φ |>.congr_deriv (one_smul ℝ φ)).prodMk (hasDerivAt_const _ _)
  have hc := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  have e1 : gaugeDerivD U X φ = fderiv ℝ (fun p : (Pt (Torus L) → Lie N) × Field (Torus L) (Lie N) => Gm U p.1 p.2)
      ((0 : ℝ) • φ, X) (φ, 0) := by
    rw [gaugeDerivD_eq]
    funext e
    exact (hasDerivAt_pi.1 hc e).deriv
  rw [e1]
  exact hc

/-- `Ad_g` commutes with the scalars. -/
theorem adG_smul (g : Gauge (Torus L) N) (s : ℝ) (ψ : Pt (Torus L) → Lie N) : adG g (s • ψ) = s • adG g ψ := by
  funext x
  simp only [adG, Pi.smul_apply, YMFlow.Lib.SUChart.adSU_smul]

/-- **`DΓ_g(X)(𝒟_U(X)φ) = 𝒟_U(Γ_g X)(Ad_g φ)`.** -/
theorem fderiv_gam_D (g : Gauge (Torus L) N) (X : Field (Torus L) (Lie N)) (hg : ∀ e, garg U g X e ∈ Og N)
    (hX : ∀ e, X e ∈ Bg N) (φ : Pt (Torus L) → Lie N) :
    fderiv ℝ (gam U g) X (gaugeDerivD U X φ) = gaugeDerivD U (gam U g X) (adG g φ) := by
  -- the identity of the two curves near `s = 0`
  have hc : ∀ e, Continuous fun s : ℝ => garg U (gexp (s • φ)) X e := by
    intro e
    have : (fun s : ℝ => garg U (gexp (s • φ)) X e) = fun s =>
        expSU (-(s • φ e.1)) * expSU (X e) * U e * (expSU (-(s • φ e.tgt)))⁻¹ * (U e)⁻¹ := by
      funext s; simp only [garg_eq, gexp, Pi.smul_apply]
    rw [this]
    exact ((((YMFlow.Lib.SUChart.continuous_expSU.comp (continuous_id.smul continuous_const).neg).mul
      continuous_const).mul continuous_const).mul
      (YMFlow.Lib.SUChart.continuous_expSU.comp (continuous_id.smul continuous_const).neg).inv).mul continuous_const
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ e, garg U (gexp (s • φ)) X e ∈ Og N := by
    refine eventually_all.2 fun e => (hc e).continuousAt.preimage_mem_nhds (isOpen_Og.mem_nhds ?_)
    rw [zero_smul, garg_gexp_zero]; exact (hX e).2
  have hEq : (fun s : ℝ => gam U g (Gm U (s • φ) X)) =ᶠ[𝓝 0]
      fun s => Gm U (s • adG g φ) (gam U g X) := by
    filter_upwards [hev] with s hs
    rw [gam_Gm U g (s • φ) X (fun e => expSU_logSU_of_Og (hs e)) (fun e => expSU_logSU_of_Og (hg e)), adG_smul]
  -- the derivatives of the two curves
  have hX0 : ∀ e, expSU (X e) ∈ Og N := fun e => (hX e).2
  have hG0 : Gm U ((0 : ℝ) • φ) X = X := by
    rw [zero_smul, Gm, gexp_zero]
    exact gam_one U X fun e => logSU_expSU_of_Bg (hX e)
  have hQ : HasFDerivAt (gam U g) (fderiv ℝ (gam U g) X) (Gm U ((0 : ℝ) • φ) X) := by
    rw [hG0]; exact ((contDiffAt_gam U g X hg).differentiableAt (by simp)).hasFDerivAt
  have h1 := hQ.comp_hasDerivAt (0 : ℝ) (hasDerivAt_Gm U X hX0 φ)
  have hY : ∀ e, expSU (gam U g X e) ∈ Og N := fun e => by
    rw [gam, expSU_logSU_of_Og (hg e)]; exact hg e
  have h2 := hasDerivAt_Gm U (gam U g X) hY (adG g φ)
  exact (h1.congr_of_eventuallyEq hEq.symm).unique h2

end YMFlow.M3.Proofs.VacuumGraphs
