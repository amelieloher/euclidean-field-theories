module

public import YMFlow.M3.Proofs.Reproduction.Expand
public import YMFlow.Lib.Laplace.RQ6
public import YMFlow.M2.Statements.Flow
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Haar.PB3
public import YMFlow.Lib.Misc.Misc04
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# From the expansion in the coordinates `V = exp B` to `IsLaplaceCoeffs`

`F_h(V) = θ(V) γ_h(H.inv(V_f))`, with the cutoff `θ(V) = Π_f b(ρ(V_f))`: `θ` is smooth (`ρ` is a smooth function
of the matrix entries, Lib `contDiff_rhoM`), and where `θ ≠ 0` every `V_f` is `exp` of a small element, at which the
chart inverse `H.inv` is smooth; so `F_h` is smooth at every field (`IsSmoothT`). Near the flat field `θ = 1` and
`F_h(exp B) = γ_h(B)`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M3.Proofs.Reproduction

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem rho_eq_rhoM (V : SU N) :
    rho V = YMFlow.Lib.Taylor.rhoM (V : Matrix (Fin N) (Fin N) ℂ) (fun a k => (1 : Matrix (Fin N) (Fin N) ℂ) a k) := by
  unfold rho YMFlow.Lib.Taylor.rhoM
  congr 3
  simp [Matrix.trace, Matrix.one_apply]

theorem contDiff_rho_mul (U : SU N) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun X : Lie N => rho (expSU X * U)) := by
  have e : (fun X : Lie N => rho (expSU X * U)) = (fun x : YMFlow.Lib.SUChart.Mat N × (Fin N → Fin N → ℂ) =>
      YMFlow.Lib.Taylor.rhoM x.1 x.2) ∘ fun X => (NormedSpace.exp (YMFlow.Lib.SUChart.iota N X) *
        (U : Matrix (Fin N) (Fin N) ℂ), fun a k => (1 : Matrix (Fin N) (Fin N) ℂ) a k) := by
    funext X
    rw [rho_eq_rhoM]
    rfl
  rw [e]
  exact YMFlow.Lib.Taylor.contDiff_rhoM.comp
    (((YMFlow.Lib.Taylor.contDiff_expM.comp (YMFlow.Lib.SUChart.iota N).contDiff).mul contDiff_const).prodMk
      contDiff_const)

/-- The cutoff of the coarse field. -/
def cutV {L : ℕ+} (bθ : ContDiffBump (0 : ℝ)) (V : Field (Torus L) (SU N)) : ℝ :=
  ∏ f, bθ (rho (V f))

/-- The coefficient as a function of the coarse field on the whole torus. -/
def globF (H : HaarChart N) {L : ℕ+} (bθ : ContDiffBump (0 : ℝ)) (γ : Field (Torus L) (Lie N) → ℝ)
    (V : Field (Torus L) (SU N)) : ℝ :=
  cutV bθ V * γ (fun f => H.inv ((V f : SU N) : Matrix (Fin N) (Fin N) ℂ))

theorem contDiff_cutV_chart {L : ℕ+} (bθ : ContDiffBump (0 : ℝ)) (U : Field (Torus L) (SU N)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun a : Field (Torus L) (Lie N) => cutV bθ (HS.expMul a U)) := by
  unfold cutV
  exact contDiff_prod fun f _ => bθ.contDiff.comp ((contDiff_rho_mul (U f)).comp (contDiff_apply ℝ (Lie N) f))

theorem contDiffAt_inv_mul (H : HaarChart N) {X₀ : Lie N} (hX : ‖X₀‖ < H.r) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun X : Lie N => H.inv ((expSU X * expSU X₀ : SU N) : Matrix (Fin N) (Fin N) ℂ)) 0 := by
  have hs := H.inv_smooth X₀ (by rw [mem_ball, dist_zero_right]; exact hX)
  have hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun X : Lie N =>
      NormedSpace.exp (YMFlow.Lib.SUChart.iota N X) * (expSU X₀ : Matrix (Fin N) (Fin N) ℂ)) :=
    (YMFlow.Lib.Taylor.contDiff_expM.comp (YMFlow.Lib.SUChart.iota N).contDiff).mul contDiff_const
  have h0 : NormedSpace.exp (YMFlow.Lib.SUChart.iota N 0) * (expSU X₀ : Matrix (Fin N) (Fin N) ℂ) =
      (expSU X₀ : Matrix (Fin N) (Fin N) ℂ) := by
    rw [map_zero, NormedSpace.exp_zero, one_mul]
  rw [← h0] at hs
  exact hs.comp (0 : Lie N) hm.contDiffAt

/-- **The globalised coefficient is smooth.** -/
theorem isSmoothT_globF (H : HaarChart N) {L : ℕ+} (bθ : ContDiffBump (0 : ℝ)) {γ : Field (Torus L) (Lie N) → ℝ}
    (hγ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ)
    (hb : ∀ V : SU N, rho V ≤ bθ.rOut → ∃ X : Lie N, ‖X‖ < H.r ∧ expSU X = V) :
    IsSmoothT (globF H bθ γ) := by
  rw [← YMFlow.Lib.Haar.isSmooth_iff_isSmoothT]
  intro U
  show ContDiffAt ℝ _ (fun a => cutV bθ (HS.expMul a U) *
    γ (fun f => H.inv ((HS.expMul a U f : SU N) : Matrix (Fin N) (Fin N) ℂ))) 0
  by_cases hU : ∃ f, bθ.rOut < rho (U f)
  · obtain ⟨f, hf⟩ := hU
    have hc : ContinuousAt (fun a : Field (Torus L) (Lie N) => rho (expSU (a f) * U f)) 0 :=
      ((contDiff_rho_mul (U f)).continuous.comp (continuous_apply f)).continuousAt
    have h0 : bθ.rOut < rho (expSU ((0 : Field (Torus L) (Lie N)) f) * U f) := by
      rw [Pi.zero_apply, YMFlow.Lib.SUChart.expSU_zero', one_mul]; exact hf
    have hev := hc.eventually (lt_mem_nhds h0)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hev] with a ha
    have hz : bθ (rho (expSU (a f) * U f)) = 0 :=
      bθ.zero_of_le_dist (by rw [dist_zero_right, Real.norm_eq_abs]; exact ha.le.trans (le_abs_self _))
    rw [cutV, Finset.prod_eq_zero (Finset.mem_univ f) hz, zero_mul]
  · push Not at hU
    choose X hX hXe using fun f => hb (U f) (hU f)
    have hUe : U = fun f => expSU (X f) := funext fun f => (hXe f).symm
    subst hUe
    refine (contDiff_cutV_chart bθ _).contDiffAt.mul ?_
    refine hγ.contDiffAt.comp (0 : Field (Torus L) (Lie N)) (contDiffAt_pi.2 fun f => ?_)
    exact ContDiffAt.comp (g := fun Y : Lie N => H.inv ((expSU Y * expSU (X f) : SU N) : Matrix (Fin N) (Fin N) ℂ))
      (f := fun a : Field (Torus L) (Lie N) => a f) (0 : Field (Torus L) (Lie N)) (contDiffAt_inv_mul H (hX f))
      (contDiff_apply ℝ (Lie N) f).contDiffAt

theorem globF_expField (H : HaarChart N) {L : ℕ+} (bθ : ContDiffBump (0 : ℝ)) (γ : Field (Torus L) (Lie N) → ℝ)
    {B : Field (Torus L) (Lie N)} (hB : ∀ f, ‖B f‖ < H.r) (hc : ∀ f, rho (expSU (B f)) ≤ bθ.rIn) :
    globF H bθ γ (expField B) = γ B := by
  unfold globF cutV
  rw [Finset.prod_eq_one fun f _ => bθ.one_of_mem_closedBall (by
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by
      rw [YMFlow.Lib.Misc.rho_eq_absSU_sq]; positivity)]
    exact hc f), one_mul]
  congr 1
  funext f
  exact H.inv_left (B f) (by rw [mem_ball, dist_zero_right]; exact hB f)

/-- **`IsLaplaceCoeffs` from the expansion in the coordinates `V = exp B`.** -/
theorem isLaplaceCoeffs_of_nice (K : Construction N ε) (hLR : _root_.YMFlow.M2.LaplaceRadius.Stmt N ε K)
    {L : ℕ+} (W : Fin 3 → LocalAction N c Cj) {γ : Fin 4 → Field (Torus L) (Lie N) → ℝ}
    (hγ : YMFlow.Lib.Laplace.NiceExp K W L γ) : ∃ F, IsLaplaceCoeffs K W L F := by
  obtain ⟨ε₀, hε₀, -, -, ⟨⟨H, hHr⟩, hchart⟩, -⟩ := hLR c Cj 0
  set t := ε₀ ^ 2 / 2 with ht
  have ht0 : 0 < t := by positivity
  set bθ : ContDiffBump (0 : ℝ) := ⟨t / 2, t, by positivity, by linarith⟩ with hbθ
  have hbin : bθ.rIn = t / 2 := rfl
  have hbout : bθ.rOut = t := rfl
  have hsq : ∀ V : SU N, rho V ≤ t → absSU V ≤ ε₀ := fun V hV => by
    rw [YMFlow.Lib.Misc.rho_eq_absSU_sq, ht] at hV
    have h0 : 0 ≤ absSU V := Real.sqrt_nonneg _
    nlinarith
  have hb : ∀ V : SU N, rho V ≤ bθ.rOut → ∃ X : Lie N, ‖X‖ < H.r ∧ expSU X = V := fun V hV => by
    obtain ⟨X, ⟨hX, hXe⟩, -⟩ := hchart ε₀ hε₀ le_rfl V (hsq V (hbout ▸ hV))
    exact ⟨X, by linarith, hXe⟩
  obtain ⟨hγs, c₀, hc₀, hc₀δ, hexp⟩ := hγ
  refine ⟨fun h => globF H bθ (γ h), fun h => isSmoothT_globF H bθ (hγs h) hb, c₀, hc₀, hc₀δ,
    fun c' hc' hcc => ?_⟩
  obtain ⟨r, C, β₀, κ, hr, hβ₀, hbd⟩ := hexp c' hc' hcc
  set c'' := min (r / 2) (ε₀ / 2) with hc''
  have hc''0 : 0 < c'' := lt_min (by positivity) (by positivity)
  refine ⟨c'', C, β₀, κ, hc''0, hβ₀, fun β hβ V hV => ?_⟩
  choose B hB hBe using fun f => (hchart c'' hc''0 (by linarith [min_le_right (r / 2) (ε₀ / 2)]) (V f)
    (hV f)).exists
  have hVB : V = expField B := funext fun f => (hBe f).symm
  have hBn : ‖B‖ ≤ r := (pi_norm_le_iff_of_nonneg hr.le).2 fun f =>
    (hB f).trans (by linarith [min_le_left (r / 2) (ε₀ / 2)])
  have hF : ∀ h, globF H bθ (γ h) V = γ h B := fun h => by
    rw [hVB]
    refine globF_expField H bθ (γ h) (fun f => ?_) (fun f => ?_)
    · linarith [hB f, min_le_right (r / 2) (ε₀ / 2)]
    · rw [hBe f, YMFlow.Lib.Misc.rho_eq_absSU_sq, hbin, ht]
      have h1 := hV f
      have h2 : c'' ≤ ε₀ / 2 := min_le_right _ _
      have h3 : 0 ≤ absSU (V f) := Real.sqrt_nonneg _
      nlinarith
  simp only [hF]
  rw [hVB]
  exact hbd β hβ B hBn

end YMFlow.M3.Proofs.Reproduction
