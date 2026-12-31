module

public import YMFlow.Lib.Laplace.RQ6
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# A critical point in the coordinates `exp(a)U` is critical in the exponential coordinates

If `U = exp(A₀)` (`|A₀_e| < r` of the chart) and `s ↦ Φ(exp(s X_e) U)` has derivative `0` at `0` for the links
`e ∈ S`, and `A ↦ Φ(exp A)` is differentiable at `A₀`, then its derivative at `A₀` vanishes in the directions
supported in `S`. The coordinates `a ↦ exp(a)U` and `A ↦ exp A` are related near `A₀` by `zChange` and by
`a ↦ H.inv(exp(a)U)`.

Taken from `YMFlow.M3.Proofs.Reproduction.CritPt`, only the declarations
that the requested files need.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open scoped Matrix.Norms.Frobenius

namespace YMFlow.Lib.Laplace

variable {N : ℕ}

/-- The inverse coordinate change `a ↦ H.inv(exp(a) U)`. -/
def invChange (H : HaarChart N) (U : SU N) (X : Lie N) : Lie N :=
  H.inv (((expSU X * U : SU N)) : Matrix (Fin N) (Fin N) ℂ)

theorem contDiffAt_invChange (H : HaarChart N) {A₀ : Lie N} (hA₀ : ‖A₀‖ < H.r) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (invChange H (expSU A₀)) 0 := by
  have hA : A₀ ∈ ball (0 : Lie N) H.r := by rwa [mem_ball, dist_zero_right]
  have h := H.inv_smooth A₀ hA
  have hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun X : Lie N => (((expSU X * expSU A₀ : SU N)) : Matrix (Fin N) (Fin N) ℂ)) :=
    (YMFlow.Lib.Taylor.contDiff_expM.comp (YMFlow.Lib.SUChart.iota N).contDiff).mul contDiff_const
  have h0 : (((expSU (0 : Lie N) * expSU A₀ : SU N)) : Matrix (Fin N) (Fin N) ℂ) =
      ((expSU A₀ : SU N) : Matrix (Fin N) (Fin N) ℂ) := by
    rw [YMFlow.Lib.SUChart.expSU_zero', one_mul]
  rw [← h0] at h
  exact h.comp (0 : Lie N) hm.contDiffAt

theorem invChange_zero (H : HaarChart N) {A₀ : Lie N} (hA₀ : ‖A₀‖ < H.r) :
    invChange H (expSU A₀) 0 = A₀ := by
  rw [invChange, YMFlow.Lib.SUChart.expSU_zero', one_mul]
  exact H.inv_left A₀ (by rwa [mem_ball, dist_zero_right])

theorem eventually_invChange (H : HaarChart N) {A₀ : Lie N} (hA₀ : ‖A₀‖ < H.r) :
    ∀ᶠ X in 𝓝 (0 : Lie N), expSU (invChange H (expSU A₀) X) = expSU X * expSU A₀ := by
  have hc : Continuous fun X : Lie N => expSU X * expSU A₀ :=
    YMFlow.Lib.SUChart.continuous_expSU.mul continuous_const
  have h1 : expSU (0 : Lie N) * expSU A₀ ∈ expSU '' ball (0 : Lie N) H.r := by
    rw [YMFlow.Lib.SUChart.expSU_zero', one_mul]
    exact ⟨A₀, by rwa [mem_ball, dist_zero_right], rfl⟩
  filter_upwards [hc.continuousAt.eventually_mem (H.image_open.mem_nhds h1)] with X hX
  obtain ⟨Y, hY, hYe⟩ := hX
  rw [invChange, ← hYe, H.inv_left Y hY]

/-- **Critical points in the two coordinates.** -/
theorem fderiv_exp_eq_zero_of_crit (H : HaarChart N) {ι : Type} [Fintype ι] [DecidableEq ι]
    (Φ : (ι → SU N) → ℝ) (A₀ : ι → Lie N) (hA₀ : ∀ e, ‖A₀ e‖ < H.r)
    (hΦ : DifferentiableAt ℝ (fun A : ι → Lie N => Φ (fun e => expSU (A e))) A₀) (S : Finset ι)
    (hcrit : ∀ e ∈ S, ∀ X : Lie N, HasDerivAt
      (fun s : ℝ => Φ (fun e' => expSU ((s • Pi.single e X : ι → Lie N) e') * expSU (A₀ e'))) 0 0)
    (D : ι → Lie N) (hD : ∀ e ∉ S, D e = 0) :
    fderiv ℝ (fun A : ι → Lie N => Φ (fun e => expSU (A e))) A₀ D = 0 := by
  set Ψ : (ι → Lie N) → ℝ := fun A => Φ (fun e => expSU (A e)) with hΨ
  set g : (ι → Lie N) → ℝ := fun a => Φ (fun e => expSU (a e) * expSU (A₀ e)) with hg
  set Z : (ι → Lie N) → (ι → Lie N) := fun A e => zChange H (A₀ e) (A e) with hZ
  set Y : (ι → Lie N) → (ι → Lie N) := fun a e => invChange H (expSU (A₀ e)) (a e) with hY
  have hZd : ∀ e, HasFDerivAt (fun X => zChange H (A₀ e) X) (fderiv ℝ (zChange H (A₀ e)) (A₀ e)) (A₀ e) :=
    fun e => ((contDiffAt_zChange H (A₀ e)).differentiableAt (by simp)).hasFDerivAt
  have hZD : HasFDerivAt Z (ContinuousLinearMap.pi fun e =>
      (fderiv ℝ (zChange H (A₀ e)) (A₀ e)).comp (ContinuousLinearMap.proj e)) A₀ :=
    hasFDerivAt_pi.2 fun e => HasFDerivAt.comp (g := fun X => zChange H (A₀ e) X)
      (f := fun A : ι → Lie N => A e) A₀ (hZd e) (hasFDerivAt_apply e A₀)
  have hZ0 : Z A₀ = 0 := funext fun e => zChange_self H (A₀ e)
  have hY0 : Y 0 = A₀ := funext fun e => invChange_zero H (hA₀ e)
  have hYd : DifferentiableAt ℝ Y 0 := by
    refine differentiableAt_pi.2 fun e => ?_
    show DifferentiableAt ℝ (invChange H (expSU (A₀ e)) ∘ fun a : ι → Lie N => a e) 0
    exact DifferentiableAt.comp (0 : ι → Lie N)
      ((contDiffAt_invChange H (hA₀ e)).differentiableAt (by simp)) (differentiableAt_apply e 0)
  have hgY : g =ᶠ[𝓝 0] Ψ ∘ Y := by
    have h : ∀ e, ∀ᶠ a in 𝓝 (0 : ι → Lie N),
        expSU (invChange H (expSU (A₀ e)) (a e)) = expSU (a e) * expSU (A₀ e) := fun e =>
      ((continuous_apply e).continuousAt (x := (0 : ι → Lie N))).eventually (eventually_invChange H (hA₀ e))
    filter_upwards [eventually_all.2 h] with a ha
    simp only [hg, hΨ, Function.comp_apply, hY, ha]
  have hgd : DifferentiableAt ℝ g 0 := by
    refine (DifferentiableAt.comp (0 : ι → Lie N) ?_ hYd).congr_of_eventuallyEq hgY
    rw [hY0]; exact hΦ
  have hΨZ : Ψ =ᶠ[𝓝 A₀] g ∘ Z := by
    have h : ∀ e, ∀ᶠ A in 𝓝 A₀, expSU (zChange H (A₀ e) (A e)) * expSU (A₀ e) = expSU (A e) := fun e =>
      ((continuous_apply e).continuousAt (x := A₀)).eventually (eventually_zChange H (A₀ e))
    filter_upwards [eventually_all.2 h] with A hA
    simp only [hg, hΨ, Function.comp_apply, hZ, hA]
  have hsingle : ∀ e ∈ S, ∀ X : Lie N, fderiv ℝ g 0 (Pi.single e X) = 0 := by
    intro e he X
    have hl : HasDerivAt (fun s : ℝ => s • (Pi.single e X : ι → Lie N)) (Pi.single e X) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single e X : ι → Lie N)
    have hg' : HasFDerivAt g (fderiv ℝ g 0) ((0 : ℝ) • (Pi.single e X : ι → Lie N)) := by
      rw [zero_smul]; exact hgd.hasFDerivAt
    have hc := hcrit e he X
    exact (hg'.comp_hasDerivAt (0 : ℝ) hl).unique (by exact hc)
  have hfd : fderiv ℝ Ψ A₀ = (fderiv ℝ g 0).comp (ContinuousLinearMap.pi fun e =>
      (fderiv ℝ (zChange H (A₀ e)) (A₀ e)).comp (ContinuousLinearMap.proj e)) := by
    rw [hΨZ.fderiv_eq]
    have hg0 : HasFDerivAt g (fderiv ℝ g 0) (Z A₀) := by rw [hZ0]; exact hgd.hasFDerivAt
    exact (hg0.comp A₀ hZD).fderiv
  rw [hfd, ContinuousLinearMap.comp_apply]
  have hdec : (ContinuousLinearMap.pi fun e =>
      (fderiv ℝ (zChange H (A₀ e)) (A₀ e)).comp (ContinuousLinearMap.proj e)) D =
      ∑ e ∈ S, Pi.single e (fderiv ℝ (zChange H (A₀ e)) (A₀ e) (D e)) := by
    funext e'
    rw [Finset.sum_apply]
    simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.proj_apply]
    by_cases he' : e' ∈ S
    · rw [Finset.sum_eq_single e' (fun b _ hb => by simp [Ne.symm hb])
        (fun h => absurd he' h)]
      simp
    · rw [hD e' he', map_zero]
      exact (Finset.sum_eq_zero fun b hb => by
        have : b ≠ e' := fun h => he' (h ▸ hb)
        simp [Ne.symm this]).symm
  rw [hdec, map_sum]
  exact Finset.sum_eq_zero fun e he => hsingle e he _

end YMFlow.Lib.Laplace
