module

public import YMFlow.M2.Proofs.FixedField.S3.Phi2
public import YMFlow.M2.Proofs.FixedField.S4.Nest

/-!
# l.fixedfield, helper: the two orders of `Φ_Ba`

Near the flat field (logarithmic coordinates `x` near `0`), `(s, τ) ↦ ρ(e^{su}V_f Q_f(exp(τ Y_e)U)⁻¹)` is `C²` near `0`
(the chart `HBa`), so `∂_τ∂_s = ∂_s∂_τ`, the latter being `Φ_Ba` (`ΦBa_swap`).
-/

@[expose] public section

noncomputable section

open scoped Topology Matrix.Norms.Frobenius
open Filter Set

open YMFlow.Lib.Taylor (XB exists_lgk rB rB_smul rv)

namespace YMFlow.M2.Proofs.FixedField.S4

open YMFlow S3

variable {N : ℕ} {ε : ℝ}

/-- **`Φ_Ba` in the other order**, near the flat field. -/
theorem ΦBa_swap (K : Construction N ε) (f : Link ℤ) (u : Lie N) (e : Link ℤ) (Y : Lie N)
    (S S' : Finset (Link ℤ)) :
    ∀ᶠ x in 𝓝 (0 : (S → Lie N) × (S' → Lie N)),
      deriv (fun τ => deriv (fun s => hBa K f u e Y (expMul (extendZero S x.1) 1)
        (expMul (extendZero S' x.2) 1) s τ) 0) 0 =
        ΦBa K f u e Y (expMul (extendZero S x.1) 1) (expMul (extendZero S' x.2) 1) := by
  obtain ⟨L, hLc, hL⟩ := exists_lgk (N := N) 2
  obtain ⟨δ, hδ, hq⟩ := q_chart K hL
  set z := coarseZ K.b f.1
  set β := rv (XB K) z e Y
  set H := HBa K f.2 u L β
  have hH2 : ContDiffAt ℝ 2 H ((0 : ℝ), (0 : ℝ), (0 : Lie N × (XB K → Lie N))) := by
    exact_mod_cast contDiffAt_HBa K f.2 u hL hLc β
  have hev := eventually_nest hH2
  have hℓ : Tendsto (ellF K f S S') (𝓝 0) (𝓝 0) := by
    have := (ellF K f S S').continuous.tendsto 0
    rwa [map_zero] at this
  filter_upwards [eventually_small K f S S' hδ, hℓ.eventually hev] with x hx hx2
  set p := ellF K f S S' x with hp
  set h2 : ℝ × ℝ → ℝ := fun y =>
    hBa K f u e Y (expMul (extendZero S x.1) 1) (expMul (extendZero S' x.2) 1) y.1 y.2 with hh2
  set G : ℝ × ℝ → ℝ := fun y => H (y.1, y.2, p) with hG
  have hτ : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), ‖y.2 • β‖ < δ := by
    have hc : Continuous (fun y : ℝ × ℝ => ‖y.2 • β‖) := by fun_prop
    have := hc.tendsto 0
    simp only [Prod.snd_zero, zero_smul, norm_zero] at this
    exact this.eventually (gt_mem_nhds hδ)
  have heq : h2 =ᶠ[𝓝 0] G := by
    filter_upwards [hτ] with y hy
    have hb : rB (XB K) z (y.2 • atLink e Y) = y.2 • β := rB_smul _ _ _ _
    have hx' := hx
    rw [hp, ellF_apply] at hx'
    have h1 := hq f.2 z (y.2 • atLink e Y) (extendZero S x.1) (by rw [hb]; exact hy) hx'
    rw [hb] at h1
    show hBa K f u e Y _ _ y.1 y.2 = H (y.1, y.2, p)
    rw [hBa_eq_HBa K f u e Y L _ _ y.1 y.2 h1]
    rfl
  have hGs : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ 2 G y := by
    have hc : Tendsto (fun y : ℝ × ℝ => ((y.1, y.2, p) : ℝ × ℝ × (Lie N × (XB K → Lie N)))) (𝓝 0)
        (𝓝 ((0 : ℝ), (0 : ℝ), p)) := by
      have : Continuous (fun y : ℝ × ℝ => ((y.1, y.2, p) : ℝ × ℝ × (Lie N × (XB K → Lie N)))) := by
        fun_prop
      simpa using this.tendsto 0
    filter_upwards [hc.eventually hx2] with y hy
    have hi : ContDiffAt ℝ 2 (fun y : ℝ × ℝ => ((y.1, y.2, p) : ℝ × ℝ × (Lie N × (XB K → Lie N)))) y := by
      fun_prop
    exact ContDiffAt.comp (g := H)
      (f := fun y : ℝ × ℝ => ((y.1, y.2, p) : ℝ × ℝ × (Lie N × (XB K → Lie N)))) y hy hi
  have hh : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ 2 h2 y := by
    filter_upwards [hGs, heq.eventually_nhds] with y hy hy2
    exact hy.congr_of_eventuallyEq hy2
  exact nested_swap hh

end YMFlow.M2.Proofs.FixedField.S4
