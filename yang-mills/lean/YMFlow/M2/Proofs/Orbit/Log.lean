module

public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Pi
import YMFlow.Lib.SUChart.SUChart11

/-!
# The smooth local logarithm (x.orbit, helper)

For a map `P` into `SU(N)` whose matrix is `C^∞` at `p`, with `P p = 1`, the map `z ↦ logSU (P z)` is `C^∞`
at `p` and `exp (logSU (P z)) = P z` near `p`; its derivative is the derivative of the matrix. The
logarithm is M1's `logSU`; near `1` it is `π ∘ logMat` with `logMat` the `C^∞` local inverse of
`LogRadius` and `π` a continuous linear left inverse of `Lie.mat`. Copied from M2 `GaugeDiff/Curve.lean`
(itself from M1 `Lowest/LogPath.lean`): `expSU_zero`, `expSU_neg`, `logSU_one`, `matL`, `exists_proj`,
`fderiv_log_one`, `contDiff_exp_mat`.
-/

public section

open Matrix Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M2.Proofs.Orbit

variable {N : ℕ}

theorem log_hasDerivAt {c₁ : ℝ} (hc : LogRadius N c₁) (hN : 0 < N) {P : ℝ → SU N} {p : ℝ}
    (hP : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => ((P z : SU N) : Matrix (Fin N) (Fin N) ℂ)) p)
    (h1 : P p = 1) {Y : Lie N}
    (hd : HasDerivAt (fun z => ((P z : SU N) : Matrix (Fin N) (Fin N) ℂ)) Y.mat p) :
    HasDerivAt (fun z => logSU (P z)) Y p := by
  obtain ⟨π, Λ, hπ, hΛ, hfd, heq, -⟩ := Lib.SUChart.log_core hc hN hP h1
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq.symm
  have hg0 : ((P p : SU N) : Matrix (Fin N) (Fin N) ℂ) = 1 := by rw [h1]; rfl
  have hΛ' : HasFDerivAt Λ (fderiv ℝ Λ 1) ((P p : SU N) : Matrix (Fin N) (Fin N) ℂ) := by
    rw [hg0]
    exact (hΛ.differentiableAt (by simp)).hasFDerivAt
  have h2 := hΛ'.comp_hasDerivAt p hd
  have h3 := π.hasFDerivAt.comp_hasDerivAt p h2
  refine h3.congr_deriv ?_
  show π (fderiv ℝ Λ 1 Y.mat) = Y
  rw [hfd]
  exact hπ Y

/-- `log (exp Y) = Y` for small `Y`, along a curve tending to `0`. -/
theorem eventually_log_exp {c₁ : ℝ} (hc : LogRadius N c₁) {E : Type} [TopologicalSpace E]
    {F : E → Lie N} {p : E} (hF : ContinuousAt F p) (h0 : F p = 0) :
    ∀ᶠ z in 𝓝 p, logSU (expSU (F z)) = F z := by
  have h : ∀ᶠ z in 𝓝 p, ‖F z‖ < c₁ := by
    have := (continuous_norm.continuousAt.comp hF)
    have h0' : ‖F p‖ < c₁ := by rw [h0, norm_zero]; exact hc.1
    exact this.eventually (gt_mem_nhds h0')
  filter_upwards [h] with z hz
  exact hc.2.2.2.1 _ hz

end YMFlow.M2.Proofs.Orbit
