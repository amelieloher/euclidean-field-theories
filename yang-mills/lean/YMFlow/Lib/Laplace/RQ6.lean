module

public import YMFlow.M1.Defs.Event
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart09
public import YMFlow.Lib.Taylor.Taylor01

/-!
# Re-centering the exponential coordinates

With a chart `H` of Haar measure (its smooth local inverse `H.inv` of `exp`): if `a ↦ f(exp(a)·exp(A₀))` is `C^n`
at `a = 0`, then `A ↦ f(exp(A))` is `C^n` at `A₀`. The coordinate change is `A ↦ H.inv(exp(A) exp(A₀)⁻¹)`.

Taken from `YMFlow.M3.Proofs.Reproduction.Recenter`, only the declarations
that the requested files need.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open scoped Matrix.Norms.Frobenius

namespace YMFlow.Lib.Laplace

variable {N : ℕ}

/-- The matrix `exp(X) exp(X₀)⁻¹`. -/
def relMat (X X₀ : Lie N) : YMFlow.Lib.SUChart.Mat N :=
  NormedSpace.exp X.mat * star (NormedSpace.exp X₀.mat)

theorem contDiff_relMat (X₀ : Lie N) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun X : Lie N => relMat X X₀) :=
  (YMFlow.Lib.Taylor.contDiff_expM.comp (YMFlow.Lib.SUChart.iota N).contDiff).mul contDiff_const

theorem relMat_eq (X X₀ : Lie N) :
    relMat X X₀ = ((expSU X * (expSU X₀)⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) := by
  show _ = (expSU X : Matrix (Fin N) (Fin N) ℂ) * ((expSU X₀)⁻¹ : SU N)
  rw [YMFlow.Lib.SUChart.coe_inv_SU]
  rfl

theorem relMat_self (X₀ : Lie N) : relMat X₀ X₀ = ((expSU (0 : Lie N) : SU N) : Matrix (Fin N) (Fin N) ℂ) := by
  rw [relMat_eq, mul_inv_cancel, YMFlow.Lib.SUChart.expSU_zero']

/-- Near `X₀`, `exp(X) exp(X₀)⁻¹` lies in the image of the chart ball. -/
theorem eventually_relMat (H : HaarChart N) (X₀ : Lie N) :
    ∀ᶠ X in 𝓝 X₀, expSU X * (expSU X₀)⁻¹ ∈ expSU '' ball (0 : Lie N) H.r := by
  have hc : Continuous fun X : Lie N => expSU X * (expSU X₀)⁻¹ :=
    YMFlow.Lib.SUChart.continuous_expSU.mul continuous_const
  have h1 : expSU X₀ * (expSU X₀)⁻¹ ∈ expSU '' ball (0 : Lie N) H.r := by
    rw [mul_inv_cancel]
    exact ⟨0, mem_ball_self H.r_pos, YMFlow.Lib.SUChart.expSU_zero'⟩
  exact hc.continuousAt.eventually_mem (H.image_open.mem_nhds h1)

/-- The coordinate change `X ↦ H.inv(exp(X) exp(X₀)⁻¹)`. -/
def zChange (H : HaarChart N) (X₀ X : Lie N) : Lie N := H.inv (relMat X X₀)

theorem zChange_self (H : HaarChart N) (X₀ : Lie N) : zChange H X₀ X₀ = 0 := by
  rw [zChange, relMat_self, H.inv_left 0 (mem_ball_self H.r_pos)]

theorem contDiffAt_zChange (H : HaarChart N) (X₀ : Lie N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (zChange H X₀) X₀ := by
  have h := H.inv_smooth 0 (mem_ball_self H.r_pos)
  rw [← relMat_self X₀] at h
  exact h.comp (f := fun X : Lie N => relMat X X₀) X₀ (contDiff_relMat X₀).contDiffAt

theorem eventually_zChange (H : HaarChart N) (X₀ : Lie N) :
    ∀ᶠ X in 𝓝 X₀, expSU (zChange H X₀ X) * expSU X₀ = expSU X := by
  filter_upwards [eventually_relMat H X₀] with X hX
  obtain ⟨Y, hY, hYe⟩ := hX
  have hz : zChange H X₀ X = Y := by
    rw [zChange, relMat_eq, ← hYe, H.inv_left Y hY]
  rw [hz, hYe, inv_mul_cancel_right]

/-- **Re-centering.** -/
theorem contDiffAt_recenter {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type} [Fintype ι]
    (H : HaarChart N) (f : (ι → SU N) → F) (A₀ : ι → Lie N) {n : ℕ∞}
    (hf : ContDiffAt ℝ n (fun a : ι → Lie N => f (fun e => expSU (a e) * expSU (A₀ e))) 0) :
    ContDiffAt ℝ n (fun A : ι → Lie N => f (fun e => expSU (A e))) A₀ := by
  set Z : (ι → Lie N) → (ι → Lie N) := fun A e => zChange H (A₀ e) (A e) with hZ
  have hZc : ContDiffAt ℝ n Z A₀ := by
    refine contDiffAt_pi.2 fun e => ?_
    exact ((contDiffAt_zChange H (A₀ e)).comp A₀ (contDiff_apply ℝ (Lie N) e).contDiffAt).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hZ0 : Z A₀ = 0 := funext fun e => zChange_self H (A₀ e)
  have hev : ∀ᶠ A in 𝓝 A₀, (fun e => expSU (Z A e) * expSU (A₀ e)) = fun e => expSU (A e) := by
    have h : ∀ e, ∀ᶠ A in 𝓝 A₀, expSU (Z A e) * expSU (A₀ e) = expSU (A e) := fun e =>
      ((continuous_apply e).continuousAt (x := A₀)).eventually (eventually_zChange H (A₀ e))
    filter_upwards [Filter.eventually_all.2 h] with A hA
    exact funext hA
  have hf' : ContDiffAt ℝ n (fun a : ι → Lie N => f (fun e => expSU (a e) * expSU (A₀ e))) (Z A₀) := by
    rw [hZ0]; exact hf
  have hcomp : ContDiffAt ℝ n ((fun a : ι → Lie N => f (fun e => expSU (a e) * expSU (A₀ e))) ∘ Z) A₀ :=
    hf'.comp A₀ hZc
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hev] with A hA
  simp only [Function.comp, hA]

end YMFlow.Lib.Laplace
