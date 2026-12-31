module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The second derivative of a composition at a critical point

`D²(Ψ ∘ w)(0)[m₀, m₁] = D²Ψ(w 0)[w'm₀, w'm₁] + DΨ(w 0)[D²w(0)[m₀, m₁]]`, so `= D²Ψ(w 0)[w'm₀, w'm₁]` when
`DΨ(w 0) = 0`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open Filter Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_fderiv_comp {Ψ : F → ℝ} {w : E → F} {x : E} (hΨ : ContDiffAt ℝ 2 Ψ (w x))
    (hw : ContDiffAt ℝ 2 w x) (m₀ m₁ : E) :
    fderiv ℝ (fderiv ℝ (Ψ ∘ w)) x m₀ m₁ =
      fderiv ℝ (fderiv ℝ Ψ) (w x) (fderiv ℝ w x m₀) (fderiv ℝ w x m₁) +
        fderiv ℝ Ψ (w x) (fderiv ℝ (fderiv ℝ w) x m₀ m₁) := by
  have h2 : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have h1 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have hΨe : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Ψ (w y) :=
    hw.continuousAt.eventually ((hΨ.eventually (by simp)).mono fun z hz => hz.differentiableAt h2)
  have hwe : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ w y :=
    (hw.eventually (by simp)).mono fun z hz => hz.differentiableAt h2
  have heq : fderiv ℝ (Ψ ∘ w) =ᶠ[𝓝 x] fun y => (fderiv ℝ Ψ (w y)).comp (fderiv ℝ w y) :=
    (hΨe.and hwe).mono fun y hy => fderiv_comp y hy.1 hy.2
  have hdΨ : HasFDerivAt (fun y => fderiv ℝ Ψ (w y))
      ((fderiv ℝ (fderiv ℝ Ψ) (w x)).comp (fderiv ℝ w x)) x := by
    have a := (hΨ.fderiv_right h1).differentiableAt (by norm_num)
    exact a.hasFDerivAt.comp x (hw.differentiableAt h2).hasFDerivAt
  have hdw : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) x) x :=
    ((hw.fderiv_right h1).differentiableAt (by norm_num)).hasFDerivAt
  have hc := hdΨ.clm_comp hdw
  rw [heq.fderiv_eq, hc.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  ring

/-- At a critical point: `D²(Ψ ∘ w)(x)[m₀, m₁] = D²Ψ(w x)[w'm₀, w'm₁]`. -/
theorem iteratedFDeriv_two_comp_crit {Ψ : F → ℝ} {w : E → F} {x : E} (hΨ : ContDiffAt ℝ 2 Ψ (w x))
    (hw : ContDiffAt ℝ 2 w x) (hcrit : fderiv ℝ Ψ (w x) = 0) (m : Fin 2 → E) :
    iteratedFDeriv ℝ 2 (Ψ ∘ w) x m = iteratedFDeriv ℝ 2 Ψ (w x) (fun i => fderiv ℝ w x (m i)) := by
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, fderiv_fderiv_comp hΨ hw, hcrit]
  simp

/-- At a critical point the composition is critical. -/
theorem fderiv_comp_crit {Ψ : F → ℝ} {w : E → F} {x : E} (hΨ : DifferentiableAt ℝ Ψ (w x))
    (hw : DifferentiableAt ℝ w x) (hcrit : fderiv ℝ Ψ (w x) = 0) : fderiv ℝ (Ψ ∘ w) x = 0 := by
  rw [fderiv_comp x hΨ hw, hcrit, ContinuousLinearMap.zero_comp]

end YMFlow.M3.Proofs.VacuumGraphs
