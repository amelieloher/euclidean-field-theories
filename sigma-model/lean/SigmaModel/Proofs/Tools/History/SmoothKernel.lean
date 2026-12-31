module

public import SigmaModel.Statements.Lift.One
public import SigmaModel.Defs.Lift.Products
public import SigmaModel.Proofs.Tools.History.RotationDerivative
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Smooth lift kernels have bounded, measurable coefficients and finite-law moments
(L3995, L4016–L4020). Use these lemmas for coefficient functions on pairs of spin
configurations and their pullbacks to histories. -/

public section

open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.Elementwise

namespace SigmaModel.Tools

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

omit [Fintype X] [Fintype Y] in
private theorem ambient_pair_continuous :
    Continuous (fun z : Config X n × Config Y n =>
      (Bg.ambientConfig z.1, Bg.ambientConfig z.2)) := by
  unfold Bg.ambientConfig
  fun_prop

/-- A smooth lift kernel is jointly continuous in its two spin arguments. -/
theorem smoothKernel_continuous {U : LiftKernel X Y n} (hU : LiftSmoothKernel U) :
    Continuous (Function.uncurry U) := by
  obtain ⟨F, hF, he⟩ := hU
  have h := hF.continuous.comp (ambient_pair_continuous (X := X) (Y := Y) (n := n))
  have he' : Function.uncurry U = F ∘ (fun z : Config X n × Config Y n =>
      (Bg.ambientConfig z.1, Bg.ambientConfig z.2)) :=
    funext fun z => (he z.1 z.2).symm
  rw [he']
  exact h

/-- A smooth lift kernel is jointly measurable in both spin configurations. -/
theorem smoothKernel_measurable {U : LiftKernel X Y n} (hU : LiftSmoothKernel U) :
    Measurable (Function.uncurry U) :=
  (smoothKernel_continuous hU).measurable

/-- A single coefficient of a smooth lift kernel is jointly measurable. -/
theorem smoothKernel_coeff_measurable {U : LiftKernel X Y n} (hU : LiftSmoothKernel U)
    (x : LiftLabel X n) (y : LiftLabel Y n) :
    Measurable (fun z : Config X n × Config Y n => U z.1 z.2 x y) := by
  have hm := smoothKernel_measurable hU
  change Measurable (fun z : Config X n × Config Y n =>
    (fun (i : LiftLabel X n) (j : LiftLabel Y n) => U z.1 z.2 i j)) at hm
  exact (measurable_pi_apply y).comp ((measurable_pi_apply x).comp hm)

/-- A scalar entry of a smooth lift kernel has a smooth ambient extension. -/
theorem smoothKernel_coeff_smooth {U : LiftKernel X Y n} (hU : LiftSmoothKernel U)
    (x : LiftLabel X n) (y : LiftLabel Y n) :
    ∃ F : ((X → Amb n) × (Y → Amb n)) → ℝ, ContDiff ℝ (⊤ : ENat) F ∧
      ∀ q V, F (Bg.ambientConfig q, Bg.ambientConfig V) = U q V x y := by
  obtain ⟨F, hF, he⟩ := hU
  exact ⟨fun z => F z x y, contDiff_pi.mp (contDiff_pi.mp hF x) y,
    fun q V => congrFun (congrFun (he q V) x) y⟩

/-- A smooth lift acting on a smooth scalar at fixed array preserves smoothness. -/
theorem liftAlong_smooth {U : LiftKernel X Y n} (hU : LiftSmoothKernel U)
    (A : LiftLabel Y n → ℝ) {F : Config X n → Config Y n → ℝ}
    (hF : ∃ f : ((X → Amb n) × (Y → Amb n)) → ℝ, ContDiff ℝ (⊤ : ENat) f ∧
      ∀ q V, f (Bg.ambientConfig q, Bg.ambientConfig V) = F q V) :
    ∃ G : ((X → Amb n) × (Y → Amb n)) → ℝ, ContDiff ℝ (⊤ : ENat) G ∧
      ∀ q V, G (Bg.ambientConfig q, Bg.ambientConfig V) = liftAlong U A F q V := by
  classical
  obtain ⟨M, hM, eM⟩ := hU
  have hleft (α : LiftLabel X n) := basisDeriv_smooth_left α hF
  have hright (α : LiftLabel Y n) := basisDeriv_smooth_right α hF
  choose l hl el using hleft
  choose r hr er using hright
  let G (p : (X → Amb n) × (Y → Amb n)) :=
    (∑ α, (M p *ᵥ A) α * l α p) + ∑ α, A α * r α p
  have hvec (α : LiftLabel X n) :
      ContDiff ℝ (⊤ : ENat) (fun p => (M p *ᵥ A) α) := by
    unfold Matrix.mulVec dotProduct
    exact ContDiff.sum fun γ _ =>
      (contDiff_pi.mp (contDiff_pi.mp hM α) γ).mul contDiff_const
  refine ⟨G, ?_, ?_⟩
  · exact (ContDiff.sum fun α _ => (hvec α).mul (hl α)).add
      (ContDiff.sum fun α _ => contDiff_const.mul (hr α))
  · intro q V
    simp only [G, eM, el, er, liftAlong]

end SigmaModel.Tools

