module

public import KPZ.Proofs.Sec05.Gauss.Closure
import KPZ.Proofs.Sec05.Gauss.Config
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
Extending an estimate on compact tests to the Gaussian jet closure in the
fixed statement.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology

namespace KPZ

/-- The squared partial gradients are the coordinate energy of a smooth test. -/
public theorem gauss_gradSq_eq_coords {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : Differentiable ℝ f) (Y : Fin n → Plane) : gradSq f Y =
      ∑ i, ‖gradient (fun y => f (Function.update Y i y)) (Y i)‖ ^ 2 := by
  unfold gradSq
  apply Finset.sum_congr rfl
  intro i _
  have hU : Function.update Y i (Y i) = Y := Function.update_eq_self _ _
  have hD : fderiv ℝ (fun y => f (Function.update Y i y)) (Y i) =
      (fderiv ℝ f Y).comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => Plane) i) := by
    have hF' := ((hf (Function.update Y i (Y i))).hasFDerivAt).comp (Y i)
      (hasFDerivAt_update (𝕜 := ℝ) Y (i := i) (Y i))
    have hL : ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ Plane)) =
        ContinuousLinearMap.single ℝ (fun _ : Fin n => Plane) i := by
      ext z j
      by_cases hj : j = i
      · subst j
        simp
      · simp [Pi.single_eq_of_ne hj]
    simpa only [hU, hL, Function.comp_def] using hF'.fderiv
  rw [← hD, ← toDual_gradient, (InnerProductSpace.toDual ℝ Plane).norm_map]

/-- The form bound on compact smooth functions extends to the closed jet
space, using the boundedness of the potential. -/
public theorem gauss_transfer_jets {n : ℕ} {w : (Fin n → Plane) → ℝ} {C : ℝ}
    (hw : MemLp w ⊤ (stdGaussianConfig n))
    (hcore : ∀ f : (Fin n → Plane) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ Y, (w Y * f Y ^ 2 - gradSq f Y) ∂stdGaussianConfig n) ≤
        C * ∫ Y, f Y ^ 2 ∂stdGaussianConfig n) :
    ∀ q ∈ closure (smoothGaussianJets n),
      (∫ Y, (w Y * q.1 Y ^ 2 - ∑ i, ‖q.2 Y i‖ ^ 2) ∂stdGaussianConfig n) ≤
        C * ∫ Y, q.1 Y ^ 2 ∂stdGaussianConfig n := by
  let μ := stdGaussianConfig n
  let F (q : GaussianJet n) :=
    ∫ Y, (w Y * q.1 Y ^ 2 - ∑ i, ‖q.2 Y i‖ ^ 2) ∂μ
  let G (q : GaussianJet n) := C * ∫ Y, q.1 Y ^ 2 ∂μ
  have hc : IsClosed {q : GaussianJet n | F q ≤ G q} :=
    isClosed_le (gaussianJetForm_continuous hw) (continuous_const.mul (gaussianJetValueSq_continuous n))
  refine fun q hq => closure_minimal ?_ hc hq
  rintro q ⟨f, hf, hfc, hq₀, hq₁⟩
  have he₀ : (fun Y => q.1 Y ^ 2) =ᵐ[μ] fun Y => f Y ^ 2 :=
    hq₀.mono (fun _ hx => congrArg (fun y : ℝ => y ^ 2) hx)
  have he₁ : (fun Y => w Y * q.1 Y ^ 2 - ∑ i, ‖q.2 Y i‖ ^ 2) =ᵐ[μ]
      fun Y => w Y * f Y ^ 2 - gradSq f Y := by
    filter_upwards [hq₀, hq₁] with Y h₀ h₁
    rw [h₀, h₁, gauss_gradSq_eq_coords (hf.differentiable (by simp))]
  change F q ≤ G q
  exact (integral_congr_ae he₁).trans_le ((hcore f hf hfc).trans_eq
    (congrArg (C * ·) (integral_congr_ae he₀).symm))

end KPZ
