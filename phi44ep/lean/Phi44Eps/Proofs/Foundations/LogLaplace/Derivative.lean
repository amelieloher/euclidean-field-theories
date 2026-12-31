module

public import Phi44Eps.Statements.Foundations.P1a.FreeStates
import Phi44Eps.Proofs.Foundations.CumulantDerivative.Derivative
import Phi44Eps.Proofs.Foundations.LogLaplace.Moment
import Phi44Eps.Proofs.Foundations.LogLaplace.Reindex
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.FieldSimp

/-!
# Joint cumulants are the derivatives of the logarithm of the Laplace transform

Proof of `JointCumulantDerivative.Stmt` (paper lines 201, 2799), by induction on the order; the step is `JointCumulantFamilyDerivative` along the line `θ + t e_j`.
Ported from phi44, `Proofs/Foundations/Fnd/Cumul/Laplace.lean`.
-/

open Finset MeasureTheory
open scoped ContDiff Topology

namespace Phi44Eps.Proofs

namespace LogLaplace

variable {Ω J : Type} [MeasurableSpace Ω] [Fintype J] {Y : J → Ω → ℝ} {μ : Measure Ω}

omit [MeasurableSpace Ω] in
private theorem one_bound (x : Ω) : ‖(1 : ℝ)‖ ≤ totalAbs Y x ^ 0 := by simp

private theorem integral_tilted_eq (H : Ω → ℝ) (θ : J → ℝ) :
    ∫ x, H x ∂(μ.tilted fun x => ∑ j, θ j * Y j x) = moment Y μ H θ / moment Y μ (fun _ => 1) θ := by
  rw [integral_tilted]
  simp only [smul_eq_mul, moment, mul_one]
  rw [← integral_div]
  exact integral_congr_ae (.of_forall fun x => by ring)

omit [Fintype J] in
private theorem aemeasurable_prod_family (hY : ∀ j, AEMeasurable (Y j) μ) {ι : Type*} (B : Finset ι) (js : ι → J) :
    AEMeasurable (fun x => ∏ i ∈ B, Y (js i) x) μ :=
  Finset.aemeasurable_fun_prod _ fun i _ => hY (js i)

private theorem moment_one_pos [NeZero μ] (hexp : ∀ θ : J → ℝ, Integrable (fun x => Real.exp (∑ j, θ j * Y j x)) μ) (θ : J → ℝ) :
    0 < moment Y μ (fun _ => 1) θ := by
  simpa only [moment, mul_one] using integral_exp_pos (hexp θ)

/-- One more derivative adds one more entry. -/
private theorem jointCumulant_hasDerivAt [DecidableEq J] [NeZero μ] (hY : ∀ j, AEMeasurable (Y j) μ)
    (hexp : ∀ θ : J → ℝ, Integrable (fun x => Real.exp (∑ j, θ j * Y j x)) μ)
    {l : ℕ} (hl : 1 ≤ l) (θ : J → ℝ) (js : Fin (l + 1) → J) :
    HasDerivAt (fun t : ℝ => jointCumulant (μ.tilted fun x => ∑ j, (θ + t • (Pi.single (js 0) 1 : J → ℝ)) j * Y j x) fun i : Fin l => Y (js i.succ))
      (jointCumulant (μ.tilted fun x => ∑ j, θ j * Y j x) fun i => Y (js i)) 0 := by
  have ha := integrable_exp_totalAbs _ hY hexp
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  have h := jointCumulantFamilyDerivative Ω (fun t => μ.tilted fun x => ∑ j, (θ + t • (Pi.single (js 0) 1 : J → ℝ)) j * Y j x)
    (Fin l) (fun i : Fin l => Y (js i.succ)) (Y (js 0)) Set.univ 0 (fun Q _ => by
      have hN := moment_hasDerivAt hY ha (aemeasurable_prod_family hY Q fun i : Fin l => js i.succ) #Q (norm_prod_bound Y Q _) θ (js 0)
      have hZ := moment_hasDerivAt hY ha (aemeasurable_const (b := (1 : ℝ))) 0 one_bound θ (js 0)
      have hZ0 := (moment_one_pos hexp θ).ne'
      have hd := hN.div hZ (by simpa only [zero_smul, add_zero] using hZ0)
      simp only [integral_tilted_eq]
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      simp only [zero_smul, add_zero, one_mul]
      field_simp)
  simp only [zero_smul, add_zero] at h
  refine (hasDerivWithinAt_univ.mp h).congr_deriv ?_
  rw [← jointCumulant_equiv _ (finSuccEquiv l)]
  congr 1
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> simp

end LogLaplace

open LogLaplace

/-- The derivatives of `log E[exp ∑ₖ tₖFₖ]` are the joint cumulants under the tilted law. -/
public theorem jointCumulantDerivative : JointCumulantDerivative.Stmt := by
  intro Ω _ μ _ κ _ _ F hY hexp
  have ha := integrable_exp_totalAbs _ hY hexp
  have he : (fun θ => Real.log (moment F μ (fun _ => 1) θ)) = logLaplace μ F := by
    funext θ
    simp only [moment, mul_one, logLaplace]
  have hK : ContDiff ℝ ∞ (logLaplace μ F) := by
    have h := (moment_contDiff hY ha _ aemeasurable_const 0 one_bound).log fun θ => (moment_one_pos hexp θ).ne'
    rwa [he] at h
  refine ⟨hK, fun l hl i s => ⟨fun Q => ?_, ?_⟩⟩
  · rw [integrable_tilted_iff (hexp s)]
    exact integrable_moment hY ha (aemeasurable_prod_family hY Q i) #Q (norm_prod_bound F Q i) s
  · induction l, hl using Nat.le_induction generalizing s with
    | base =>
      rw [iteratedFDeriv_one_apply, jointCumulant_fin_one, integral_tilted_eq]
      have h := (moment_hasFDerivAt hY ha (aemeasurable_const (b := (1 : ℝ))) 0 one_bound s).log (moment_one_pos hexp s).ne'
      rw [he] at h
      rw [h.fderiv]
      simp [_root_.sum_apply, Pi.single_apply, div_eq_inv_mul]
    | succ l hl ih =>
      let v : Fin (l + 1) → κ → ℝ := fun j => Pi.single (i j) 1
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ l (logLaplace μ F)) s :=
        (hK.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) s
      change iteratedFDeriv ℝ (l + 1) (logLaplace μ F) s v = _
      rw [hdiff.iteratedFDeriv_succ_apply_left']
      have hline : HasDerivAt (fun t : ℝ => s + t • v 0) (v 0) 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const (v 0)).const_add s).congr_deriv (one_smul ℝ _)
      have hd := (hdiff.continuousMultilinear_apply_const (Fin.tail v)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
      refine hd.unique ((jointCumulant_hasDerivAt hY hexp hl s i).congr_of_eventuallyEq (.of_forall fun t => ?_))
      exact ih (fun j => i j.succ) (s + t • v 0)

end Phi44Eps.Proofs
