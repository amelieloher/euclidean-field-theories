module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S12.ChainRule
import Phi44.Proofs.S1314.TwoGrad.LiftedTest
import Phi44.Proofs.S1314.TwoGrad.WeakDomain

/-!
# Real lifted amplitudes

The bounded real tests remain real after forward conditioning.
The noise-score estimate gives the two bounds on the lifted
amplitude in line 5271.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

private theorem partialAt_re {X : Type*} [Fintype X] [DecidableEq X]
    {f : (X → ℝ) → ℂ} (hf : Differentiable ℝ f) (x : X) (φ : X → ℝ) :
    partialAt (fun ψ => (f ψ).re) x φ = (partialAt f x φ).re := by
  have hh := Complex.reCLM.hasFDerivAt.comp φ (hf φ).hasFDerivAt
  change HasFDerivAt (fun ψ => (f ψ).re) _ φ at hh
  rw [partialAt, hh.fderiv, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, ← partialAt]

/-- At each spin field, lift a measurable bounded real test and
retain the real gradient estimate of the score. -/
public theorem real_noise_score_lift (hScore : NoiseScore.Stmt) (hLaw : LiftLaw.Stmt)
    (b : ℕ) [NeZero b] :
    ∃ K > (0 : ℝ), ∀ (Q M : ℕ) [NeZero Q] (mass g : ℝ),
      let C := depthChain b Q M mass g
      ∀ (j : ℕ) (h : 0 + (j + 1) ≤ C.M + 1)
        (v : TorusField (C.extSide (0 + (j + 1))) → ℂ), Measurable v →
        (∀ ψ, (v ψ).im = 0) →
        ∀ a : ℝ, 0 ≤ a → (∀ ψ, ‖v ψ‖ ≤ a) →
        let f := C.condExpDown 0 (j + 1) h v
        let θ := fun φ => (f φ).re
        Differentiable ℝ θ ∧ (∀ φ, (θ φ : ℂ) = f φ) ∧ (∀ φ, |θ φ| ≤ a) ∧
          (∀ φ, ∑ x, partialAt θ x φ ^ 2 ≤ (Real.sqrt K * a / C.extEll (j + 1)) ^ 2) := by
  obtain ⟨K,hK,h⟩ := noise_score_bounded_lift hScore hLaw b
  refine ⟨K,hK,?_⟩
  intro Q M _ mass g C j hj v hv hr a ha haB f θ
  obtain ⟨hd,hB,hgrad⟩ := h Q M mass g j hj v hv a haB
  have hfR (φ : TorusField (C.extSide 0)) : (θ φ : ℂ) = f φ := by
    have hvEq : (fun ψ => (((v ψ).re : ℝ) : ℂ)) = v := by
      funext ψ
      apply Complex.ext
      · exact Complex.ofReal_re _
      · rw [Complex.ofReal_im, hr]
    have he : (((∫ ψ, (v ψ).re ∂C.forwardLaw 0 (j + 1) hj φ) : ℝ) : ℂ) =
        ∫ ψ, v ψ ∂C.forwardLaw 0 (j + 1) hj φ := by
      rw [← integral_complex_ofReal, hvEq]
    change (((f φ).re : ℝ) : ℂ) = f φ
    change ((∫ ψ, v ψ ∂C.forwardLaw 0 (j + 1) hj φ).re : ℂ) = _
    rw [← he, Complex.ofReal_re]
    exact he
  refine ⟨Complex.reCLM.differentiable.comp hd, hfR, fun φ => (Complex.abs_re_le_norm _).trans (hB φ), ?_⟩
  intro φ
  have hh (x : TorusSite (C.extSide 0)) : partialAt θ x φ ^ 2 ≤ ‖partialAt f x φ‖ ^ 2 := by
    change partialAt (fun φ => (f φ).re) x φ ^ 2 ≤ _
    rw [partialAt_re hd, ← sq_abs (partialAt f x φ).re]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  have he : (Real.sqrt K * a / C.extEll (j + 1)) ^ 2 = K / C.extEll (j + 1) ^ 2 * a ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hK.le, mul_div_right_comm]
  rw [he]
  exact (Finset.sum_le_sum fun x _ => hh x).trans (hgrad φ)

end Phi44.Proofs.TwoGrad
