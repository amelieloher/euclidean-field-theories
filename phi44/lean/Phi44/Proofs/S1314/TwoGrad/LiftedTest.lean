module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S12.ChainRule
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A bounded test lifted to the spins

The noise-score bound gives (e.lifted), line 5271, by bounding the
conditional second moment of the clipped test. The forward law is
a probability law and the two conditional integrals are finite.
-/

open Filter MeasureTheory ProbabilityTheory

namespace Phi44.Proofs.TwoGrad

private theorem forward_probability (hLaw : LiftLaw.Stmt) (C : ObservationChain)
    (e d : ℕ) (h : e + d ≤ C.M + 1) (φ : TorusField (C.extSide e)) :
    IsProbabilityMeasure (C.forwardLaw e d h φ) := by
  obtain ⟨S, _, _, hS⟩ := hLaw C e d h
  rw [hS]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_const.add (WithLp.measurable_ofLp _ _)).aemeasurable).mpr inferInstance

/-- Componentwise version of (e.lifted) before absorbing the fixed
noise-score constant into the small coupling. -/
public theorem noise_score_bounded_lift (hScore : NoiseScore.Stmt) (hLaw : LiftLaw.Stmt)
    (b : ℕ) [NeZero b] :
    ∃ K > (0 : ℝ), ∀ (Q M : ℕ) [NeZero Q] (mass g : ℝ),
      let C := depthChain b Q M mass g
      ∀ (j : ℕ) (h : 0 + (j + 1) ≤ C.M + 1)
        (v : TorusField (C.extSide (0 + (j + 1))) → ℂ) (_hv : Measurable v) (a : ℝ),
        (∀ ψ, ‖v ψ‖ ≤ a) →
        let f := C.condExpDown 0 (j + 1) h v
        Differentiable ℝ f ∧ (∀ φ, ‖f φ‖ ≤ a) ∧
          ∀ φ, ∑ x, ‖partialAt f x φ‖ ^ 2 ≤ K / C.extEll (j + 1) ^ 2 * a ^ 2 := by
  obtain ⟨K, hK, hScore⟩ := hScore b
  refine ⟨K, hK, ?_⟩
  intro Q M _ mass g
  dsimp only
  let C := depthChain b Q M mass g
  intro j hj v hv a hval
  obtain ⟨hd, hDer⟩ := hScore Q M mass g j hj v hv ⟨a, hval⟩
  refine ⟨hd, ?_, ?_⟩
  · intro φ
    let ν := C.forwardLaw 0 (j + 1) hj φ
    let _hν : IsProbabilityMeasure ν := forward_probability hLaw C 0 (j + 1) hj φ
    change ‖∫ ψ, v ψ ∂ν‖ ≤ a
    have hi : Integrable v ν := Integrable.of_bound hv.aestronglyMeasurable a (ae_of_all _ hval)
    exact (norm_integral_le_integral_norm v).trans
      ((integral_mono hi.norm (integrable_const a) hval).trans_eq (by simp))
  · intro φ
    let ν := C.forwardLaw 0 (j + 1) hj φ
    have hν : IsProbabilityMeasure ν := forward_probability hLaw C 0 (j + 1) hj φ
    have hs (ψ) : ‖v ψ‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hval ψ) 2
    have hi : Integrable (fun ψ => ‖v ψ‖ ^ 2) ν := by
      exact Integrable.of_bound ((hv.norm.pow_const _).aestronglyMeasurable) (a ^ 2)
        (ae_of_all _ fun ψ => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hs ψ)
    have hunif : (∫ ψ, ((‖v ψ‖ ^ 2 : ℝ) : ℂ) ∂ν).re ≤ a ^ 2 := by
      calc
        _ = ∫ ψ, ‖v ψ‖ ^ 2 ∂ν := by
          exact (congrArg Complex.re (integral_complex_ofReal (μ := ν)
            (f := fun ψ => ‖v ψ‖ ^ 2))).trans (Complex.ofReal_re _)
        _ ≤ _ := by
          simpa only [integral_const, probReal_univ, one_smul] using
            integral_mono hi (integrable_const (a ^ 2)) hs
    exact (hDer φ).trans (mul_le_mul_of_nonneg_left hunif (div_nonneg hK.le (sq_nonneg _)))

end Phi44.Proofs.TwoGrad
