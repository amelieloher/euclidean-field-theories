module

public import Phi44.Statements.S8a.Reference

/-! # The two Wick terms in the bare-mass step (paper lines 2237–2239) -/

open MeasureTheory
open scoped Matrix

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N] {m : ℕ}

/-- The conditional mean of the unscaled mass quadratic, and the Hessian
total of its covariance with the quartic term. -/
public theorem zstep_wick_mass (h : GaussianStepTerms.Stmt)
    (hb : 3 ≤ b) (ho : Odd b) (he : Even N) {d t t' x : ℝ}
    (hd : d ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹)
    (hs : 1 ≤ t * ((b * N : ℕ) : ℝ) ^ 2) (ht' : t' = (b : ℝ) ^ 2 * t) :
    let μ₀ (φ : TorusField N) := conditionalLaw b (refQuad b m (b * N) d t) φ
    let Q := massQuad b m (b * N) d t
    let V := quarticPart b m (b * N) d t x
    let F (φ : TorusField N) := jointCumulant (μ₀ φ) ![Q, V]
    (refCov b (m + 1) N d t').PosDef ∧
    (∀ i j, Integrable (fun φ => hessian F φ i j) (refLaw b (m + 1) N d t')) ∧
    (∃ c : ℝ, ∀ φ, (∫ ψ, Q ψ ∂μ₀ φ) =
      1 / 2 * (b : ℝ) ^ 2 * (φ ⬝ᵥ (refInvDerivT b (m + 1) N d t' *ᵥ φ)) + c) ∧
    matrixTotal (refAvgHessian b (m + 1) N d t' F) =
      1 / 3 * (b : ℝ) ^ 2 * x * betaCoef b m N d t * ((1 + t' * tau b (m + 1))⁻¹) ^ 2 := by
  subst t'
  have hW := h b hb ho N he m d hd t ht hs d⁻¹ x
  have hd₀ : 0 < d := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hd.1
  refine ⟨hW.1.2.1, fun i j => (hW.1.2.2.2.2.1 i j).2.2, ?_, hW.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨c, hc⟩ := hW.2.1
  refine ⟨c, fun φ => ?_⟩
  have hh := hc φ
  rw [mul_assoc (1 / 2 * (b : ℝ) ^ 2) d d⁻¹, mul_inv_cancel₀ hd₀.ne', mul_one] at hh
  simpa only [mul_inv_cancel₀ hd₀.ne', one_mul] using hh

end Phi44.Proofs
