module

public import Phi44Eps.Statements.Foundations.FndB.ScaleCalculus
import Phi44Eps.Proofs.Foundations.ScaleCalculus.Derivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The formula of Itô along the scales

Proof of `ScaleFunctional.Stmt` (paper `paper/phi44eps.tex`, lines 5871–5881). The law of `h_t` for the base `(R,h)` is a Gaussian law with the density `Z_t/Z_R(h)`, and `f_t = W_t/Z_t`, where
`W_t` and `Z_t` solve the heat equation. `Derivative.lean` gives the derivative of `𝔼[Ψ(f_t(h_t))]` for `t < R`. The mean is continuous up to `t = R`, where the
covariance vanishes.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix ENNReal Topology ContDiff

public section

namespace Phi44Eps.Proofs

open Scale GaussianParts

/-- **The formula of Itô along the scales.** -/
theorem scaleFunctional : Phi44Eps.ScaleFunctional.Stmt := by
  intro N _ ε g lam R h s r r' hε hε5 hf _ hs hr hrr hR F Ψ hFm hFg hΨ hp f G
  have hε1 : ε < 1 := by linarith
  have hg := hf.1
  obtain ⟨C, hC⟩ := hFg
  have hF : Good F := good_of_expGrowth hFm hC
  obtain ⟨⟨cf, sf⟩, cq, sq⟩ := scale_data (lam := lam) hε hε1 hg hs hr hrr hF
  obtain ⟨c2, -, ⟨C₀, p₀, p0⟩⟩ := growth_data hΨ hp
  obtain ⟨C₂, p₂, p2⟩ := id hp
  have h0 := continuousOn_obsMean (lam := lam) hε hε1 hg (hs.trans hr) hrr hR h (v := fun t k => Ψ (f t k)) (hΨ.continuous.comp_continuousOn cf) (sf.poly p0)
  have h2 := continuousOn_obsMean (lam := lam) hε hε1 hg (hs.trans hr) hrr hR h (v := G) ((c2.comp_continuousOn cf).mul cq) ((sf.poly p2).mul sq)
  have hi : IntervalIntegrable (fun t => alphaExp ε * cutMass ε t / t * ∫ k, G t k ∂torusObsLaw N ε g lam t R h) volume r r' :=
    (((continuousOn_rate ε).mono fun t (ht : t ∈ Icc r r') => (hs.trans hr).trans_le ht.1).mul h2.2).intervalIntegrable_of_Icc hrr
  refine ⟨fun t ht => ⟨contDiff_scaleMean hε hε1 hg hs (hr.trans_le ht.1) hF, (h0.1 t ht).1, (h2.1 t ht).1⟩, hi, ?_⟩
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrr h0.2 (fun t ht => hasDerivAt_functional hε hε1 hg lam h hs hr hR hF hΨ hp ht) (hi.const_mul (1 / 2)).neg
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hI
  rw [← neg_sub, ← hI, neg_neg]
  rfl

end Phi44Eps.Proofs
