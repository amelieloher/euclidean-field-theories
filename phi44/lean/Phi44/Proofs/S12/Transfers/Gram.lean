module

public import Phi44.Proofs.S12.Transfers.CauchySchwarz
public import Phi44.Statements.Foundations.S12.Existence
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# The complex conditional Gram form

The conditional square of the product of links in Proposition 12.3,
paper lines 4052–4074.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexConjugate Matrix

namespace Phi44.Proofs.Transfers

/-- Apply a real link to a complex vector. -/
@[expose] public noncomputable def act {I K : Type*} [Fintype K]
    (A : Matrix I K ℝ) (v : K → ℂ) : I → ℂ :=
  fun i => ∑ k, (A i k : ℂ) * v k

private theorem act_re {I K : Type*} [Fintype K]
    (A : Matrix I K ℝ) (v : K → ℂ) (i : I) :
    (act A v i).re = (A *ᵥ fun k => (v k).re) i := by
  simp only [act, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem act_im {I K : Type*} [Fintype K]
    (A : Matrix I K ℝ) (v : K → ℂ) (i : I) :
    (act A v i).im = (A *ᵥ fun k => (v k).im) i := by
  simp only [act, Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

variable (Ch : ObservationChain) (J : Ch.LinkFamily)

/-- The complex extension is the sum of the two real conditional quadratic forms. -/
@[expose] public noncomputable def gramC (e : ℕ) : (d : ℕ) → e + d ≤ Ch.M + 1 →
    (TorusSite (Ch.extSide (e + d)) → ℂ) → TorusField (Ch.extSide (e + d)) → ℝ≥0∞
  | 0, _, v, _ => vectorSq v
  | d + 1, h, v, φ =>
    ∫⁻ ψ, gramC e d (by omega) (act (J (e + d) φ ψ) v) ψ ∂Ch.stepLaw (e + d) (by omega) φ

variable
  (hK : ∀ i (hi : i ≤ Ch.M), Measurable (Ch.stepLaw i hi))
  (hJ : ∀ i ≤ Ch.M, ∀ u v,
    Measurable (fun p : TorusField (Ch.extSide (i + 1)) × TorusField (Ch.extSide i) =>
      J i p.1 p.2 u v))

variable (hp : ∀ i (hi : i ≤ Ch.M) y, IsProbabilityMeasure (Ch.stepLaw i hi y))

include hK hJ hp

private theorem measurable_gram_real (e : ℕ) :
    ∀ d (h : e + d ≤ Ch.M + 1),
    Measurable (fun p : TorusField (Ch.extSide (e + d)) × TorusField (Ch.extSide (e + d)) =>
      Ch.transferSq J e d h p.2 p.1) := by
  intro d
  induction d with
  | zero =>
    intro h
    simp only [ObservationChain.transferSq]
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp measurable_snd).enorm.pow_const _
  | succ d ih =>
    intro h
    have hi : e + d ≤ Ch.M := by omega
    let K : Kernel (TorusField (Ch.extSide (e + d + 1)) × TorusField (Ch.extSide (e + d + 1)))
        (TorusField (Ch.extSide (e + d))) := (⟨Ch.stepLaw (e + d) hi, hK _ hi⟩ :
      Kernel (TorusField (Ch.extSide (e + d + 1))) (TorusField (Ch.extSide (e + d)))).comap
      Prod.fst measurable_fst
    let : IsMarkovKernel K := ⟨fun p => hp _ hi p.1⟩
    have hh : Measurable (fun p :
        (TorusField (Ch.extSide (e + d + 1)) × TorusField (Ch.extSide (e + d + 1))) ×
          TorusField (Ch.extSide (e + d)) =>
        Ch.transferSq J e d (by omega) (J (e + d) p.1.1 p.2 *ᵥ p.1.2) p.2) := by
      apply (ih (by omega)).comp (measurable_snd.prodMk _)
      refine Measurable.of_eval fun i => Finset.measurable_sum _ fun k _ => ?_
      exact ((hJ _ hi i k).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        ((measurable_pi_apply k).comp (measurable_snd.comp measurable_fst))
    exact hh.lintegral_kernel_prod_right' (κ := K)

/-- Splitting a complex terminal test vector into real and imaginary parts
uses the real estimate of Lemma 12.2 twice. -/
public theorem gramC_eq (e : ℕ) :
    ∀ d (h : e + d ≤ Ch.M + 1) v φ,
      gramC Ch J e d h v φ = Ch.transferSq J e d h (fun k => (v k).re) φ +
        Ch.transferSq J e d h (fun k => (v k).im) φ := by
  intro d
  induction d with
  | zero =>
    intro h v φ
    exact vectorSq_split v
  | succ d ih =>
    intro h v φ
    have hi : e + d ≤ Ch.M := by omega
    have hmeas : Measurable (fun ψ =>
        Ch.transferSq J e d (by omega) (J (e + d) φ ψ *ᵥ fun k => (v k).re) ψ) := by
      apply (measurable_gram_real Ch J hK hJ hp e d (by omega)).comp (measurable_id.prodMk _)
      refine Measurable.of_eval fun i => Finset.measurable_sum _ fun k _ => ?_
      exact ((hJ _ hi i k).comp measurable_prodMk_left).mul_const (v k).re
    simp only [gramC, ObservationChain.transferSq, ih, act_re, act_im]
    exact lintegral_add_left hmeas _

/-- The jointly evaluated Gram form is measurable in the terminal field and test
vector. -/
public theorem measurable_gramC (e d : ℕ) (h : e + d ≤ Ch.M + 1) :
    Measurable (fun p : TorusField (Ch.extSide (e + d)) × (TorusSite (Ch.extSide (e + d)) → ℂ) =>
      gramC Ch J e d h p.2 p.1) := by
  simp only [gramC_eq Ch J hK hJ hp]
  have hM := measurable_gram_real Ch J hK hJ hp e d h
  exact (hM.comp (measurable_fst.prodMk (Measurable.of_eval fun k =>
    Complex.continuous_re.measurable.comp ((measurable_pi_apply k).comp measurable_snd)))).add
    (hM.comp (measurable_fst.prodMk (Measurable.of_eval fun k =>
    Complex.continuous_im.measurable.comp ((measurable_pi_apply k).comp measurable_snd))))

end Phi44.Proofs.Transfers
