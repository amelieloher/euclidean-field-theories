module

public import SigmaModel.Statements.Entropy.Moments
public import SigmaModel.Proofs.Entropy.Moments.Monomial
public import SigmaModel.Proofs.Entropy.Moments.ExponentialMoments
public import SigmaModel.Proofs.Entropy.Moments.AnalyticMoments
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # EntropyMomentDeterminate, P2:L5424. -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace SigmaModel.EntropyMoments

private theorem polynomial_integrals {D : Type*} [Fintype D]
    {μ ν : Measure (EuclideanSpace ℝ D)}
    (hi : ∀ k : ℕ, Integrable (fun x => ‖x‖ ^ k) μ ∧ Integrable (fun x => ‖x‖ ^ k) ν)
    (hm : ∀ a : D → ℕ, (∫ x, ∏ i, x i ^ a i ∂μ) = ∫ x, ∏ i, x i ^ a i ∂ν)
    (P : MvPolynomial D ℝ) :
    Integrable (fun x => MvPolynomial.eval (fun i => x i) P) μ ∧
      Integrable (fun x => MvPolynomial.eval (fun i => x i) P) ν ∧
      (∫ x, MvPolynomial.eval (fun i => x i) P ∂μ) =
        ∫ x, MvPolynomial.eval (fun i => x i) P ∂ν := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial a r =>
    simp only [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hc : Continuous (fun x : EuclideanSpace ℝ D => ∏ i, x i ^ a i) := by fun_prop
    have hint (ρ : Measure (EuclideanSpace ℝ D))
        (hρ : Integrable (fun x => ‖x‖ ^ (∑ i, a i)) ρ) :
        Integrable (fun x => ∏ i, x i ^ a i) ρ :=
      hρ.mono' hc.aestronglyMeasurable
        (Eventually.of_forall fun x => monomial_abs_le (fun i => a i) x)
    exact ⟨(hint μ (hi _).1).const_mul r, (hint ν (hi _).2).const_mul r,
      by simp only [integral_const_mul, hm]⟩
  | add P Q hP hQ =>
    simp only [map_add]
    exact ⟨hP.1.add hQ.1, hP.2.1.add hQ.2.1, by
      rw [integral_add hP.1 hQ.1, integral_add hP.2.1 hQ.2.1, hP.2.2, hQ.2.2]⟩

private theorem inner_poly {D : Type*} [Fintype D] (t : EuclideanSpace ℝ D) :
    ∃ P : MvPolynomial D ℝ, ∀ x : EuclideanSpace ℝ D,
      MvPolynomial.eval (fun i => x i) P = inner ℝ x t := by
  refine ⟨∑ i, MvPolynomial.C (t i) * MvPolynomial.X i, fun x => ?_⟩
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, PiLp.inner_apply,
    RCLike.inner_apply, RCLike.conj_to_real]

private theorem inner_exp {D : Type*} [Fintype D] (ν : Measure (EuclideanSpace ℝ D))
    [IsProbabilityMeasure ν] (t : EuclideanSpace ℝ D)
    (h : ∀ i : D, ∃ c : ℝ, 0 < c ∧ Integrable (fun x => Real.exp (c * |x i|)) ν) :
    ∃ c : ℝ, 0 < c ∧ Integrable (fun x => Real.exp (c * |inner ℝ x t|)) ν := by
  have hm (i : D) : Measurable (fun x : EuclideanSpace ℝ D => t i * x i) := by fun_prop
  obtain ⟨c, hc, hi⟩ := exponential_finset_sum Finset.univ
    (fun i (x : EuclideanSpace ℝ D) => t i * x i) hm
    (fun i _ => by
      obtain ⟨a, ha, hia⟩ := h i
      let b := a / (|t i| + 1)
      have hb : 0 < b := by dsimp [b]; positivity
      refine ⟨b, hb, hia.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)⟩
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp, abs_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      dsimp [b]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith)
  refine ⟨c, hc, ?_⟩
  simpa only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real] using hi

end SigmaModel.EntropyMoments

namespace SigmaModel

theorem EntropyMomentDeterminate.proof : EntropyMomentDeterminate.Stmt := by
  intro D _ μ ν _ _ hi he hm
  apply Measure.ext_of_charFun
  funext t
  obtain ⟨P, hP⟩ := EntropyMoments.inner_poly t
  have hpow (k : ℕ) := EntropyMoments.polynomial_integrals hi hm (P ^ k)
  simp only [map_pow, hP] at hpow
  have hf : Measurable (fun x : EuclideanSpace ℝ D => inner ℝ x t) := by fun_prop
  obtain ⟨c, hc, hν⟩ := EntropyMoments.inner_exp ν t he
  have hμ := EntropyMoments.exponential_of_even_moments hf hc hν
    (fun k => ⟨(hpow (2 * k)).1, (hpow (2 * k)).2.1⟩)
    (fun k => (hpow (2 * k)).2.2)
  simpa only [charFun_apply] using EntropyMoments.characteristic_eq_of_moments hf hc hμ hν
    (fun k => (hpow k).2.2)

end SigmaModel

