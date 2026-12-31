module

public import Phi44.Defs.P1.Gibbs
import Mathlib.Analysis.Analytic.Order
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Constructions.Projective

/-! Gaussian exponential moments determine the finite marginals (paper lines 2741 and 2748). -/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace Phi44.Proofs

private theorem eq_of_entire_complexMGF_moments {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {f : X → ℝ}
    (hμ : integrableExpSet f μ = univ) (hν : integrableExpSet f ν = univ)
    (hm : ∀ n : ℕ, (∫ x, f x ^ n ∂μ) = ∫ x, f x ^ n ∂ν) :
    complexMGF f μ = complexMGF f ν := by
  have haμ : AnalyticOnNhd ℂ (complexMGF f μ) univ := by
    intro z _
    exact analyticAt_complexMGF (by rw [hμ, interior_univ]; exact mem_univ _)
  have haν : AnalyticOnNhd ℂ (complexMGF f ν) univ := by
    intro z _
    exact analyticAt_complexMGF (by rw [hν, interior_univ]; exact mem_univ _)
  have h₀μ := haμ 0 (mem_univ _)
  have h₀ν := haν 0 (mem_univ _)
  have hd (n : ℕ) : iteratedDeriv n (complexMGF f μ) 0 = iteratedDeriv n (complexMGF f ν) 0 := by
    have H (ρ : Measure X) (hρ : integrableExpSet f ρ = univ) :
        iteratedDeriv n (complexMGF f ρ) 0 = ((∫ x, f x ^ n ∂ρ : ℝ) : ℂ) := by
      rw [iteratedDeriv_complexMGF (by rw [hρ, interior_univ]; exact mem_univ _) n]
      simp only [zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow, integral_complex_ofReal]
    rw [H μ hμ, H ν hν, hm n]
  have ho : analyticOrderAt (fun z => complexMGF f μ z - complexMGF f ν z) 0 = ⊤ := by
    apply ENat.eq_top_iff_forall_ge.2
    intro n
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (h₀μ.fun_sub h₀ν)).2
    intro i _
    rw [iteratedDeriv_fun_sub h₀μ.contDiffAt h₀ν.contDiffAt, hd i, sub_self]
  have he : complexMGF f μ =ᶠ[𝓝 0] complexMGF f ν :=
    (analyticOrderAt_eq_top.1 ho).mono fun _ hz => sub_eq_zero.mp hz
  exact funext fun z =>
    haμ.eqOn_of_preconnected_of_eventuallyEq haν isPreconnected_univ (mem_univ _) he (mem_univ z)

private noncomputable def linearPolynomial {I : Type*} [Fintype I] [DecidableEq I]
    (L : StrongDual ℝ (I → ℝ)) : MvPolynomial I ℝ :=
  ∑ i, MvPolynomial.C (L (Pi.single i 1)) * MvPolynomial.X i

private theorem eval_linearPolynomial {I : Type*} [Fintype I] [DecidableEq I]
    (L : StrongDual ℝ (I → ℝ)) (x : I → ℝ) :
    MvPolynomial.eval x (linearPolynomial L) = L x := by
  simp only [linearPolynomial, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  conv_rhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (Pi.single i (x i) : I → ℝ) = x i • Pi.single i 1 by
    rw [← Pi.single_smul' i (x i) (1 : ℝ), smul_eq_mul, mul_one], map_smul]
  simp [mul_comm]

private theorem monomial_eq {I : Type*} [Fintype I] (p : I →₀ ℕ) (z : I → ℝ) :
    p.prod (fun i n => z i ^ n) = ∏ i, z i ^ p i :=
  Finsupp.prod_fintype _ _ fun _ => pow_zero _

private theorem integral_eval_eq {I : Type*} [Fintype I] [DecidableEq I]
    {μ ν : Measure (I → ℝ)}
    (hiμ : ∀ p : I →₀ ℕ, Integrable (fun z => ∏ i, z i ^ p i) μ)
    (hiν : ∀ p : I →₀ ℕ, Integrable (fun z => ∏ i, z i ^ p i) ν)
    (hm : ∀ p : I →₀ ℕ, (∫ z, (∏ i, z i ^ p i) ∂μ) = ∫ z, (∏ i, z i ^ p i) ∂ν)
    (P : MvPolynomial I ℝ) :
    Integrable (fun z => MvPolynomial.eval z P) μ ∧
    Integrable (fun z => MvPolynomial.eval z P) ν ∧
    (∫ z, MvPolynomial.eval z P ∂μ) = ∫ z, MvPolynomial.eval z P ∂ν := by
  induction P using MvPolynomial.induction_on' with
  | monomial p a =>
    simp_rw [MvPolynomial.eval_monomial, monomial_eq]
    exact ⟨(hiμ p).const_mul a, (hiν p).const_mul a, by simp only [integral_const_mul, hm p]⟩
  | add P Q hp hq =>
    simp only [map_add]
    exact ⟨hp.1.add hq.1, hp.2.1.add hq.2.1, by
      rw [integral_add hp.1 hq.1, integral_add hp.2.1 hq.2.1, hp.2.2, hq.2.2]⟩

private theorem allLinearExp {I : Type*} [Fintype I] [DecidableEq I]
    {μ : Measure (I → ℝ)}
    (hμ : ∫⁻ z, ENNReal.ofReal (Real.exp (∑ i, z i ^ 2)) ∂μ < ⊤)
    (L : StrongDual ℝ (I → ℝ)) :
    integrableExpSet L μ = univ := by
  have hc : Continuous (fun z : I → ℝ => Real.exp (∑ i, z i ^ 2)) := by fun_prop
  have hg : Integrable (fun z : I → ℝ => Real.exp (∑ i, z i ^ 2)) μ :=
    ⟨hc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)).2 hμ⟩
  ext t
  refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
  let c (i : I) := t * L (Pi.single i 1)
  have he (z : I → ℝ) : t * L z = ∑ i : I, c i * z i := by
    rw [← eval_linearPolynomial L z]
    simp only [linearPolynomial, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Finset.mul_sum, c, mul_assoc]
  have hcont : Continuous (fun z => Real.exp (t * L z)) :=
    (continuous_const.mul L.continuous).rexp
  refine (hg.const_mul (Real.exp (∑ i, c i ^ 2))).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp, he,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg (c i - z i)]

private theorem finiteMeasure_eq_of_monomial {I : Type*} [Fintype I]
    {μ ν : Measure (I → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∫⁻ z, ENNReal.ofReal (Real.exp (∑ i, z i ^ 2)) ∂μ < ⊤)
    (hν : ∫⁻ z, ENNReal.ofReal (Real.exp (∑ i, z i ^ 2)) ∂ν < ⊤)
    (hiμ : ∀ p : I →₀ ℕ, Integrable (fun z => ∏ i, z i ^ p i) μ)
    (hiν : ∀ p : I →₀ ℕ, Integrable (fun z => ∏ i, z i ^ p i) ν)
    (hm : ∀ p : I →₀ ℕ, (∫ z, (∏ i, z i ^ p i) ∂μ) = ∫ z, (∏ i, z i ^ p i) ∂ν) :
    μ = ν := by
  classical
  apply Measure.ext_of_charFunDual
  funext L
  have hp (n : ℕ) : (∫ z, (L z) ^ n ∂μ) = ∫ z, (L z) ^ n ∂ν := by
    simpa only [map_pow, eval_linearPolynomial] using
      (integral_eval_eq hiμ hiν hm (linearPolynomial L ^ n)).2.2
  have hmgf := eq_of_entire_complexMGF_moments (allLinearExp hμ L) (allLinearExp hν L) hp
  simpa only [charFunDual_apply, complexMGF, mul_comm Complex.I] using congrFun hmgf Complex.I

/-- Gaussian exponential moments and the finite-coordinate monomial means determine a field law. -/
theorem fieldLaw_eq_of_monomial {μ ν : Measure Field} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (hμ : ∀ s : Finset Site, ∫⁻ φ, ENNReal.ofReal (Real.exp (∑ x ∈ s, φ x ^ 2)) ∂μ < ⊤)
    (hν : ∀ s : Finset Site, ∫⁻ φ, ENNReal.ofReal (Real.exp (∑ x ∈ s, φ x ^ 2)) ∂ν < ⊤)
    (hiμ : ∀ (s : Finset Site) (p : s →₀ ℕ), Integrable (fun φ => ∏ i : s, φ i ^ p i) μ)
    (hiν : ∀ (s : Finset Site) (p : s →₀ ℕ), Integrable (fun φ => ∏ i : s, φ i ^ p i) ν)
    (hm : ∀ (s : Finset Site) (p : s →₀ ℕ),
      (∫ φ, (∏ i : s, φ i ^ p i) ∂μ) = ∫ φ, (∏ i : s, φ i ^ p i) ∂ν) :
    μ = ν := by
  apply ext_of_generate_finite (measurableCylinders (fun _ : Site => ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ (by simp)
  intro A hA
  obtain ⟨s, B, hB, rfl⟩ := (mem_measurableCylinders _).mp hA
  have hr : Measurable (s.restrict : Field → (s → ℝ)) := s.continuous_restrict.measurable
  have hi (ρ : Measure Field) [IsProbabilityMeasure ρ] :
      IsProbabilityMeasure (ρ.map s.restrict) :=
    ⟨by rw [Measure.map_apply hr MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let := hi μ
  let := hi ν
  have hex (ρ : Measure Field)
      (h : ∫⁻ φ, ENNReal.ofReal (Real.exp (∑ x ∈ s, φ x ^ 2)) ∂ρ < ⊤) :
      ∫⁻ z, ENNReal.ofReal (Real.exp (∑ i, z i ^ 2)) ∂ρ.map s.restrict < ⊤ := by
    rw [lintegral_map (by fun_prop) hr]
    simpa only [Finset.restrict_def, Finset.sum_subtype s (fun _ => Iff.rfl)] using h
  have hp (p : s →₀ ℕ) : Continuous (fun z : s → ℝ => ∏ i, z i ^ p i) := by fun_prop
  have hmarg : μ.map s.restrict = ν.map s.restrict := by
    apply finiteMeasure_eq_of_monomial (hex μ (hμ s)) (hex ν (hν s))
    · intro p
      exact (integrable_map_measure (hp p).aestronglyMeasurable hr.aemeasurable).2 (hiμ s p)
    · intro p
      exact (integrable_map_measure (hp p).aestronglyMeasurable hr.aemeasurable).2 (hiν s p)
    · intro p
      rw [integral_map (μ := μ) hr.aemeasurable (hp p).aestronglyMeasurable,
        integral_map (μ := ν) hr.aemeasurable (hp p).aestronglyMeasurable]
      exact hm s p
  simpa only [Measure.map_apply hr hB, cylinder] using congrArg (fun ρ : Measure (s → ℝ) => ρ B) hmarg

end Phi44.Proofs
