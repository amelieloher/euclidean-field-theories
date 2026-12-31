module

public import Phi44Eps.Statements.Foundations.FndA.Convergence
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Laws with exponential moments are determined by their Laplace transforms and by their moments

On finitely many spins the moment generating function of a linear form `L` is finite everywhere, so it determines the complex moment generating function of `L`, and with
it the characteristic function of the law at `L`. The moment generating function is analytic, and its Taylor coefficients at `0` are given by the moments. A law on
infinitely many spins is determined by its restrictions to the finite sets.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace Phi44Eps.Proofs.Convergence

variable {X : Type*}

/-- `exp (C ∑_{x ∈ s} |φ(x)|)`. -/
private theorem continuous_expSum (s : Finset X) (C : ℝ) : Continuous fun φ : X → ℝ => Real.exp (C * ∑ x ∈ s, |φ x|) := by fun_prop

/-- A continuous function that is bounded by `C exp (C ∑_{x ∈ s} |φ(x)|)` is integrable under a law with exponential moments. -/
theorem integrable_of_expBound {μ : Measure (X → ℝ)} {s : Finset X} {C : ℝ} (h : Integrable (fun φ : X → ℝ => Real.exp (C * ∑ x ∈ s, |φ x|)) μ)
    {F : (X → ℝ) → ℝ} (hF : AEStronglyMeasurable F μ) (hb : ∀ φ, |F φ| ≤ C * Real.exp (C * ∑ x ∈ s, |φ x|)) : Integrable F μ :=
  (h.const_mul C).mono' hF (Eventually.of_forall hb)

/-- A monomial in the spins grows at most exponentially. -/
theorem monomial_expBound {m : ℕ} (x : Fin m → X) :
    ∃ (s : Finset X) (C : ℝ), ∀ φ : X → ℝ, |∏ i, φ (x i)| ≤ C * Real.exp (C * ∑ y ∈ s, |φ y|) := by
  classical
  refine ⟨univ.image x, m + 1, fun φ => ?_⟩
  set S := ∑ y ∈ univ.image x, |φ y|
  have hS : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ∀ i, |φ (x i)| ≤ Real.exp S := fun i =>
    (single_le_sum (f := fun y => |φ y|) (fun _ _ => abs_nonneg _) (mem_image_of_mem x (mem_univ i))).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp S))
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc |∏ i, φ (x i)| = ∏ i, |φ (x i)| := abs_prod _ _
    _ ≤ ∏ _i : Fin m, Real.exp S := prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => h1 i
    _ = Real.exp (m * S) := by rw [prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    _ ≤ Real.exp ((m + 1) * S) := Real.exp_le_exp.2 (by nlinarith)
    _ ≤ (m + 1) * Real.exp ((m + 1) * S) := le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)

theorem integrable_monomial {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) {m : ℕ} (x : Fin m → X) : Integrable (fun φ : X → ℝ => ∏ i, φ (x i)) μ := by
  obtain ⟨s, C, h⟩ := monomial_expBound x
  exact integrable_of_expBound (hμ.2 s C) (by fun_prop : Measurable fun φ : X → ℝ => ∏ i, φ (x i)).aestronglyMeasurable h

section Finite

variable [Fintype X]

/-- The exponential of a linear form grows at most exponentially. -/
theorem linear_expBound (t : X → ℝ) : ∃ C : ℝ, ∀ φ : X → ℝ, |Real.exp (∑ x, t x * φ x)| ≤ C * Real.exp (C * ∑ y, |φ y|) := by
  refine ⟨1 + ∑ x, |t x|, fun φ => ?_⟩
  have hT : 0 ≤ ∑ x, |t x| := sum_nonneg fun _ _ => abs_nonneg _
  have h : ∑ x, t x * φ x ≤ (1 + ∑ x, |t x|) * ∑ y, |φ y| := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have := single_le_sum (f := fun y => |t y|) (fun _ _ => abs_nonneg _) (mem_univ x)
    linarith
  rw [Real.abs_exp]
  exact (Real.exp_le_exp.2 h).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith))

theorem integrable_exp_linear {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (t : X → ℝ) : Integrable (fun φ : X → ℝ => Real.exp (∑ x, t x * φ x)) μ := by
  obtain ⟨C, h⟩ := linear_expBound t
  exact integrable_of_expBound (hμ.2 univ C) (by fun_prop : Measurable fun φ : X → ℝ => Real.exp (∑ x, t x * φ x)).aestronglyMeasurable h

private theorem mgf_linear (μ : Measure (X → ℝ)) (t : X → ℝ) (r : ℝ) :
    mgf (fun φ : X → ℝ => ∑ x, t x * φ x) μ r = ∫ φ, Real.exp (∑ x, (r * t x) * φ x) ∂μ := by
  simp only [mgf, mul_sum, mul_assoc]

private theorem integrableExpSet_linear {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (t : X → ℝ) :
    integrableExpSet (fun φ : X → ℝ => ∑ x, t x * φ x) μ = Set.univ := by
  refine Set.eq_univ_of_forall fun r => ?_
  have := integrable_exp_linear hμ fun x => r * t x
  simpa only [integrableExpSet, Set.mem_ofPred_eq, mul_sum, mul_assoc] using this

/-- **The Laplace transform determines the law** of finitely many spins with exponential moments. -/
theorem eq_of_laplace {μ ν : Measure (X → ℝ)} (hμ : HasExpMoments μ) (hν : HasExpMoments ν)
    (h : ∀ t : X → ℝ, ∫ φ, Real.exp (∑ x, t x * φ x) ∂μ = ∫ φ, Real.exp (∑ x, t x * φ x) ∂ν) : μ = ν := by
  classical
  have := hμ.1
  have := hν.1
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  set t : X → ℝ := fun x => L (Pi.single x 1)
  have hL : ∀ φ : X → ℝ, L φ = ∑ x, t x * φ x := fun φ => by
    conv_lhs => rw [← univ_sum_single φ, map_sum]
    refine sum_congr rfl fun x _ => ?_
    have : Pi.single x (φ x) = φ x • (Pi.single x (1 : ℝ) : X → ℝ) := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have hm : mgf (fun φ : X → ℝ => ∑ x, t x * φ x) μ = mgf (fun φ : X → ℝ => ∑ x, t x * φ x) ν := funext fun r => by
    rw [mgf_linear, mgf_linear, h]
  have hI := eqOn_complexMGF_of_mgf hm (x := Complex.I) (by
    rw [integrableExpSet_linear hμ, interior_univ]; exact Set.mem_univ _)
  simp only [complexMGF] at hI
  simp only [charFunDual_apply, hL, mul_comm _ Complex.I]
  exact hI

/-- The moments of a linear form are combinations of the moments of the spins. -/
private theorem integral_linear_pow {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (t : X → ℝ) (n : ℕ) :
    ∫ φ, (∑ x, t x * φ x) ^ n ∂μ = ∑ p : Fin n → X, (∏ i, t (p i)) * spinMoment μ univ p := by
  simp only [Fintype.sum_pow, prod_mul_distrib]
  rw [integral_finsetSum _ fun p _ => (integrable_monomial hμ p).const_mul _]
  exact sum_congr rfl fun p _ => integral_const_mul _ _

theorem eq_of_moments_fintype {μ ν : Measure (X → ℝ)} (hμ : HasExpMoments μ) (hν : HasExpMoments ν)
    (h : ∀ (m : ℕ) (x : Fin m → X), spinMoment μ univ x = spinMoment ν univ x) : μ = ν := by
  refine eq_of_laplace hμ hν fun t => ?_
  set Y : (X → ℝ) → ℝ := fun φ => ∑ x, t x * φ x
  have h1 : interior (integrableExpSet Y μ) = Set.univ := by rw [integrableExpSet_linear hμ, interior_univ]
  have h2 : interior (integrableExpSet Y ν) = Set.univ := by rw [integrableExpSet_linear hν, interior_univ]
  have p1 := hasFPowerSeriesAt_mgf (X := Y) (μ := μ) (v := 0) (h1 ▸ Set.mem_univ _)
  have p2 := hasFPowerSeriesAt_mgf (X := Y) (μ := ν) (v := 0) (h2 ▸ Set.mem_univ _)
  have hc : ∀ n : ℕ, ∫ φ, Y φ ^ n ∂μ = ∫ φ, Y φ ^ n ∂ν := fun n => by
    rw [integral_linear_pow hμ, integral_linear_pow hν]
    exact sum_congr rfl fun p _ => by rw [h]
  simp only [zero_mul, Real.exp_zero, mul_one, hc] at p1 p2
  have a1 : AnalyticOnNhd ℝ (mgf Y μ) Set.univ := h1 ▸ analyticOnNhd_mgf
  have a2 : AnalyticOnNhd ℝ (mgf Y ν) Set.univ := h2 ▸ analyticOnNhd_mgf
  have he : mgf Y μ =ᶠ[𝓝 0] mgf Y ν := by
    filter_upwards [p1.eventually_hasSum_sub, p2.eventually_hasSum_sub] with z hz hz'
    exact hz.unique hz'
  have := congrFun (a1.eq_of_eventuallyEq a2 he) 1
  simpa only [Y, mgf_linear, one_mul] using this

end Finite

/-- **The moments determine the law** of any family of spins with exponential moments. -/
theorem eq_of_moments {μ ν : Measure (X → ℝ)} (hμ : HasExpMoments μ) (hν : HasExpMoments ν)
    (h : ∀ (m : ℕ) (x : Fin m → X), spinMoment μ univ x = spinMoment ν univ x) : μ = ν := by
  classical
  have := hμ.1
  have := hν.1
  have hmap : ∀ {ρ : Measure (X → ℝ)}, HasExpMoments ρ → ∀ I : Finset X, HasExpMoments (ρ.map I.restrict) := fun {ρ} hρ I => by
    have := hρ.1
    have hI : Measurable (I.restrict (π := fun _ => ℝ)) := Finset.measurable_restrict I
    refine ⟨(Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance, fun s C => ?_⟩
    rw [integrable_map_measure (continuous_expSum s C).measurable.aestronglyMeasurable hI.aemeasurable]
    have := hρ.2 (s.map (Function.Embedding.subtype _)) C
    simpa only [sum_map] using! this
  have hlim : IsProjectiveLimit μ fun I : Finset X => ν.map I.restrict := fun I => by
    refine eq_of_moments_fintype (hmap hμ I) (hmap hν I) fun m x => ?_
    have hI : Measurable (I.restrict (π := fun _ => ℝ)) := Finset.measurable_restrict I
    have hx : Measurable fun φ : I → ℝ => ∏ i, φ (x i) := by fun_prop
    simp only [spinMoment]
    rw [integral_map hI.aemeasurable hx.aestronglyMeasurable, integral_map hI.aemeasurable hx.aestronglyMeasurable]
    exact h m fun i => x i
  have : ∀ I : Finset X, IsFiniteMeasure (ν.map I.restrict) := fun I => inferInstance
  exact hlim.unique fun I => rfl

end Phi44Eps.Proofs.Convergence
