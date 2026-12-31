module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Limits of linear functions of a Gaussian process

`IsSpanLimit P G Y`: the variable `Y` is, almost surely, the limit of a sequence of finite linear combinations of the variables `G i`. Such variables are stable under finite linear
combinations, contain the integrals of continuous paths of linear combinations (as limits of Riemann sums), are almost surely measurable functions of the whole process `G`, and are
centred Gaussian if `G` is a centred Gaussian process.

Background for the process of Ornstein and Uhlenbeck (paper `paper/phi44eps.tex`, lines 8353, 8403): the noise in the formula of the variation of constants is such a limit.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace Phi44Eps.Proofs.OrnsteinUhlenbeck

variable {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G : T → Ω → ℝ}

/-- `Y` is almost surely the limit of a sequence of finite linear combinations of the `G i`. -/
@[expose] def IsSpanLimit (P : Measure Ω) (G : T → Ω → ℝ) (Y : Ω → ℝ) : Prop :=
  ∃ Z : ℕ → Ω → ℝ, (∀ n, Z n ∈ Submodule.span ℝ (range G)) ∧ ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 (Y ω))

theorem IsSpanLimit.of_mem {Y : Ω → ℝ} (h : Y ∈ Submodule.span ℝ (range G)) : IsSpanLimit P G Y :=
  ⟨fun _ => Y, fun _ => h, ae_of_all _ fun _ => tendsto_const_nhds⟩

theorem IsSpanLimit.congr {Y Y' : Ω → ℝ} (h : IsSpanLimit P G Y) (e : Y =ᵐ[P] Y') : IsSpanLimit P G Y' := by
  obtain ⟨Z, hZ, hl⟩ := h
  refine ⟨Z, hZ, ?_⟩
  filter_upwards [hl, e] with ω h1 h2
  rwa [← h2]

theorem IsSpanLimit.add {Y Y' : Ω → ℝ} (h : IsSpanLimit P G Y) (h' : IsSpanLimit P G Y') : IsSpanLimit P G fun ω => Y ω + Y' ω := by
  obtain ⟨Z, hZ, hl⟩ := h
  obtain ⟨Z', hZ', hl'⟩ := h'
  refine ⟨fun n => Z n + Z' n, fun n => Submodule.add_mem _ (hZ n) (hZ' n), ?_⟩
  filter_upwards [hl, hl'] with ω h1 h2 using h1.add h2

theorem IsSpanLimit.const_mul {Y : Ω → ℝ} (h : IsSpanLimit P G Y) (c : ℝ) : IsSpanLimit P G fun ω => c * Y ω := by
  obtain ⟨Z, hZ, hl⟩ := h
  refine ⟨fun n => c • Z n, fun n => Submodule.smul_mem _ c (hZ n), ?_⟩
  filter_upwards [hl] with ω h1 using h1.const_mul c

theorem IsSpanLimit.sum {ι : Type*} (I : Finset ι) {Y : ι → Ω → ℝ} (h : ∀ i, IsSpanLimit P G (Y i)) : IsSpanLimit P G fun ω => ∑ i ∈ I, Y i ω := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsSpanLimit.of_mem (P := P) (Submodule.zero_mem (Submodule.span ℝ (range G)))
  | insert i I hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

/-! ### Riemann sums -/

/-- The Riemann sums of a continuous function converge to its integral. -/
theorem tendsto_riemannSum {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), (b - a) / (n + 1) * f (a + i * ((b - a) / (n + 1)))) atTop (𝓝 (∫ u in a..b, f u)) := by
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hη : 0 < ε / (b - a + 1) := by positivity
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hf) _ hη
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N, fun n hn => ?_⟩
  set h : ℝ := (b - a) / (n + 1) with hh
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  have h0 : 0 ≤ h := by positivity
  have hnh : (n + 1) * h = b - a := by rw [hh]; field_simp
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hδ] at hN
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  let x (i : ℕ) : ℝ := a + i * h
  have hx0 : x 0 = a := by simp [x]
  have hxn : x (n + 1) = b := by simp only [x]; push_cast; linarith
  have hstep (i : ℕ) : x (i + 1) = x i + h := by simp only [x]; push_cast; ring
  have hsub (i : ℕ) (hi : i < n + 1) : Icc (x i) (x (i + 1)) ⊆ Icc a b := by
    refine Icc_subset_Icc (by simp only [x]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) h0]) ?_
    rw [← hxn]
    have : ((i + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hi
    simp only [x]
    nlinarith
  have hle (i : ℕ) : x i ≤ x (i + 1) := by rw [hstep]; linarith
  have hint (i : ℕ) (hi : i < n + 1) : IntervalIntegrable f volume (x i) (x (i + 1)) :=
    (hf.mono (hsub i hi)).intervalIntegrable_of_Icc (hle i)
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [hx0, hxn] at hsplit
  have hcell (i : ℕ) (hi : i ∈ Finset.range (n + 1)) : ‖h * f (x i) - ∫ u in x i..x (i + 1), f u‖ ≤ ε / (b - a + 1) * h := by
    have hi' := Finset.mem_range.1 hi
    have e : h * f (x i) = ∫ _ in x i..x (i + 1), f (x i) := by
      rw [intervalIntegral.integral_const, hstep, add_sub_cancel_left, smul_eq_mul]
    rw [e, ← intervalIntegral.integral_sub intervalIntegrable_const (hint i hi')]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x i) (b := x (i + 1)) (f := fun u => f (x i) - f u) (C := ε / (b - a + 1)) fun u hu => by
      rw [uIoc_of_le (hle i)] at hu
      have hd : dist (x i) u < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hu.1)]
        have := hu.2
        rw [hstep] at this
        linarith
      exact (hfδ _ (hsub i hi' (left_mem_Icc.2 (hle i))) u (hsub i hi' ⟨hu.1.le, hu.2⟩) hd).le
    rwa [show |x (i + 1) - x i| = h by rw [hstep, add_sub_cancel_left, abs_of_nonneg h0]] at this
  rw [Real.dist_eq, ← hsplit, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), ε / (b - a + 1) * h := norm_sum_le_of_le _ hcell
    _ = ε / (b - a + 1) * (b - a) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hnh]
      push_cast
      ring
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith

/-- The integral in time of linear combinations of the `G i`, along continuous paths. -/
theorem IsSpanLimit.integral {F : ℝ → Ω → ℝ} {a b : ℝ} (hab : a ≤ b) (hF : ∀ u, F u ∈ Submodule.span ℝ (range G))
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun u => F u ω) (Icc a b)) : IsSpanLimit P G fun ω => ∫ u in a..b, F u ω := by
  refine ⟨fun n => ∑ i ∈ Finset.range (n + 1), ((b - a) / (n + 1)) • F (a + i * ((b - a) / (n + 1))),
    fun n => Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hF _), ?_⟩
  filter_upwards [hc] with ω hω
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using tendsto_riemannSum hab hω

/-! ### Measurable functions of the process -/

/-- A limit of linear combinations is almost surely a measurable function of the process. -/
theorem IsSpanLimit.exists_measurable {Y : Ω → ℝ} (h : IsSpanLimit P G Y) : ∃ φ : (T → ℝ) → ℝ, Measurable φ ∧ Y =ᵐ[P] fun ω => φ fun i => G i ω := by
  obtain ⟨Z, hZ, hl⟩ := h
  have h1 (n : ℕ) : ∃ φ : (T → ℝ) → ℝ, Measurable φ ∧ ∀ ω, Z n ω = φ fun i => G i ω := by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hZ n)
    refine ⟨fun g => ∑ i ∈ c.support, c i * g i, by fun_prop, fun ω => ?_⟩
    rw [← hc, Finsupp.sum, Finset.sum_apply]
    rfl
  choose φ hφ hφZ using h1
  refine ⟨fun g => limsup (fun n => φ n g) atTop, .limsup hφ, ?_⟩
  filter_upwards [hl] with ω hω
  simp only [hφZ] at hω
  exact hω.limsup_eq.symm

/-! ### The law -/

/-- An almost sure limit of centred Gaussian variables is Gaussian. -/
private theorem hasGaussianLaw_of_tendsto [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {Y : Ω → ℝ} (hZ : ∀ n, HasGaussianLaw (Z n) P) (h0 : ∀ n, ∫ ω, Z n ω ∂P = 0)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 (Y ω))) : HasGaussianLaw Y P := by
  have mY : AEMeasurable Y P := aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hZ n).aemeasurable) hl
  have hPY : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff mY).2 inferInstance
  have hZc (n : ℕ) (θ : ℝ) : charFun (P.map (Z n)) θ = ((Real.exp (-(Var[Z n; P] * θ ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [(hZ n).map_eq_gaussianReal, h0, charFun_gaussianReal, Real.coe_toNNReal _ (variance_nonneg _ _)]
    push_cast
    congr 1
    ring
  have hlim (θ : ℝ) : Tendsto (fun n => ((Real.exp (-(Var[Z n; P] * θ ^ 2 / 2)) : ℝ) : ℂ)) atTop (𝓝 (charFun (P.map Y) θ)) := by
    simp only [← hZc]
    simp only [charFun_apply_real]
    rw [integral_map mY (by fun_prop)]
    simp_rw [fun n => integral_map (hZ n).aemeasurable (f := fun x : ℝ => Complex.exp (θ * x * Complex.I)) (by fun_prop)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) ?_
    · exact (by fun_prop : Continuous fun x : ℝ => Complex.exp (θ * x * Complex.I)).comp_aestronglyMeasurable (hZ n).aemeasurable.aestronglyMeasurable
    · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hl] with ω hω
      exact ((by fun_prop : Continuous fun x : ℝ => Complex.exp (θ * x * Complex.I)).tendsto _).comp hω
  have hre (θ : ℝ) : Tendsto (fun n => Real.exp (-(Var[Z n; P] * θ ^ 2 / 2))) atTop (𝓝 (charFun (P.map Y) θ).re) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp (hlim θ)
  -- the characteristic function of the limit is not zero near the origin
  obtain ⟨θ, hθ, hpos⟩ : ∃ θ : ℝ, θ ≠ 0 ∧ 0 < (charFun (P.map Y) θ).re := by
    have hc : ContinuousAt (fun θ => (charFun (P.map Y) θ).re) 0 := (Complex.continuous_re.comp continuous_charFun).continuousAt
    have h1 : 0 < (charFun (P.map Y) 0).re := by simp
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (lt_mem_nhds h1))
    exact ⟨δ / 2, by positivity, h (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)⟩
  have hθ2 : 0 < θ ^ 2 := by positivity
  let v : ℝ := -Real.log (charFun (P.map Y) θ).re * 2 / θ ^ 2
  have hv : Tendsto (fun n => Var[Z n; P]) atTop (𝓝 v) := by
    have h := (((Real.continuousAt_log hpos.ne').tendsto.comp (hre θ)).neg.mul_const 2).div_const (θ ^ 2)
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, Real.log_exp]
    field_simp
  have hv0 : 0 ≤ v := ge_of_tendsto' hv fun n => variance_nonneg _ _
  have hlaw : P.map Y = gaussianReal 0 v.toNNReal := by
    refine Measure.ext_of_charFun (funext fun η => ?_)
    refine tendsto_nhds_unique (hlim η) ?_
    rw [charFun_gaussianReal, Real.coe_toNNReal _ hv0]
    have h := (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ((hv.mul_const (η ^ 2)).div_const 2).neg)
    have e : Complex.exp (η * (0 : ℝ) * Complex.I - (v : ℂ) * η ^ 2 / 2) = ((Real.exp (-(v * η ^ 2 / 2)) : ℝ) : ℂ) := by
      push_cast
      congr 1
      ring
    rw [e]
    exact h
  exact ⟨mY, by rw [hlaw]; infer_instance⟩

private theorem gaussian_of_mem_span [IsProbabilityMeasure P] (hG : IsGaussianProcess G P) (h0 : ∀ i, ∫ ω, G i ω ∂P = 0) {Z : Ω → ℝ}
    (hZ : Z ∈ Submodule.span ℝ (range G)) : HasGaussianLaw Z P ∧ ∫ ω, Z ω ∂P = 0 := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hZ
  have e : (c.sum fun i a => a • G i) = fun ω => ∑ i ∈ c.support, c i • G i ω := by
    funext ω
    rw [Finsupp.sum, Finset.sum_apply]
    rfl
  rw [e]
  refine ⟨(hG.smul c).hasGaussianLaw_fun_sum (I := c.support), ?_⟩
  rw [integral_finsetSum (f := fun i ω => c i • G i ω) _ fun i _ => ((hG.hasGaussianLaw_eval i).integrable).smul (c i)]
  exact Finset.sum_eq_zero fun i _ => by rw [integral_smul, h0, smul_zero]

/-- Finitely many limits of linear combinations of a centred Gaussian process are jointly Gaussian. -/
theorem hasGaussianLaw_of_isSpanLimit [IsProbabilityMeasure P] (hG : IsGaussianProcess G P) (h0 : ∀ i, ∫ ω, G i ω ∂P = 0) {ι : Type*} [Fintype ι]
    {Y : ι → Ω → ℝ} (hY : ∀ i, IsSpanLimit P G (Y i)) : HasGaussianLaw (fun ω i => Y i ω) P := by
  classical
  have hone {V : Ω → ℝ} (hV : IsSpanLimit P G V) : HasGaussianLaw V P := by
    obtain ⟨Z, hZ, hl⟩ := hV
    exact hasGaussianLaw_of_tendsto (fun n => (gaussian_of_mem_span hG h0 (hZ n)).1) (fun n => (gaussian_of_mem_span hG h0 (hZ n)).2) hl
  have mY : AEMeasurable (fun ω i => Y i ω) P := AEMeasurable.of_eval fun i => (hone (hY i)).aemeasurable
  refine ⟨mY, isGaussian_of_isGaussian_map fun L => ?_⟩
  have hL : HasGaussianLaw (fun ω => ∑ i, L (Pi.single i 1) * Y i ω) P := hone (IsSpanLimit.sum _ fun i => (hY i).const_mul _)
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) mY]
  convert hL.isGaussian_map using 2
  funext ω
  conv_lhs => rw [Function.comp_apply, ← Finset.univ_sum_single (fun i => Y i ω), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (Pi.single i (Y i ω) : ι → ℝ) = Y i ω • Pi.single i 1 by rw [← Pi.single_smul', smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

end Phi44Eps.Proofs.OrnsteinUhlenbeck
