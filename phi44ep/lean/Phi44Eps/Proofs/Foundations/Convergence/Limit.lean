module

public import Phi44Eps.Statements.Foundations.FndA.Convergence
import Phi44Eps.Proofs.Foundations.Convergence.Uniqueness
import Phi44Eps.Proofs.Foundations.Convergence.WeakConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Limits along an ultrafilter of laws with uniform exponential moments

Let `X` be countable. The laws `μ i` on `ℝ^X` have images on the compact space `[-∞,∞]^X`, and these converge along every ultrafilter. By Markov's inequality the limit
gives no mass to the points with an infinite coordinate; here one coordinate is treated at a time, so it does no harm that the bound for every finite set of sites holds
only eventually. So the limit is the image of a law `ν` on `ℝ^X`, the laws converge weakly to `ν`, and the uniform bounds give the convergence of the means of all continuous
functions of finitely many spins that grow at most exponentially.
-/

public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

namespace Phi44Eps.Proofs.Convergence

variable {X ι : Type*}

/-- The embedding of `ℝ^X` in `[-∞,∞]^X`. -/
private noncomputable def toExt (φ : X → ℝ) : X → EReal := Pi.map (fun _ => Real.toEReal) φ

private theorem isEmbedding_toExt : IsEmbedding (toExt (X := X)) := IsEmbedding.piMap fun _ => EReal.isEmbedding_coe

private theorem range_toExt : Set.range (toExt (X := X)) = ⋂ x, (fun y : X → EReal => y x) ⁻¹' Set.range Real.toEReal := by
  ext y
  simp only [Set.mem_range, Set.mem_iInter, Set.mem_preimage]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨φ, rfl⟩ x
    exact ⟨φ x, rfl⟩
  · choose φ hφ using h
    exact ⟨φ, funext hφ⟩

private theorem measurableEmbedding_toExt [Countable X] : MeasurableEmbedding (toExt (X := X)) := by
  refine isEmbedding_toExt.measurableEmbedding ?_
  rw [range_toExt]
  exact MeasurableSet.iInter fun x => measurable_pi_apply x EReal.measurableEmbedding_coe.measurableSet_range

/-- Markov's inequality for one spin. -/
private theorem measure_abs_gt_le {μ : Measure (X → ℝ)} [IsProbabilityMeasure μ] {x : X} {K : ℝ}
    (h : Integrable (fun φ : X → ℝ => Real.exp (1 * ∑ y ∈ {x}, |φ y|)) μ ∧ ∫ φ, Real.exp (1 * ∑ y ∈ {x}, |φ y|) ∂μ ≤ K) (R : ℝ) :
    μ {φ | R < |φ x|} ≤ ENNReal.ofReal (K * Real.exp (-R)) := by
  simp only [Finset.sum_singleton, one_mul] at h
  have h1 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun φ : X → ℝ => (Real.exp_pos |φ x|).le) h.1 (Real.exp R)
  have h2 : μ.real {φ | R < |φ x|} ≤ μ.real {φ : X → ℝ | Real.exp R ≤ Real.exp |φ x|} := measureReal_mono fun φ hφ => Real.exp_le_exp.2 (le_of_lt hφ)
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (h2.trans ?_)
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h1.trans h.2

/-- A limit of the images in `[-∞,∞]^X` gives no mass to an infinite value of the spin at `x`. -/
private theorem limit_coord_finite [Countable X] {l : Filter ι} [l.NeBot] {μ : ι → ProbabilityMeasure (X → ℝ)} {ρ : ProbabilityMeasure (X → EReal)}
    (hρ : Tendsto (fun i => (μ i).map toExt) l (𝓝 ρ)) (x : X)
    (h : ∃ K : ℝ, ∀ᶠ i in l, Integrable (fun φ : X → ℝ => Real.exp (1 * ∑ y ∈ {x}, |φ y|)) (μ i : Measure (X → ℝ)) ∧
      ∫ φ, Real.exp (1 * ∑ y ∈ {x}, |φ y|) ∂(μ i : Measure (X → ℝ)) ≤ K) :
    ∀ᵐ y ∂(ρ : Measure (X → EReal)), y x ∈ Set.range Real.toEReal := by
  obtain ⟨K, hK⟩ := h
  have : TopologicalSpace.PseudoMetrizableSpace (X → EReal) := inferInstance
  let : PseudoMetricSpace (X → EReal) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  let G : ℕ → Set (X → EReal) := fun R => {y | y x < ((-(R : ℝ) : ℝ) : EReal)} ∪ {y | (((R : ℝ) : ℝ) : EReal) < y x}
  have hG : ∀ R, IsOpen (G R) := fun R => (isOpen_lt (continuous_apply x) continuous_const).union (isOpen_lt continuous_const (continuous_apply x))
  have hpre : ∀ R, toExt ⁻¹' (G R) = {φ : X → ℝ | (R : ℝ) < |φ x|} := fun R => by
    ext φ
    simp only [G, toExt, Pi.map_apply, Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, EReal.coe_lt_coe_iff, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
  have h1 : ∀ R, (ρ : Measure (X → EReal)) (G R) ≤ ENNReal.ofReal (K * Real.exp (-(R : ℝ))) := fun R => by
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hρ (hG R)).trans ?_
    rw [← liminf_const (f := l) (ENNReal.ofReal (K * Real.exp (-(R : ℝ))))]
    refine liminf_le_liminf ?_
    filter_upwards [hK] with i hi
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply isEmbedding_toExt.continuous.measurable (hG R).measurableSet, hpre]
    exact measure_abs_gt_le hi R
  have h2 : Tendsto (fun R : ℕ => ENNReal.ofReal (K * Real.exp (-(R : ℝ)))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul K
    simpa using ENNReal.tendsto_ofReal this
  rw [ae_iff, ← nonpos_iff_eq_zero]
  refine ge_of_tendsto' h2 fun R => (measure_mono fun y hy => ?_).trans (h1 R)
  simp only [Set.mem_ofPred_eq, Set.mem_range, not_exists] at hy
  simp only [G, Set.mem_union, Set.mem_ofPred_eq]
  induction hyx : y x with
  | bot => exact Or.inl (EReal.bot_lt_coe _)
  | coe a => exact absurd hyx.symm (hy a)
  | top => exact Or.inr (EReal.coe_lt_top _)

/-- Along an ultrafilter, probability measures on `ℝ^X` with bounded exponential moments of every spin converge weakly. -/
private theorem exists_weak_limit [Countable X] (U : Ultrafilter ι) (μ : ι → ProbabilityMeasure (X → ℝ))
    (h : ∀ x : X, ∃ K : ℝ, ∀ᶠ i in U, Integrable (fun φ : X → ℝ => Real.exp (1 * ∑ y ∈ {x}, |φ y|)) (μ i : Measure (X → ℝ)) ∧
      ∫ φ, Real.exp (1 * ∑ y ∈ {x}, |φ y|) ∂(μ i : Measure (X → ℝ)) ≤ K) :
    ∃ ν : ProbabilityMeasure (X → ℝ), Tendsto μ U (𝓝 ν) := by
  have hρ : Tendsto (fun i => (μ i).map toExt) U (𝓝 (U.map fun i => (μ i).map toExt).lim) := (U.map fun i => (μ i).map toExt).le_nhds_lim
  set ρ := (U.map fun i => (μ i).map toExt).lim
  have hr : ∀ᵐ y ∂(ρ : Measure (X → EReal)), y ∈ Set.range (toExt (X := X)) := by
    rw [range_toExt]
    simp only [Set.mem_iInter, Set.mem_preimage]
    exact ae_all_iff.2 fun x => limit_coord_finite hρ x (h x)
  have he := measurableEmbedding_toExt (X := X)
  let ν : ProbabilityMeasure (X → ℝ) := ⟨(ρ : Measure (X → EReal)).comap toExt, he.isProbabilityMeasure_comap hr⟩
  have hν : ν.map toExt = ρ := ProbabilityMeasure.toMeasure_injective
    ((he.map_comap (ρ : Measure (X → EReal))).trans (Measure.restrict_eq_self_of_ae_mem hr))
  exact ⟨ν, tendsto_of_tendsto_map isEmbedding_toExt.isInducing (hν ▸ hρ)⟩

/-- Under uniform exponential moments, a measurable function of finitely many spins that grows at most exponentially is eventually integrable. -/
theorem eventually_integrable {l : Filter ι} {μ : ι → Measure (X → ℝ)} (h : HasUniformExpMoments μ l) {s : Finset X} {C : ℝ} {F : (X → ℝ) → ℝ}
    (hF : Measurable F) (hb : ∀ φ, |F φ| ≤ C * Real.exp (C * ∑ x ∈ s, |φ x|)) : ∀ᶠ i in l, Integrable F (μ i) := by
  obtain ⟨K, hK⟩ := h.2 s C
  filter_upwards [hK] with i hi
  exact integrable_of_expBound hi.1 hF.aestronglyMeasurable hb

/-- **Limits along an ultrafilter.** Laws on `ℝ^X`, for a countable set `X`, with uniform exponential moments converge along every ultrafilter to a law `ν` with exponential
moments, weakly and for all continuous functions of finitely many spins that grow at most exponentially. -/
theorem exists_limit [Countable X] (U : Ultrafilter ι) {μ : ι → Measure (X → ℝ)} (h : HasUniformExpMoments μ (U : Filter ι)) :
    ∃ ν : Measure (X → ℝ), HasExpMoments ν ∧ (∀ F : (X → ℝ) →ᵇ ℝ, Tendsto (fun i => ∫ φ, F φ ∂μ i) U (𝓝 (∫ φ, F φ ∂ν))) ∧
      ∀ (s : Finset X) (C : ℝ) (F : (X → ℝ) → ℝ), Continuous F → (∀ φ, |F φ| ≤ C * Real.exp (C * ∑ x ∈ s, |φ x|)) →
        Tendsto (fun i => ∫ φ, F φ ∂μ i) U (𝓝 (∫ φ, F φ ∂ν)) := by
  classical
  let P : ι → ProbabilityMeasure (X → ℝ) := fun i => if hi : IsProbabilityMeasure (μ i) then ⟨μ i, hi⟩ else ⟨Measure.dirac 0, inferInstance⟩
  have hP : ∀ᶠ i in (U : Filter ι), (P i : Measure (X → ℝ)) = μ i := h.1.mono fun i hi => congrArg ProbabilityMeasure.toMeasure (dite_eq_left hi)
  have hE : ∀ (s : Finset X) (C : ℝ), ∃ K : ℝ, ∀ᶠ i in (U : Filter ι), Integrable (fun φ : X → ℝ => Real.exp (C * ∑ x ∈ s, |φ x|)) (P i : Measure (X → ℝ)) ∧
      ∫ φ, Real.exp (C * ∑ x ∈ s, |φ x|) ∂(P i : Measure (X → ℝ)) ≤ K := fun s C => by
    obtain ⟨K, hK⟩ := h.2 s C
    exact ⟨K, by filter_upwards [hK, hP] with i hi hPi; rwa [hPi]⟩
  obtain ⟨ν, hν⟩ := exists_weak_limit U P fun x => hE {x} 1
  have hνE : HasExpMoments (ν : Measure (X → ℝ)) := ⟨inferInstance, fun s C => by
    obtain ⟨K, hK⟩ := hE s C
    exact integrable_of_tendsto hν (by fun_prop) (fun _ => (Real.exp_pos _).le) hK⟩
  refine ⟨ν, hνE, fun F => ?_, fun s C F hF hb => ?_⟩
  · refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν F).congr' ?_
    filter_upwards [hP] with i hi
    rw [hi]
  have hsq : ∀ φ, F φ ^ 2 ≤ C ^ 2 * Real.exp (2 * C * ∑ x ∈ s, |φ x|) := fun φ => by
    have h1 : C ^ 2 * Real.exp (2 * C * ∑ x ∈ s, |φ x|) = (C * Real.exp (C * ∑ x ∈ s, |φ x|)) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    rw [h1, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb φ) 2
  have hsqi : ∀ {ρ : Measure (X → ℝ)}, Integrable (fun φ : X → ℝ => Real.exp (2 * C * ∑ x ∈ s, |φ x|)) ρ → Integrable (fun φ => F φ ^ 2) ρ := fun hρ =>
    (hρ.const_mul (C ^ 2)).mono' (hF.pow 2).measurable.aestronglyMeasurable (Eventually.of_forall fun φ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hsq φ)
  obtain ⟨K, hK⟩ := hE s (2 * C)
  have := tendsto_integral_of_sq_bound (M := C ^ 2 * K) hν hF (by
    filter_upwards [hK] with i hi
    refine ⟨hsqi hi.1, (integral_mono (hsqi hi.1) (hi.1.const_mul _) hsq).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hi.2 (sq_nonneg C)) (hsqi (hνE.2 s (2 * C)))
  refine this.congr' ?_
  filter_upwards [hP] with i hi
  rw [hi]

end Phi44Eps.Proofs.Convergence
