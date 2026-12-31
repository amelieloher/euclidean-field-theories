module

public import SigmaModel.Proofs.Cost.TraceLow.Hat
public import SigmaModel.Proofs.Cost.TraceLow.Conditional

/-! Averaging the retained length over the future and the conditional box,
L5125–L5129. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CostTraceLow

open FormCalc

variable {n J : ℕ} {s u : ℕ → ℕ} [∀ i, NeZero (s i)] [∀ i, NeZero (u i)]

/-- The conditional exterior mean of a history test. -/
@[expose] noncomputable def doubleMean (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (Q : Finset (Site (s 0) (u 0))) (f : (rectChain s u).LocHistory J n → ℝ)
    (η : Config (Site (s 0) (u 0)) n) : ℝ :=
  ∫ q, (rectChain s u).liftHat g b f (glue Q q η) ∂condLaw β Q η

variable (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (Q : Finset (Site (s 0) (u 0)))
    (A : ℕ → ℝ) (hn : 2 ≤ n) (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)

include A hn hr in
private theorem mean_integrable (f : (rectChain s u).LocHistory J n → ℝ)
    (hf : Continuous f) (η : Config (Site (s 0) (u 0)) n) :
    Integrable (fun q => (rectChain s u).liftHat g b f (glue Q q η)) (condLaw β Q η) := by
  have : IsProbabilityMeasure (condLaw β Q η) := isProbabilityMeasure_condLaw (by omega) β Q η
  obtain ⟨hm, C, hC⟩ := forward_measurable_bounded (rectChain s u) g b A hn β hr f hf
  exact Integrable.of_bound (hm.comp (continuous_glue Q η).measurable).aestronglyMeasurable
    C (.of_forall fun q => hC _)

include A hn hr in
theorem doubleMean_mono (f f' : (rectChain s u).LocHistory J n → ℝ)
    (hf : Continuous f) (hf' : Continuous f') (hle : ∀ ω, f ω ≤ f' ω)
    (η : Config (Site (s 0) (u 0)) n) :
    doubleMean g b β Q f η ≤ doubleMean g b β Q f' η := by
  apply integral_mono (mean_integrable g b β Q A hn hr f hf η)
    (mean_integrable g b β Q A hn hr f' hf' η)
  intro q
  exact integral_mono
    (future_integrable (rectChain s u) g b A hn hr f hf _)
    (future_integrable (rectChain s u) g b A hn hr f' hf' _) (fun V => hle _)

include A hn hr in
theorem doubleMean_affine (a c : ℝ) (f : (rectChain s u).LocHistory J n → ℝ)
    (hf : Continuous f) (η : Config (Site (s 0) (u 0)) n) :
    doubleMean g b β Q (fun ω => a + c * f ω) η = a + c * doubleMean g b β Q f η := by
  have : IsProbabilityMeasure (condLaw β Q η) := isProbabilityMeasure_condLaw (by omega) β Q η
  have he (q : Config Q n) :
      (rectChain s u).liftHat g b (fun ω => a + c * f ω) (glue Q q η) =
        a + c * (rectChain s u).liftHat g b f (glue Q q η) := by
    have : IsProbabilityMeasure ((rectChain s u).liftFutureLaw (J := J) g b (glue Q q η)) :=
      Tools.liftFutureLaw_probability (rectChain s u) g b A hn hr _
    unfold TorusChain.liftHat
    rw [integral_add (integrable_const a)
      ((future_integrable (rectChain s u) g b A hn hr f hf _).const_mul c)]
    simp [integral_const_mul]
  unfold doubleMean
  simp_rw [he]
  rw [integral_add (integrable_const a) ((mean_integrable g b β Q A hn hr f hf η).const_mul c)]
  simp [integral_const_mul]

include A hn hr in
theorem doubleMean_sum {ι : Type*} (T : Finset ι)
    (f : ι → (rectChain s u).LocHistory J n → ℝ) (hf : ∀ i ∈ T, Continuous (f i))
    (η : Config (Site (s 0) (u 0)) n) :
    doubleMean g b β Q (fun ω => ∑ i ∈ T, f i ω) η =
      ∑ i ∈ T, doubleMean g b β Q (f i) η := by
  have he (q : Config Q n) :
      (rectChain s u).liftHat g b (fun ω => ∑ i ∈ T, f i ω) (glue Q q η) =
        ∑ i ∈ T, (rectChain s u).liftHat g b (f i) (glue Q q η) :=
    integral_finsetSum T fun i hi =>
      future_integrable (rectChain s u) g b A hn hr (f i) (hf i hi) _
  unfold doubleMean
  simp_rw [he]
  exact integral_finsetSum T fun i hi => mean_integrable g b β Q A hn hr (f i) (hf i hi) η

theorem doubleMean_nonneg (f : (rectChain s u).LocHistory J n → ℝ) (hf : ∀ ω, 0 ≤ f ω)
    (η : Config (Site (s 0) (u 0)) n) : 0 ≤ doubleMean g b β Q f η :=
  integral_nonneg fun _ => integral_nonneg fun _ => hf _

/-- Two conditional averages contract the history moment. -/
theorem doubleMean_moment {v : ℕ → ℕ} [∀ i, NeZero (v i)]
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (Q : Finset (Site (v 0) (v 0))) (A : ℕ → ℝ) (hn : 3 ≤ n)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (hcompat : (rectChain v v).IsCompatible g J)
    (m : ℝ) (hm : 1 ≤ m) (f : (rectChain v v).LocHistory J n → ℝ)
    (hf : Continuous f) :
    Measurable (doubleMean g b β Q f) ∧
      eLpNorm (doubleMean g b β Q f) (ENNReal.ofReal m) (torusLaw β (v 0) (v 0) n) ≤
        eLpNorm f (ENNReal.ofReal m) ((rectChain v v).locHistoryLaw g b β J) := by
  let X := rectChain v v
  have : IsProbabilityMeasure (X.locHistoryLaw (n := n) g b β J) :=
    (LocHistoryMarginals.proof n hn g A b β J X hcompat hr).1
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hmem : MemLp f (ENNReal.ofReal m) (X.locHistoryLaw g b β J) :=
    hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnorm := (Tools.liftHat_memLp X g b A (by omega : 2 ≤ n) β hr m hm f hmem).2
  rw [LocReflectionProof.rectangular_marginal_zero v v g b β (by omega : 0 < n)] at hnorm
  obtain ⟨hM, hB⟩ := forward_measurable_bounded X g b A (by omega) β hr f hf
  have h := conditional_moment (by omega : 0 < n) β Q m hm (X.liftHat g b f) hM hB
  exact ⟨h.1, h.2.trans hnorm⟩

end SigmaModel.CostTraceLow
