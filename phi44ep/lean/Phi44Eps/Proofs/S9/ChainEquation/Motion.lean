module

public import Phi44Eps.Defs.S9.Chain
public import Phi44Eps.Proofs.S9.Chain.Coarse
public import Phi44Eps.Proofs.S9.ChainEquation.Completion
public import Phi44Eps.Proofs.S9.ChainEquation.Time
public import Phi44Eps.Proofs.S9.ChainEquation.Wiener
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The noise of the chain as a Gaussian motion

Paper `paper/phi44eps.tex`, lines 2990–2993. Let `ζ` be the noise of a chain and `s` a length of its base. In the time `t = log(s/r)` the process `M_t = ζ_r - ζ_s` is a Gaussian motion
with the covariance `α d_r K_r dt` (`isGaussianMotion_noise`), and its increments after the time `u` are independent of the field and of the observations at the lengths at least
`s e^{-u}` (`indep_noise`). `M` is set to zero on the null set where the paths of `ζ` are not continuous.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

namespace Phi44Eps.Proofs.ChainEquation

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞} {h : TorusField N} {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → TorusField N}
  {H : ℝ → Ω → TorusField N} {s : ℝ}

/-- The length `s e^{-t}` at the time `max(t,0)`. -/
@[expose] noncomputable def lengthAt (s t : ℝ) : ℝ := s * Real.exp (-max t 0)

theorem lengthAt_of_nonneg {t : ℝ} (ht : 0 ≤ t) : lengthAt s t = s * Real.exp (-t) := by rw [lengthAt, max_eq_left ht]

theorem continuous_lengthAt (s : ℝ) : Continuous (lengthAt s) := by
  unfold lengthAt
  fun_prop

theorem lengthAt_mem (hs : 0 < s) (t : ℝ) : lengthAt s t ∈ Ioc 0 s :=
  ⟨mul_pos hs (Real.exp_pos _), mul_le_of_le_one_right hs.le (Real.exp_le_one_iff.2 (neg_nonpos.2 (le_max_right _ _)))⟩

theorem lengthAt_mem_chain (hs : s ∈ chainLengths R) (t : ℝ) : lengthAt s t ∈ chainLengths R := Chain.fine_subset hs (lengthAt_mem hs.1 t)

theorem length_antitone (hs : 0 < s) {u v : ℝ} (h : u ≤ v) : s * Real.exp (-v) ≤ s * Real.exp (-u) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h)) hs.le

/-- An event of probability one on which all paths of the noise are continuous. -/
theorem exists_goodEvent (hch : IsTorusChain N ε g lam R h φ H P) :
    ∃ E : Set Ω, MeasurableSet E ∧ (∀ᵐ ω ∂P, ω ∈ E) ∧ ∀ ω ∈ E, ∀ x, ContinuousOn (fun r => Chain.chainNoise N ε R h φ H r ω x) (chainLengths R) := by
  have h1 := hch.noise.continuous
  refine ⟨(toMeasurable P {ω | ¬ ∀ x, ContinuousOn (fun r => Chain.chainNoise N ε R h φ H r ω x) (chainLengths R)})ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, fun ω hω => ?_⟩
  · rw [ae_iff]
    simp only [mem_compl_iff, not_not, ofPred_mem_eq]
    rw [measure_toMeasurable]
    exact h1
  · by_contra hc
    exact hω (subset_toMeasurable _ _ hc)

variable (N ε R h φ H s) in
/-- `M_t = ζ_r - ζ_s`, `r = s e^{-t}`, on the event `E`. -/
@[expose] noncomputable def noiseMotion (E : Set Ω) (t : ℝ) : Ω → TorusField N :=
  E.indicator fun ω => Chain.chainNoise N ε R h φ H (lengthAt s t) ω - Chain.chainNoise N ε R h φ H s ω

variable {E : Set Ω}

omit m in
theorem noiseMotion_zero (ω : Ω) : noiseMotion N ε R h φ H s E 0 ω = 0 := by
  rw [noiseMotion, lengthAt_of_nonneg le_rfl, neg_zero, Real.exp_zero, mul_one]
  by_cases hω : ω ∈ E
  · rw [indicator_of_mem hω, sub_self]
  · rw [indicator_of_notMem hω]

theorem noiseMotion_ae (hE : ∀ᵐ ω ∂P, ω ∈ E) (t : ℝ) :
    noiseMotion N ε R h φ H s E t =ᵐ[P] fun ω => Chain.chainNoise N ε R h φ H (lengthAt s t) ω - Chain.chainNoise N ε R h φ H s ω := by
  filter_upwards [hE] with ω hω
  rw [noiseMotion, indicator_of_mem hω]

theorem measurable_noiseMotion (hch : IsTorusChain N ε g lam R h φ H P) (hs : s ∈ chainLengths R) (hEm : MeasurableSet E) (t : ℝ) :
    Measurable (noiseMotion N ε R h φ H s E t) :=
  ((Chain.measurable_chainNoise hch (lengthAt_mem_chain hs t)).sub (Chain.measurable_chainNoise hch hs)).indicator hEm

omit m in
theorem continuous_noiseMotion (hs : s ∈ chainLengths R) (hEc : ∀ ω ∈ E, ∀ x, ContinuousOn (fun r => Chain.chainNoise N ε R h φ H r ω x) (chainLengths R)) (ω : Ω) :
    Continuous fun t => noiseMotion N ε R h φ H s E t ω := by
  by_cases hω : ω ∈ E
  · simp only [noiseMotion, indicator_of_mem hω]
    refine continuous_pi fun x => ?_
    exact ((hEc ω hω x).comp_continuous (continuous_lengthAt s) fun t => lengthAt_mem_chain hs t).sub continuous_const
  · simp only [noiseMotion, indicator_of_notMem hω]
    exact continuous_const

private theorem ae_reduced (hE : ∀ᵐ ω ∂P, ω ∈ E) (t : ℝ) (x : TorusSite N) :
    (fun ω => Chain.reduced 1 s (Chain.chainNoise N ε R h φ H) (lengthAt s t) ω x) =ᵐ[P] fun ω => noiseMotion N ε R h φ H s E t ω x := by
  filter_upwards [noiseMotion_ae (N := N) (ε := ε) (R := R) (h := h) (φ := φ) (H := H) (s := s) hE t] with ω hω
  rw [hω, Chain.reduced_eq, Matrix.one_mulVec]

/-- **`M` is a Gaussian motion** with the covariance `α d_r K_r dt` (lines 2992–2993). -/
theorem isGaussianMotion_noise (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hch : IsTorusChain N ε g lam R h φ H P) (hs : s ∈ chainLengths R) (hEm : MeasurableSet E)
    (hE : ∀ᵐ ω ∂P, ω ∈ E) (hEc : ∀ ω ∈ E, ∀ x, ContinuousOn (fun r => Chain.chainNoise N ε R h φ H r ω x) (chainLengths R)) :
    IsGaussianMotion (rateMatrix N ε s) (noiseMotion N ε R h φ H s E) P := by
  have hP := hch.isProbabilityMeasure
  have hn : IsGaussianNoise (chainLengths R) (fun u v => torusWindowMatrix N ε (max u v) R) (Chain.chainNoise N ε R h φ H) P := hch.noise
  have hg := (Chain.isGaussianProcess_reduced hn hs (fun _ : ℝ × TorusSite N => (1 : Matrix (TorusSite N) (TorusSite N) ℝ))
    (fun p => ⟨lengthAt s p.1, lengthAt_mem_chain hs p.1⟩) fun p => p.2).congr fun p => ae_reduced hE p.1 p.2
  have h0 (t : ℝ) (x : TorusSite N) : ∫ ω, noiseMotion N ε R h φ H s E t ω x ∂P = 0 := by
    rw [← integral_congr_ae (ae_reduced hE t x)]
    exact Chain.integral_reduced hn hs 1 (lengthAt_mem_chain hs t) x
  refine ⟨continuous_noiseMotion hs hEc, measurable_noiseMotion hch hs hEm, hg, h0, fun u v hu hv y z => ?_⟩
  let Z (t : ℝ) (x : TorusSite N) (ω : Ω) : ℝ := Chain.reduced 1 s (Chain.chainNoise N ε R h φ H) (lengthAt s t) ω x
  have h1 (t : ℝ) (x : TorusSite N) : ∫ ω, Z t x ω ∂P = 0 := Chain.integral_reduced hn hs 1 (lengthAt_mem_chain hs t) x
  have h2 (t : ℝ) (x : TorusSite N) : MemLp (Z t x) 2 P := ((hg.hasGaussianLaw_eval (t, x)).memLp_two).ae_eq (ae_reduced hE t x).symm
  have h3 := covariance_eq_sub (h2 u y) (h2 v z)
  rw [h1, h1, mul_zero, sub_zero] at h3
  have h4 : ∫ ω, noiseMotion N ε R h φ H s E u ω y * noiseMotion N ε R h φ H s E v ω z ∂P = cov[Z u y, Z v z; P] :=
    (integral_congr_ae ((ae_reduced hE u y).symm.mul (ae_reduced hE v z).symm)).trans h3.symm
  have hmax : max (lengthAt s u) (lengthAt s v) = s * Real.exp (-min u v) := by
    rw [lengthAt_of_nonneg hu, lengthAt_of_nonneg hv]
    rcases le_total u v with huv | huv
    · rw [min_eq_left huv, max_eq_left (length_antitone hs.1 huv)]
    · rw [min_eq_right huv, max_eq_right (length_antitone hs.1 huv)]
  rw [h4, Chain.cov_reduced hn hs 1 1 (lengthAt_mem_chain hs u) (lengthAt_mem_chain hs v), Matrix.transpose_one,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, max_eq_right (lengthAt_mem hs.1 u).2, max_eq_left (lengthAt_mem hs.1 v).2, max_self, hmax,
    ← window_eq_integral hε hε1 hs.1, Chain.window_add ε _ hs.1 R]
  change torusWindowMatrix N ε (s * Real.exp (-min u v)) (ENNReal.ofReal s) y z + torusWindowMatrix N ε s R y z - torusWindowMatrix N ε s R y z - torusWindowMatrix N ε s R y z +
    torusWindowMatrix N ε s R y z = _
  ring

/-- The noise at the lengths up to `r`, minus `ζ_r`, is independent of the field and of the observations at the lengths at least `r`. This is `Chain.indepFun_fine`, here also
for `r = R`. -/
private theorem indepFun_past (hch : IsTorusChain N ε g lam R h φ H P) {r : ℝ} (hr : r ∈ chainLengths R) :
    IndepFun (fun ω => (φ ω, obsPath H (coarseLengths r R) ω)) (obsPath (fun v => Chain.reduced 1 r (Chain.chainNoise N ε R h φ H) v) (Ioc 0 r)) P := by
  have hP := hch.isProbabilityMeasure
  have hn : IsGaussianNoise (chainLengths R) (fun u v => torusWindowMatrix N ε (max u v) R) (Chain.chainNoise N ε R h φ H) P := hch.noise
  let Z := Chain.chainNoise N ε R h φ H
  have hU := Chain.coarse_subset (R := R) hr.1
  have hV := Chain.fine_subset hr
  have hm (u : ℝ) (hu : u ∈ chainLengths R) : Measurable (Z u) := Chain.measurable_chainNoise hch hu
  have h1 : IndepFun (obsPath Z (coarseLengths r R)) (obsPath (fun v => Chain.reduced 1 r Z v) (Ioc 0 r)) P := by
    have h2 := Chain.indepFun_reduced hn hm hr hU hV (fun _ => 0) (fun _ => 1) fun u hu v hv => by
      rw [Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, sub_zero, add_zero, Matrix.transpose_one, Matrix.mul_one, max_eq_left (hv.2.trans hu.1), max_eq_left hu.1]
      exact sub_self _
    have e : (fun u => Chain.reduced (0 : Matrix (TorusSite N) (TorusSite N) ℝ) r Z u) = Z := by
      funext u ω
      rw [Chain.reduced_eq, Matrix.zero_mulVec, sub_zero]
    rwa [e] at h2
  have ev (v : ℝ) (hv : v ∈ chainLengths R) : Measurable fun f : chainLengths R → TorusField N => f ⟨v, hv⟩ := measurable_pi_apply _
  have hB : Measurable fun (f : chainLengths R → TorusField N) (v : Ioc 0 r) => f ⟨v, hV v.2⟩ - (1 : Matrix (TorusSite N) (TorusSite N) ℝ) *ᵥ f ⟨r, hr⟩ :=
    Measurable.of_eval fun v => (ev v (hV v.2)).sub ((Chain.measurable_mulVec 1).comp (ev r hr))
  have hA : Measurable fun (f : chainLengths R → TorusField N) (u : coarseLengths r R) => f ⟨u, hU u.2⟩ := Measurable.of_eval fun u => ev u (hU u.2)
  have hZ : Measurable (obsPath Z (chainLengths R)) := Measurable.of_eval fun u => hm u u.2
  have h3 : IndepFun φ (fun ω => (obsPath Z (coarseLengths r R) ω, obsPath (fun v => Chain.reduced 1 r Z v) (Ioc 0 r) ω)) P := hch.indep.comp measurable_id (hA.prodMk hB)
  have h4 := Chain.indepFun_prodMk hch.measurable_field (hA.comp hZ) (hB.comp hZ) h3 h1
  have hT : Measurable fun p : TorusField N × (coarseLengths r R → TorusField N) => (p.1, fun u : coarseLengths r R => h + torusWindowMatrix N ε u R *ᵥ p.1 + p.2 u) :=
    measurable_fst.prodMk (Measurable.of_eval fun u =>
      (((Chain.measurable_mulVec (torusWindowMatrix N ε u R)).comp measurable_fst).const_add h).add ((measurable_pi_apply u).comp measurable_snd))
  have h5 := h4.comp hT measurable_id
  have e : (fun p : TorusField N × (coarseLengths r R → TorusField N) => (p.1, fun u : coarseLengths r R => h + torusWindowMatrix N ε u R *ᵥ p.1 + p.2 u)) ∘
      (fun ω => (φ ω, obsPath Z (coarseLengths r R) ω)) = fun ω => (φ ω, obsPath H (coarseLengths r R) ω) := by
    funext ω
    refine Prod.ext rfl (funext fun u => ?_)
    exact (Chain.obs_eq_chainNoise (N := N) (ε := ε) (R := R) (h := h) (φ := φ) (H := H) u ω).symm
  exact e ▸ h5

variable (φ H) in
/-- The σ-algebra of the field and of the observations at the lengths at least `r`. -/
@[expose, instance_reducible] def pastSigma (r : ℝ) (R : ℝ≥0∞) : MeasurableSpace Ω := MeasurableSpace.comap (fun ω => (φ ω, obsPath H (coarseLengths r R) ω)) inferInstance

/-- **The increments of `M` after the time `u`** are independent of the field and of the observations at the lengths at least `s e^{-u}` (line 2992). -/
theorem indep_noise (hch : IsTorusChain N ε g lam R h φ H P) (hs : s ∈ chainLengths R) (hEm : MeasurableSet E) (hE : ∀ᵐ ω ∂P, ω ∈ E) {u : ℝ} (hu : 0 ≤ u) :
    ∃ m' : MeasurableSpace Ω, Indep m' (completed P (pastSigma φ H (s * Real.exp (-u)) R)) P ∧
      ∀ v, u ≤ v → Measurable[m'] fun ω => noiseMotion N ε R h φ H s E v ω - noiseMotion N ε R h φ H s E u ω := by
  have hr : s * Real.exp (-u) ∈ chainLengths R := lengthAt_of_nonneg (s := s) hu ▸ lengthAt_mem_chain hs u
  let Y := obsPath (fun v => Chain.reduced 1 (s * Real.exp (-u)) (Chain.chainNoise N ε R h φ H) v) (Ioc 0 (s * Real.exp (-u)))
  have hM := measurable_noiseMotion (E := E) hch hs hEm
  refine ⟨completed P (MeasurableSpace.comap Y inferInstance), indep_completed (indepFun_past hch hr).symm, fun v huv => ?_⟩
  have hv : s * Real.exp (-v) ∈ Ioc 0 (s * Real.exp (-u)) := ⟨mul_pos hs.1 (Real.exp_pos _), length_antitone hs.1 huv⟩
  refine measurable_completed (f := fun ω => Y ω ⟨_, hv⟩) ((measurable_pi_apply _).comp (comap_measurable Y)) ?_ ((hM v).sub (hM u))
  filter_upwards [noiseMotion_ae (N := N) (ε := ε) (R := R) (h := h) (φ := φ) (H := H) (s := s) hE v,
    noiseMotion_ae (N := N) (ε := ε) (R := R) (h := h) (φ := φ) (H := H) (s := s) hE u] with ω h1 h2
  rw [h1, h2, lengthAt_of_nonneg hu, lengthAt_of_nonneg (hu.trans huv), sub_sub_sub_cancel_right]
  change _ = Chain.reduced 1 _ _ _ ω
  rw [Chain.reduced_eq, Matrix.one_mulVec]

end Phi44Eps.Proofs.ChainEquation
