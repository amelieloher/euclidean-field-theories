module

public import Phi44Eps.Statements.S9.ChainStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S9.ChainExists.HeatNoise
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Chains of observations exist

Paper `paper/phi44eps.tex`, line 2954. The target is `observationChainExists`. On the product of the space of fields with the law `E_{R,h}` and a space with the noise of
`exists_heatNoise` one puts `h_r = h + D_{r,R} φ + ζ_r`. The noise reads the second factor only, so it is independent of the field.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Phi44Eps.Proofs

namespace ChainExists

/-! ### The product space -/

private theorem isGaussianNoise_snd {X F Ω : Type} [MeasurableSpace F] [MeasurableSpace Ω] {μ : Measure F} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Set ℝ} {C : ℝ → ℝ → X → X → ℝ} {ζ : ℝ → Ω → X → ℝ} (hm : ∀ r, Measurable (ζ r)) (h : IsGaussianNoise S C ζ P) :
    IsGaussianNoise S C (fun r (q : F × Ω) => ζ r q.2) (μ.prod P) := by
  have hs : MeasurePreserving (Prod.snd : F × Ω → Ω) (μ.prod P) P := measurePreserving_snd
  have hx (r : ℝ) (x : X) : Measurable fun ω => ζ r ω x := (measurable_pi_apply x).comp (hm r)
  refine ⟨⟨fun I => ⟨?_, ?_⟩⟩, fun r hr x => ?_, fun r hr r' hr' x y => ?_, hs.quasiMeasurePreserving.ae h.continuous⟩
  · exact (h.gaussian.hasGaussianLaw I).aemeasurable.comp_quasiMeasurePreserving hs.quasiMeasurePreserving
  · have hI := (h.gaussian.hasGaussianLaw I).isGaussian_map
    have hIm : Measurable fun ω => I.restrict fun p : S × X => ζ p.1 ω p.2 := Measurable.of_eval fun p => hx _ _
    rw [← hs.map_eq, Measure.map_map hIm hs.measurable] at hI
    exact hI
  · rw [← h.mean_zero r hr x, ← hs.map_eq, integral_map hs.measurable.aemeasurable (hx r x).aestronglyMeasurable, hs.map_eq]
  · rw [← h.covariance r hr r' hr' x y]
    conv_rhs => rw [← hs.map_eq]
    rw [covariance_map_fun (hx r x).aestronglyMeasurable (hx r' y).aestronglyMeasurable hs.measurable.aemeasurable]

/-- From a noise to a chain. -/
private theorem exists_observations {X : Type} [Countable X] (R : ℝ≥0∞) (D : ℝ → X → X → ℝ) (μ : Measure (X → ℝ)) [IsProbabilityMeasure μ] (h : X → ℝ)
    (hN : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ζ : ℝ → Ω → X → ℝ), IsProbabilityMeasure P ∧ (∀ r, Measurable (ζ r)) ∧
      IsGaussianNoise (chainLengths R) (fun r r' => D (max r r')) ζ P) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (φ : Ω → X → ℝ) (H : ℝ → Ω → X → ℝ), IsObservations R D μ h φ H P := by
  obtain ⟨Ω, mΩ, P, ζ, hP, hm, hζ⟩ := hN
  let H : ℝ → (X → ℝ) × Ω → X → ℝ := fun r q x => h x + ∑' y, D r x y * q.1 y + ζ r q.2 x
  have he : obsNoise D (fun _ => h) Prod.fst H = fun r (q : (X → ℝ) × Ω) => ζ r q.2 := by
    funext r q x
    simp only [obsNoise, H]
    ring
  refine ⟨(X → ℝ) × Ω, inferInstance, μ.prod P, Prod.fst, H, inferInstance, measurable_fst, fun r _ => Measurable.of_eval fun x => ?_, ?_, ?_, ?_⟩
  · have h1 : Measurable fun q : (X → ℝ) × Ω => ∑' y, D r x y * q.1 y :=
      (StronglyMeasurable.tsum fun y => (((measurable_pi_apply y).comp measurable_fst).const_mul (D r x y)).stronglyMeasurable).measurable
    exact (h1.const_add (h x)).add ((measurable_pi_apply x).comp ((hm r).comp measurable_snd))
  · exact measurePreserving_fst.map_eq
  · rw [he]
    exact isGaussianNoise_snd hm hζ
  · rw [he]
    have hp : Measurable (obsPath ζ (chainLengths R)) := Measurable.of_eval fun r => hm r
    exact indepFun_prod measurable_id hp

/-! ### The kernels -/

private theorem alpha_pos {ε : ℝ} (hε : 0 ≤ ε) : 0 < alphaExp ε / 2 := by
  rw [alphaExp]
  linarith

private theorem subordConst_nonneg {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) : 0 ≤ subordConst ε :=
  div_nonneg (alpha_pos hε).le (Real.Gamma_pos_of_pos (by rw [alphaExp]; linarith)).le

/-- `D_r - D_R` is the integral over the times `r² < t ≤ R²`, for `0 < r ≤ R ≤ ∞`. -/
private theorem window_eq {f : ℝ → ℝ} (hf : ∀ a, 0 < a → IntegrableOn f (Ioi a)) (c : ℝ) {r : ℝ} {R : ℝ≥0∞} (hr : r ∈ chainLengths R) :
    c * ∫ t in windowTimes r R, f t = c * (∫ t in Ioi (r ^ 2), f t) - if R = ⊤ then 0 else c * ∫ t in Ioi (R.toReal ^ 2), f t := by
  split_ifs with hR
  · have e : windowTimes r R = Ioi (r ^ 2) := ext fun t => ⟨fun ht => ht.1, fun ht => ⟨ht, fun h => absurd hR h⟩⟩
    rw [e, sub_zero]
  · have e : windowTimes r R = Ioc (r ^ 2) (R.toReal ^ 2) := ext fun t => ⟨fun ht => ⟨ht.1, ht.2 hR⟩, fun ht => ⟨ht.1, fun _ => ht.2⟩⟩
    have hle : r ≤ R.toReal := (ENNReal.ofReal_le_iff_le_toReal hR).1 hr.2
    rw [e, ← mul_sub, intervalIntegral.integral_Ioi_sub_Ioi (hf _ (pow_pos hr.1 2)) (pow_le_pow_left₀ hr.1.le hle 2),
      intervalIntegral.integral_of_le (pow_le_pow_left₀ hr.1.le hle 2)]

private theorem max_mem {R : ℝ≥0∞} {r r' : ℝ} (hr : r ∈ chainLengths R) (hr' : r' ∈ chainLengths R) : max r r' ∈ chainLengths R := by
  rcases max_choice r r' with h | h <;> rw [h] <;> assumption

private theorem noise_congr {X Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Set ℝ} {C C' : ℝ → ℝ → X → X → ℝ} {ζ : ℝ → Ω → X → ℝ}
    (hC : ∀ r ∈ S, ∀ r' ∈ S, ∀ x y, C r r' x y = C' r r' x y) (h : IsGaussianNoise S C ζ P) : IsGaussianNoise S C' ζ P :=
  ⟨h.gaussian, h.mean_zero, fun r hr r' hr' x y => (h.covariance r hr r' hr' x y).trans (hC r hr r' hr' x y), h.continuous⟩

/-- The semigroup property in the form used by `exists_heatNoise`. -/
private theorem hasSum_half {X : Type} [AddCommGroup X] {p : ℝ → X → ℝ} (hn : ∀ t x, p t (-x) = p t x)
    (hs : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ x, HasSum (fun y => p s y * p t (x - y)) (p (s + t) x)) (t : ℝ) (ht : 0 < t) (x y : X) :
    HasSum (fun z => p (t / 2) (x - z) * p (t / 2) (y - z)) (p t (x - y)) := by
  have h := hs (t / 2) (t / 2) (by positivity) (by positivity) (x - y)
  rw [add_halves, ← (Equiv.subLeft x).hasSum_iff] at h
  refine h.congr_fun fun z => ?_
  rw [Function.comp_apply, Equiv.subLeft_apply, ← hn _ (y - z)]
  congr 2
  abel

/-! ### The lattice -/

private theorem heatKernel_neg (t : ℝ) (x : Site) : heatKernel t (-x) = heatKernel t x := by
  have h (p : Space) : momentumDot p (-x) = -momentumDot p x := by simp [momentumDot]
  simp only [heatKernel, laplaceKernel, h, Real.cos_neg]

private theorem exists_latticeNoise {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (R : ℝ≥0∞) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ζ : ℝ → Ω → Field), IsProbabilityMeasure P ∧ (∀ r, Measurable (ζ r)) ∧
      IsGaussianNoise (chainLengths R) (fun r r' x y => windowKernel ε (max r r') R (x - y)) ζ P := by
  obtain ⟨Ω, mΩ, P, ζ, hP, hm, h⟩ := exists_heatNoise (alpha_pos hε) (subordConst_nonneg hε hε1) Kernels.continuous_heatKernel
    (fun t ht => Kernels.heatKernel_nonneg ht) (fun t ht => Kernels.heatKernel_le_one ht)
    (hasSum_half heatKernel_neg fun s t _ ht x => Kernels.hasSum_heatKernel_mul ht x) R
  refine ⟨Ω, mΩ, P, ζ, hP, hm, noise_congr (fun r hr r' hr' x y => ?_) h⟩
  rw [window_eq (fun a ha => integrableOn_heatWeight (alpha_pos hε) Kernels.continuous_heatKernel (fun t ht => Kernels.heatKernel_nonneg ht)
    (fun t ht => Kernels.heatKernel_le_one ht) ha (x - y)) _ (max_mem hr hr'), windowKernel, cutKernelTop]
  split_ifs <;> rfl

/-! ### The tori -/

section Torus

variable {N : ℕ} [NeZero N]

private theorem continuous_torusHeat (x : TorusSite N) : Continuous fun t => torusHeatKernel N t x := by
  unfold torusHeatKernel torusLaplaceKernel
  fun_prop

private theorem torusHeat_neg (t : ℝ) (x : TorusSite N) : torusHeatKernel N t (-x) = torusHeatKernel N t x := (torusFourier N).2.2.2.2.2.1 _ x

private theorem torusHeat_le_one {t : ℝ} (ht : 0 ≤ t) (x : TorusSite N) : torusHeatKernel N t x ≤ 1 := by
  rw [← Kernels.sum_torusHeatKernel N t]
  exact Finset.single_le_sum (f := fun y => torusHeatKernel N t y) (fun y _ => Kernels.torusHeatKernel_nonneg N ht y) (Finset.mem_univ x)

private theorem exists_torusNoise (N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (R : ℝ≥0∞) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ζ : ℝ → Ω → TorusField N), IsProbabilityMeasure P ∧ (∀ r, Measurable (ζ r)) ∧
      IsGaussianNoise (chainLengths R) (fun r r' => torusWindowMatrix N ε (max r r') R) ζ P := by
  obtain ⟨Ω, mΩ, P, ζ, hP, hm, h⟩ := exists_heatNoise (alpha_pos hε) (subordConst_nonneg hε hε1) (continuous_torusHeat (N := N))
    (fun t ht => Kernels.torusHeatKernel_nonneg N ht) (fun t ht => torusHeat_le_one ht)
    (hasSum_half torusHeat_neg fun s t _ _ x => Kernels.torusHeatKernel_mul N s t x ▸ hasSum_fintype _) R
  refine ⟨Ω, mΩ, P, ζ, hP, hm, noise_congr (fun r hr r' hr' x y => ?_) h⟩
  rw [window_eq (fun a ha => integrableOn_heatWeight (alpha_pos hε) (continuous_torusHeat (N := N)) (fun t ht => Kernels.torusHeatKernel_nonneg N ht)
    (fun t ht => torusHeat_le_one ht) ha (x - y)) _ (max_mem hr hr'), torusWindowMatrix, torusWindowKernel, torusCutKernelTop]
  split_ifs <;> rfl

end Torus

end ChainExists

/-- **Existence of the chain** (`Phi44Eps.ObservationChainExists.Stmt`, line 2954). -/
theorem observationChainExists : Phi44Eps.ObservationChainExists.Stmt := by
  refine ⟨fun N _ ε g lam R h hε hε1 hg _ => ?_, fun ε g lam R h hε hε1 _ _ hex => ?_⟩
  · have hF := ferroLawIsProbability (TorusSite N) g (-lam) (torusMatrix N ε lam (torusCutKernelTop N ε R)) h hg.1
    have instTorusLawProbability : IsProbabilityMeasure (torusCutLawTop N ε g lam R h) := ferroLaw_isProbabilityMeasure hF.1 hF.2.1
    exact ChainExists.exists_observations R _ _ h (ChainExists.exists_torusNoise N hε hε1 R)
  · have instLatticeLawProbability : IsProbabilityMeasure (cutLawTop ε g lam R h) := hex.1
    exact ChainExists.exists_observations R (fun r x y => windowKernel ε r R (x - y)) _ h (ChainExists.exists_latticeNoise hε hε1 R)

end Phi44Eps.Proofs
