module

public import Phi44.Defs.S1314.TorusDynamics
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The Brownian motions `ξ(1_{[0,t]×{x}})` of a torus white noise (background for `torusLangevinExists`)

For a white noise `ξ` of intensity `torusNoiseIntensity L`, the process `t ↦ ξ(1_{[0,t]×{x}})` has Gaussian increments
`N(0, t - s)` (`ξ(1_{[0,t]×{x}}) - ξ(1_{[0,s]×{x}}) = ξ(1_{(s,t]×{x}})` a.s. by linearity), and `ξ(1_{[0,0]×{x}}) = 0` a.s.
-/

@[expose] public section

namespace Phi44.Proofs.TorusExist

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {L : ℕ} [NeZero L]

private lemma nu_box (x : TorusSite L) {s t : ℝ} (hs : 0 ≤ s) :
    torusNoiseIntensity L (Set.Ioc s t ×ˢ {x}) = ENNReal.ofReal (t - s) := by
  rw [torusNoiseIntensity, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc,
    Measure.count_singleton, mul_one]
  rw [show Set.Ioc s t ∩ Set.Ici 0 = Set.Ioc s t from
    Set.inter_eq_left.2 fun u hu => le_trans hs hu.1.le]
  simp

private lemma nu_box0 (x : TorusSite L) {t : ℝ} :
    torusNoiseIntensity L (Set.Icc 0 t ×ˢ {x}) = ENNReal.ofReal t := by
  rw [torusNoiseIntensity, Measure.prod_prod, Measure.restrict_apply measurableSet_Icc,
    Measure.count_singleton, mul_one]
  rw [show Set.Icc 0 t ∩ Set.Ici 0 = Set.Icc 0 t from Set.inter_eq_left.2 fun u hu => hu.1]
  simp

omit [NeZero L] in
private lemma memLp_box (x : TorusSite L) {S : Set ℝ} (hS : MeasurableSet S)
    (h : torusNoiseIntensity L (S ×ˢ {x}) ≠ ⊤) :
    MemLp ((S ×ˢ {x}).indicator (1 : ℝ × TorusSite L → ℝ)) 2 (torusNoiseIntensity L) :=
  memLp_indicator_const 2 (hS.prod (measurableSet_singleton x)) (1 : ℝ) (Or.inr h)

omit [NeZero L] in
private lemma sq_box (x : TorusSite L) {S : Set ℝ} (hS : MeasurableSet S) :
    ∫ u, ((S ×ˢ {x}).indicator (1 : ℝ × TorusSite L → ℝ) u) ^ 2 ∂torusNoiseIntensity L =
      (torusNoiseIntensity L).real (S ×ˢ {x}) := by
  have : ∀ u, ((S ×ˢ {x}).indicator (1 : ℝ × TorusSite L → ℝ) u) ^ 2 = (S ×ˢ {x}).indicator 1 u := by
    intro u; by_cases hu : u ∈ S ×ˢ {x} <;> simp [hu]
  simp_rw [this]
  exact integral_indicator_one (hS.prod (measurableSet_singleton x))

/-- The increments `ξ(1_{[0,t]×{x}}) - ξ(1_{[0,s]×{x}})` are `N(0, t - s)`. -/
theorem site_increment_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    (hξ : IsWhiteNoise (torusNoiseIntensity L) ξ P) (x : TorusSite L) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    HasLaw (fun ω => ξ (torusTimeSiteIndicator t x) ω - ξ (torusTimeSiteIndicator s x) ω)
      (gaussianReal 0 (t - s).toNNReal) P := by
  have ht : 0 ≤ t := hs.trans hst
  have hmt : MemLp (torusTimeSiteIndicator t x) 2 (torusNoiseIntensity L) :=
    memLp_box x measurableSet_Icc (by rw [nu_box0 x]; exact ENNReal.ofReal_ne_top)
  have hms : MemLp (torusTimeSiteIndicator s x) 2 (torusNoiseIntensity L) :=
    memLp_box x measurableSet_Icc (by rw [nu_box0 x]; exact ENNReal.ofReal_ne_top)
  have hk : MemLp ((Set.Ioc s t ×ˢ {x}).indicator (1 : ℝ × TorusSite L → ℝ)) 2 (torusNoiseIntensity L) :=
    memLp_box x measurableSet_Ioc (by rw [nu_box x hs]; exact ENNReal.ofReal_ne_top)
  have hfun : ((-1 : ℝ) • torusTimeSiteIndicator s x + torusTimeSiteIndicator t x) =
      (Set.Ioc s t ×ˢ {x}).indicator (1 : ℝ × TorusSite L → ℝ) := by
    funext u
    obtain ⟨a, y⟩ := u
    by_cases hy : y = x
    · subst hy
      simp only [Pi.add_apply, Pi.smul_apply, torusTimeSiteIndicator, Set.indicator_apply, Set.mem_prod,
        Set.mem_Icc, Set.mem_Ioc, Set.mem_singleton_iff, and_true, smul_eq_mul, Pi.one_apply]
      by_cases h1 : 0 ≤ a <;> by_cases h2 : a ≤ s <;> by_cases h3 : a ≤ t <;> first | (exfalso; linarith) | simp [h1, h2, h3]
    · simp [torusTimeSiteIndicator, hy]
  have hlin := hξ.linear (-1) _ _ hms hmt
  rw [hfun] at hlin
  have hlaw := hξ.hasLaw _ hk
  have hvar : (∫ u, ((Set.Ioc s t ×ˢ {x}).indicator (1 : ℝ × TorusSite L → ℝ) u) ^ 2 ∂torusNoiseIntensity L) = t - s := by
    rw [sq_box x measurableSet_Ioc, measureReal_def, nu_box x hs, ENNReal.toReal_ofReal (sub_nonneg.2 hst)]
  rw [hvar] at hlaw
  refine hlaw.congr ?_
  filter_upwards [hlin] with ω hω
  simp only [hω]; ring

/-- `ξ(1_{[0,0]×{x}}) = 0` almost surely. -/
theorem site_zero_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    (hξ : IsWhiteNoise (torusNoiseIntensity L) ξ P) (x : TorusSite L) :
    ξ (torusTimeSiteIndicator 0 x) =ᵐ[P] fun _ => 0 := by
  have hm : MemLp (torusTimeSiteIndicator 0 x) 2 (torusNoiseIntensity L) :=
    memLp_box x measurableSet_Icc (by rw [nu_box0 x]; exact ENNReal.ofReal_ne_top)
  have hlaw := hξ.hasLaw _ hm
  have hvar : (∫ u, (torusTimeSiteIndicator 0 x u) ^ 2 ∂torusNoiseIntensity L) = 0 := by
    rw [torusTimeSiteIndicator, sq_box x measurableSet_Icc, measureReal_def, nu_box0 x]; simp
  rw [hvar, Real.toNNReal_zero, gaussianReal_zero_var] at hlaw
  exact hlaw.ae_eq_of_dirac

end Phi44.Proofs.TorusExist
