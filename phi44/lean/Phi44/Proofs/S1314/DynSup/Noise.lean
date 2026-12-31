module

public import Phi44.Defs.P1b.Noise
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The Brownian motions `ξ(1_{[0,t]×{x}})` of lattice white noise (background for the critical supremum bound)

For a white noise `ξ` of intensity `latticeNoiseIntensity`, the process `t ↦ ξ(1_{[0,t]×{x}})` has Gaussian increments
`N(0, t - s)` (`ξ(1_{[0,t]×{x}}) - ξ(1_{[0,s]×{x}}) = ξ(1_{(s,t]×{x}})` a.s. by linearity), and `ξ(1_{[0,0]×{x}}) = 0` a.s.
-/

@[expose] public section

namespace Phi44.Proofs.DynSup

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private lemma nu_box (x : Site) {s t : ℝ} (hs : 0 ≤ s) :
    latticeNoiseIntensity (Set.Ioc s t ×ˢ {x}) = ENNReal.ofReal (t - s) := by
  rw [latticeNoiseIntensity, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc,
    Measure.count_singleton, mul_one]
  rw [show Set.Ioc s t ∩ Set.Ici 0 = Set.Ioc s t from
    Set.inter_eq_left.2 fun u hu => le_trans hs hu.1.le]
  simp

private lemma nu_box0 (x : Site) {t : ℝ} :
    latticeNoiseIntensity (Set.Icc 0 t ×ˢ {x}) = ENNReal.ofReal t := by
  rw [latticeNoiseIntensity, Measure.prod_prod, Measure.restrict_apply measurableSet_Icc,
    Measure.count_singleton, mul_one]
  rw [show Set.Icc 0 t ∩ Set.Ici 0 = Set.Icc 0 t from Set.inter_eq_left.2 fun u hu => hu.1]
  simp

private lemma memLp_box (x : Site) {S : Set ℝ} (hS : MeasurableSet S)
    (h : latticeNoiseIntensity (S ×ˢ {x}) ≠ ⊤) :
    MemLp ((S ×ˢ {x}).indicator (1 : ℝ × Site → ℝ)) 2 (latticeNoiseIntensity) :=
  memLp_indicator_const 2 (hS.prod (measurableSet_singleton x)) (1 : ℝ) (Or.inr h)

private lemma sq_box (x : Site) {S : Set ℝ} (hS : MeasurableSet S) :
    ∫ u, ((S ×ˢ {x}).indicator (1 : ℝ × Site → ℝ) u) ^ 2 ∂latticeNoiseIntensity =
      (latticeNoiseIntensity).real (S ×ˢ {x}) := by
  have : ∀ u, ((S ×ˢ {x}).indicator (1 : ℝ × Site → ℝ) u) ^ 2 = (S ×ˢ {x}).indicator 1 u := by
    intro u; by_cases hu : u ∈ S ×ˢ {x} <;> simp [hu]
  simp_rw [this]
  exact integral_indicator_one (hS.prod (measurableSet_singleton x))

/-- The increments `ξ(1_{[0,t]×{x}}) - ξ(1_{[0,s]×{x}})` are `N(0, t - s)`. -/
theorem lattice_site_increment_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : (ℝ × Site → ℝ) → Ω → ℝ}
    (hξ : IsWhiteNoise (latticeNoiseIntensity) ξ P) (x : Site) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    HasLaw (fun ω => ξ (timeSiteIndicator t x) ω - ξ (timeSiteIndicator s x) ω)
      (gaussianReal 0 (t - s).toNNReal) P := by
  have ht : 0 ≤ t := hs.trans hst
  have hmt : MemLp (timeSiteIndicator t x) 2 (latticeNoiseIntensity) :=
    memLp_box x measurableSet_Icc (by rw [nu_box0 x]; exact ENNReal.ofReal_ne_top)
  have hms : MemLp (timeSiteIndicator s x) 2 (latticeNoiseIntensity) :=
    memLp_box x measurableSet_Icc (by rw [nu_box0 x]; exact ENNReal.ofReal_ne_top)
  have hk : MemLp ((Set.Ioc s t ×ˢ {x}).indicator (1 : ℝ × Site → ℝ)) 2 (latticeNoiseIntensity) :=
    memLp_box x measurableSet_Ioc (by rw [nu_box x hs]; exact ENNReal.ofReal_ne_top)
  have hfun : ((-1 : ℝ) • timeSiteIndicator s x + timeSiteIndicator t x) =
      (Set.Ioc s t ×ˢ {x}).indicator (1 : ℝ × Site → ℝ) := by
    funext u
    obtain ⟨a, y⟩ := u
    by_cases hy : y = x
    · subst hy
      simp only [Pi.add_apply, Pi.smul_apply, timeSiteIndicator, Set.indicator_apply, Set.mem_prod,
        Set.mem_Icc, Set.mem_Ioc, Set.mem_singleton_iff, and_true, smul_eq_mul, Pi.one_apply]
      by_cases h1 : 0 ≤ a <;> by_cases h2 : a ≤ s <;> by_cases h3 : a ≤ t <;> first | (exfalso; linarith) | simp [h1, h2, h3]
    · simp [timeSiteIndicator, hy]
  have hlin := hξ.linear (-1) _ _ hms hmt
  rw [hfun] at hlin
  have hlaw := hξ.hasLaw _ hk
  have hvar : (∫ u, ((Set.Ioc s t ×ˢ {x}).indicator (1 : ℝ × Site → ℝ) u) ^ 2 ∂latticeNoiseIntensity) = t - s := by
    rw [sq_box x measurableSet_Ioc, measureReal_def, nu_box x hs, ENNReal.toReal_ofReal (sub_nonneg.2 hst)]
  rw [hvar] at hlaw
  refine hlaw.congr ?_
  filter_upwards [hlin] with ω hω
  simp only [hω]; ring

/-- `ξ(1_{[0,0]×{x}}) = 0` almost surely. -/
theorem lattice_site_zero_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : (ℝ × Site → ℝ) → Ω → ℝ}
    (hξ : IsWhiteNoise (latticeNoiseIntensity) ξ P) (x : Site) :
    ξ (timeSiteIndicator 0 x) =ᵐ[P] fun _ => 0 := by
  have hm : MemLp (timeSiteIndicator 0 x) 2 (latticeNoiseIntensity) :=
    memLp_box x measurableSet_Icc (by rw [nu_box0 x]; exact ENNReal.ofReal_ne_top)
  have hlaw := hξ.hasLaw _ hm
  have hvar : (∫ u, (timeSiteIndicator 0 x u) ^ 2 ∂latticeNoiseIntensity) = 0 := by
    rw [timeSiteIndicator, sq_box x measurableSet_Icc, measureReal_def, nu_box0 x]; simp
  rw [hvar, Real.toNNReal_zero, gaussianReal_zero_var] at hlaw
  exact hlaw.ae_eq_of_dirac

/-- A fourth-moment bound for increments of lattice white noise. -/
theorem noise_fourth_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      {ξ : (ℝ × Site → ℝ) → Ω → ℝ}, IsWhiteNoise latticeNoiseIntensity ξ P →
      ∀ (x : Site) {s t : ℝ}, 0 ≤ s → s ≤ t →
        (∫⁻ ω, ENNReal.ofReal ((ξ (timeSiteIndicator t x) ω - ξ (timeSiteIndicator s x) ω) ^ 4) ∂P)
          ≤ ENNReal.ofReal (C * (t - s) ^ 2) := by
  let C := ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1
  refine ⟨C, integral_nonneg fun _ => by positivity, ?_⟩
  intro Ω _ P ξ hξ x s t hs hst
  have hl := lattice_site_increment_law hξ x hs hst
  let v := (t - s).toNNReal
  let σ : ℝ := Real.sqrt v
  have hσ : σ ^ 2 = (v : ℝ) := Real.sq_sqrt v.coe_nonneg
  have hv : (v : ℝ) = t - s := Real.coe_toNNReal _ (sub_nonneg.mpr hst)
  have hmap : (gaussianReal 0 1).map (fun z => σ * z) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · rw [mul_one]
      exact Subtype.ext hσ
  have hi : Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [id, Real.norm_eq_abs]
    exact Even.pow_abs ⟨2, rfl⟩ z
  have hme : Measurable (fun z : ℝ => ENNReal.ofReal (z ^ 4)) := by fun_prop
  rw [← hl.map_eq] at hmap
  rw [← lintegral_map' hme.aemeasurable hl.aemeasurable, ← hmap, lintegral_map hme (by fun_prop)]
  have he (z : ℝ) : (σ * z) ^ 4 = σ ^ 4 * z ^ 4 := mul_pow _ _ _
  simp_rw [he, ENNReal.ofReal_mul (by positivity : 0 ≤ σ ^ 4)]
  rw [lintegral_const_mul _ hme, ← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ => by positivity), ← ENNReal.ofReal_mul (by positivity)]
  rw [show σ ^ 4 = (t - s) ^ 2 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hσ, hv]]
  exact le_of_eq (congrArg ENNReal.ofReal (mul_comm _ _))

end Phi44.Proofs.DynSup
