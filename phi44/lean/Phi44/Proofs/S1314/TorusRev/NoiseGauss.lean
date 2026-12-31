module

public import Phi44.Defs.S1314.TorusDynamics
public import Phi44.Proofs.S1314.TorusRev.Wiener.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# The Brownian motions of a white noise on the torus

For a white noise `ξ` of intensity `Leb|_{[0,∞)} ⊗ counting` on `[0,∞) × (ℤ/Lℤ)⁴`, the values
`ξ(1_{[0,t]×{x}})` have the finite-dimensional laws of the coordinates `γ_x(t)` of the Wiener measure:
every finite linear combination of either family is centred Gaussian with variance
`∑ c_p c_q δ_{x_p x_q} min(t_p, t_q)`, and a finite measure on `ℝ^J` is determined by the laws of
its linear functionals.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Phi44.Proofs.TorusRev

/-- The covariance `δ_{xy} min(s, t)` of a standard Brownian motion indexed by sites. -/
def brownCov {ι : Type*} [DecidableEq ι] (p q : ι × ℝ≥0) : ℝ :=
  if p.1 = q.1 then min (p.2 : ℝ) q.2 else 0

section WhiteNoise

variable {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω] {ν : Measure T}
  {ξ : (T → ℝ) → Ω → ℝ} {P : Measure Ω}

theorem whiteNoise_zero_ae (hξ : IsWhiteNoise ν ξ P) : ξ 0 =ᵐ[P] 0 := by
  have h := hξ.linear 1 0 0 MemLp.zero MemLp.zero
  simp only [one_smul, add_zero, one_mul] at h
  filter_upwards [h] with ω hω
  simp only [Pi.zero_apply]
  linarith

theorem whiteNoise_sum_ae {J : Type*} (hξ : IsWhiteNoise ν ξ P) (s : Finset J) (c : J → ℝ)
    (h : J → T → ℝ) (hh : ∀ j, MemLp (h j) 2 ν) :
    ξ (∑ j ∈ s, c j • h j) =ᵐ[P] fun ω => ∑ j ∈ s, c j * ξ (h j) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact whiteNoise_zero_ae hξ
  | insert a s ha ih =>
    have hs : MemLp (∑ j ∈ s, c j • h j) 2 ν :=
      memLp_finsetSum' s fun j _ => (hh j).const_smul (c j)
    have hl := hξ.linear (c a) (h a) _ (hh a) hs
    rw [Finset.sum_insert ha]
    filter_upwards [hl, ih] with ω h1 h2
    rw [h1, h2, Finset.sum_insert ha]

theorem whiteNoise_hasLaw_sum {J : Type*} (hξ : IsWhiteNoise ν ξ P) (s : Finset J) (c : J → ℝ)
    (h : J → T → ℝ) (hh : ∀ j, MemLp (h j) 2 ν) :
    HasLaw (fun ω => ∑ j ∈ s, c j * ξ (h j) ω)
      (gaussianReal 0 (∫ t, (∑ j ∈ s, c j • h j) t ^ 2 ∂ν).toNNReal) P :=
  (hξ.hasLaw _ (memLp_finsetSum' s fun j _ => (hh j).const_smul (c j))).congr
    (whiteNoise_sum_ae hξ s c h hh).symm

theorem integral_sq_finsetSum {J : Type*} (s : Finset J) (c : J → ℝ) (h : J → T → ℝ)
    (hh : ∀ j, MemLp (h j) 2 ν) :
    ∫ t, (∑ j ∈ s, c j • h j) t ^ 2 ∂ν =
      ∑ j ∈ s, ∑ k ∈ s, c j * c k * ∫ t, h j t * h k t ∂ν := by
  have hint : ∀ j k, Integrable (fun t => c j * c k * (h j t * h k t)) ν := fun j k =>
    ((hh j).integrable_mul (hh k)).const_mul _
  have e : ∀ t, (∑ j ∈ s, c j • h j) t ^ 2 = ∑ j ∈ s, ∑ k ∈ s, c j * c k * (h j t * h k t) := by
    intro t
    rw [Finset.sum_apply, sq, Finset.sum_mul_sum]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => hint j k]
  exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

end WhiteNoise

section Torus

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
theorem measurableSet_timeSite (t : ℝ) (x : TorusSite L) :
    MeasurableSet (Set.Icc 0 t ×ˢ {x} : Set (ℝ × TorusSite L)) :=
  measurableSet_Icc.prod (measurableSet_singleton x)

theorem torusNoiseIntensity_prod (A : Set ℝ) (B : Set (TorusSite L)) (hA : MeasurableSet A) :
    torusNoiseIntensity L (A ×ˢ B) = volume (A ∩ Set.Ici 0) * Measure.count B := by
  rw [torusNoiseIntensity, Measure.prod_prod, Measure.restrict_apply hA]

theorem memLp_torusTimeSiteIndicator (t : ℝ) (x : TorusSite L) :
    MemLp (torusTimeSiteIndicator t x) 2 (torusNoiseIntensity L) := by
  refine memLp_indicator_const 2 (measurableSet_timeSite t x) (1 : ℝ) (Or.inr ?_)
  rw [torusNoiseIntensity_prod _ _ measurableSet_Icc, Measure.count_singleton, mul_one]
  exact (measure_mono Set.inter_subset_left).trans_lt (by simp) |>.ne

theorem integral_torusTimeSiteIndicator_mul (s t : ℝ≥0) (x y : TorusSite L) :
    ∫ z, torusTimeSiteIndicator (s : ℝ) x z * torusTimeSiteIndicator (t : ℝ) y z
      ∂torusNoiseIntensity L = brownCov (x, s) (y, t) := by
  have e : (fun z => torusTimeSiteIndicator (s : ℝ) x z * torusTimeSiteIndicator (t : ℝ) y z) =
      ((Set.Icc 0 (s : ℝ) ∩ Set.Icc 0 (t : ℝ)) ×ˢ ({x} ∩ {y})).indicator 1 := by
    rw [← Set.prod_inter_prod, Set.inter_indicator_one]
    rfl
  have hm : MeasurableSet ((Set.Icc 0 (s : ℝ) ∩ Set.Icc 0 (t : ℝ)) ×ˢ ({x} ∩ {y}) :
      Set (ℝ × TorusSite L)) :=
    (measurableSet_Icc.inter measurableSet_Icc).prod
      ((measurableSet_singleton x).inter (measurableSet_singleton y))
  rw [e, integral_indicator_one hm, Measure.real,
    torusNoiseIntensity_prod _ _ (measurableSet_Icc.inter measurableSet_Icc), Set.Icc_inter_Icc]
  have hI : Set.Icc ((0 : ℝ) ⊔ 0) ((s : ℝ) ⊓ t) ∩ Set.Ici 0 = Set.Icc 0 ((s : ℝ) ⊓ t) := by
    ext r; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici, max_self]; tauto
  rw [hI, Real.volume_Icc, sub_zero, brownCov]
  by_cases hxy : x = y
  · subst hxy
    simp only [Set.inter_self, Measure.count_singleton, mul_one, ↓reduceIte]
    exact ENNReal.toReal_ofReal (le_min s.2 t.2)
  · have : ({x} ∩ {y} : Set (TorusSite L)) = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]; rintro rfl; exact hxy
    simp [this, hxy]

end Torus

/-- A finite measure on `ℝ^J` is determined by the laws of the linear forms `v ↦ ∑ c_j v_j`. -/
theorem measure_eq_of_map_linear {J : Type*} [Fintype J] {μ ν : Measure (J → ℝ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ c : J → ℝ, μ.map (fun v => ∑ j, c j * v j) = ν.map (fun v => ∑ j, c j * v j)) :
    μ = ν := by
  classical
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have hL : (L : (J → ℝ) → ℝ) = fun v => ∑ j, L (fun j' => if j = j' then 1 else 0) * v j := by
    funext v
    rw [show L v = (L : (J → ℝ) →ₗ[ℝ] ℝ) v from rfl, LinearMap.pi_apply_eq_sum_univ]
    simp only [smul_eq_mul, ContinuousLinearMap.coe_coe]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, hL, h]

/-- The Wiener side: finite linear combinations of coordinates are centred Gaussian with the
Brownian covariance. -/
theorem wienerMeasure_map_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset (ι × ℝ≥0)) (c : I → ℝ) :
    (Wiener.wienerMeasure ι).map (fun γ => ∑ p : I, c p * γ p.1.2 p.1.1) =
      gaussianReal 0 (∑ p : I, ∑ q : I, c p * c q * brownCov p.1 q.1).toNNReal := by
  let W := Wiener.wienerMeasure ι
  have hGP := (Wiener.isGaussianProcess_wienerMeasure (ι := ι)).hasGaussianLaw I
  let A : (I → ℝ) →L[ℝ] ℝ := ∑ p : I, c p • ContinuousLinearMap.proj p
  have hA := hGP.map_fun A
  have e : (fun γ : Wiener.WienerPath ι => A (I.restrict fun p => γ p.2 p.1)) =
      fun γ => ∑ p : I, c p * γ p.1.2 p.1.1 := by
    funext γ
    simp [A, Finset.restrict]
  rw [e] at hA
  have hY : ∀ p : I, HasGaussianLaw (fun γ : Wiener.WienerPath ι => γ p.1.2 p.1.1) W := fun p =>
    (Wiener.isGaussianProcess_wienerMeasure (ι := ι)).hasGaussianLaw_eval p.1
  have hL2 : ∀ p : I, MemLp (fun γ : Wiener.WienerPath ι => c p * γ p.1.2 p.1.1) 2 W := fun p =>
    (hY p).memLp_two.const_mul (c p)
  rw [hA.map_eq_gaussianReal]
  congr 1
  · rw [integral_finsetSum _ fun p _ => (hL2 p).integrable one_le_two]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [integral_const_mul, Wiener.integral_eval_wienerMeasure, mul_zero]
  · congr 1
    rw [variance_fun_sum hL2]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right,
      Wiener.covariance_eval_wienerMeasure, brownCov]
    ring

/-- The values of a white noise of the torus at the indicators `1_{[0,t]×{x}}` have the
finite-dimensional laws of the coordinates of the Wiener measure. -/
theorem whiteNoise_fdd_eq_wiener {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    (hξ : IsWhiteNoise (torusNoiseIntensity L) ξ P) (I : Finset (TorusSite L × ℝ≥0)) :
    P.map (fun ω (p : I) => ξ (torusTimeSiteIndicator (p.1.2 : ℝ) p.1.1) ω) =
      (Wiener.wienerMeasure (TorusSite L)).map (fun γ (p : I) => γ p.1.2 p.1.1) := by
  classical
  let h : I → ℝ × TorusSite L → ℝ := fun p => torusTimeSiteIndicator (p.1.2 : ℝ) p.1.1
  have hh : ∀ p, MemLp (h p) 2 (torusNoiseIntensity L) := fun p =>
    memLp_torusTimeSiteIndicator _ _
  have hV : AEMeasurable (fun ω (p : I) => ξ (torusTimeSiteIndicator (p.1.2 : ℝ) p.1.1) ω) P :=
    AEMeasurable.of_eval fun p => (hξ.hasLaw _ (hh p)).aemeasurable
  have hVW : Measurable (fun (γ : Wiener.WienerPath (TorusSite L)) (p : I) => γ p.1.2 p.1.1) :=
    Measurable.of_eval fun p => Wiener.measurable_eval_coord p.1.2 p.1.1
  refine measure_eq_of_map_linear fun c => ?_
  have hlin : Measurable (fun v : I → ℝ => ∑ j, c j * v j) := by fun_prop
  rw [Measure.map_map hlin hVW, AEMeasurable.map_map_of_aemeasurable hlin.aemeasurable hV]
  change P.map (fun ω => ∑ p ∈ Finset.univ, c p * ξ (h p) ω) = _
  rw [(whiteNoise_hasLaw_sum hξ Finset.univ c h hh).map_eq, integral_sq_finsetSum _ _ _ hh]
  rw [show ((fun v : I → ℝ => ∑ j, c j * v j) ∘ fun γ (p : I) => γ p.1.2 p.1.1) =
    fun γ : Wiener.WienerPath (TorusSite L) => ∑ p : I, c p * γ p.1.2 p.1.1 from rfl,
    wienerMeasure_map_linear]
  congr 3
  funext p
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_torusTimeSiteIndicator_mul]

end Phi44.Proofs.TorusRev
