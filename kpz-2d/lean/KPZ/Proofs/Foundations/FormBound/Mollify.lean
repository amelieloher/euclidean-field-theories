module

public import KPZ.Statements.Foundations.GeneralAnalysis
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Mollification preserves the form bound

Use nonnegative compactly supported bumps of mass one. Fubini expresses the
form of the convolution as the bump average of the original form evaluated
on translated tests. Lebesgue differentiation gives almost-everywhere
convergence. The convolution derivative has a uniform bound given by the
(L¹) norm of the derivative of the bump.
-/

open Filter MeasureTheory ContinuousLinearMap
open scoped Convolution Topology NNReal

namespace KPZ.Foundations.FormBound

private theorem abs_le_conv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    {φ V : E → ℝ} (hφ : Integrable φ) (hp : ∀ x, 0 ≤ φ x)
    (hmass : ∫ x, φ x = 1) (hV : Measurable V) {K : ℝ} (hK : ∀ x, |V x| ≤ K)
    (hV₀ : ∀ x, 0 ≤ V x) (x : E) :
    0 ≤ (φ ⋆ V) x ∧ |(φ ⋆ V) x| ≤ K := by
  let F (z : E) := φ z * V (x - z)
  have hFi : Integrable F := by
    refine (hφ.const_mul K).mono' (hφ.aestronglyMeasurable.mul
      (hV.comp (measurable_const.sub measurable_id)).aestronglyMeasurable) ?_
    exact ae_of_all _ fun z => by
      change ‖φ z * V (x - z)‖ ≤ K * φ z
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp z), mul_comm K]
      exact mul_le_mul_of_nonneg_left (hK _) (hp z)
  have h0 : 0 ≤ ∫ z, F z := integral_nonneg fun z => mul_nonneg (hp z) (hV₀ _)
  change 0 ≤ (∫ z, F z) ∧ |∫ z, F z| ≤ K
  refine ⟨h0, ?_⟩
  rw [abs_of_nonneg h0, ← mul_one K, ← hmass, ← integral_const_mul]
  exact integral_mono hFi (hφ.const_mul K) fun z =>
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hK _)) (hp z)).trans_eq (mul_comm _ _)

private theorem convolution_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    {φ V : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (hV : Measurable V) {K : ℝ} (hK : ∀ x, |V x| ≤ K) :
    ∃ L : ℝ≥0, LipschitzWith L (φ ⋆ V) := by
  have hloc : LocallyIntegrable V volume :=
    (locallyIntegrable_const K).mono hV.aestronglyMeasurable
      (ae_of_all _ fun x => (hK x).trans (le_abs_self K))
  let D := fderiv ℝ φ
  have hD : Continuous D := hφ.continuous_fderiv (by norm_num)
  have hiD : Integrable (fun z => ‖D z‖) :=
    hD.norm.integrable_of_hasCompactSupport (hs.fderiv ℝ).norm
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  let L : ℝ≥0 := ⟨K * ∫ z, ‖D z‖, mul_nonneg hK₀ (integral_nonneg fun _ => norm_nonneg _)⟩
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  have hder (x : E) := hs.hasFDerivAt_convolution_left B hφ hloc x
  refine ⟨L, lipschitzWith_of_nnnorm_fderiv_le (fun x => (hder x).differentiableAt) fun x => ?_⟩
  change ‖fderiv ℝ (φ ⋆ V) x‖ ≤ (L : ℝ)
  rw [(hder x).fderiv]
  change ‖∫ z, B.precompL E (D z) (V (x - z))‖ ≤ _
  have he (z : E) : B.precompL E (D z) (V (x - z)) = V (x - z) • D z := by
    ext v
    simp [B, lsmul_apply, mul_comm]
  simp_rw [he]
  have hi : Integrable (fun z => V (x - z) • D z) := by
    refine (hiD.const_mul K).mono'
      ((hV.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.smul
        hD.aestronglyMeasurable) ?_
    exact ae_of_all _ fun z => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _)
  refine (norm_integral_le_integral_norm _).trans ?_
  change (∫ z, ‖V (x - z) • D z‖) ≤ K * ∫ z, ‖D z‖
  rw [← integral_const_mul]
  exact integral_mono hi.norm (hiD.const_mul K) fun z => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _)

private theorem convolution_form {n : ℕ} {V φ : (Fin n → Plane) → ℝ}
    (hV : Measurable V) {K Λ : ℝ} (hK : ∀ x, |V x| ≤ K)
    (hφ : Measurable φ) (hφi : Integrable φ) (hp : ∀ x, 0 ≤ φ x) (hmass : ∫ x, φ x = 1)
    (hform : ∀ f : (Fin n → Plane) → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      (∫ x, V x * f x ^ 2) ≤ Λ * (∫ x, f x ^ 2) +
        (∫ x, ∑ i, ∑ j : Fin 2,
          (fderiv ℝ f x (Pi.single i (EuclideanSpace.single j (1 : ℝ)))) ^ 2) / 2)
    {f : (Fin n → Plane) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    (∫ x, (φ ⋆ V) x * f x ^ 2) ≤ Λ * (∫ x, f x ^ 2) +
      (∫ x, ∑ i, ∑ j : Fin 2,
        (fderiv ℝ f x (Pi.single i (EuclideanSpace.single j (1 : ℝ)))) ^ 2) / 2 := by
  let E := Fin n → Plane
  let D (x : E) := ∑ i, ∑ j : Fin 2,
        (fderiv ℝ f x (Pi.single i (EuclideanSpace.single j (1 : ℝ)))) ^ 2
  let F (p : E × E) := φ p.2 * V (p.1 - p.2) * f p.1 ^ 2
  let C := Λ * (∫ x, f x ^ 2) + (∫ x, D x) / 2
  have hf₂ : Integrable (fun x => f x ^ 2) :=
    (hf.continuous.pow 2).integrable_of_hasCompactSupport (by rw [pow_two]; exact hs.mul_right)
  have hFi : Integrable F ((volume : Measure E).prod volume) := by
    refine ((hf₂.mul_prod hφi).const_mul K).mono' ?_ ?_
    · exact (((hφ.comp measurable_snd).mul (hV.comp (measurable_fst.sub measurable_snd))).mul
        ((hf.continuous.measurable.comp measurable_fst).pow_const 2)).aestronglyMeasurable
    · exact ae_of_all _ fun p => by
        change |φ p.2 * V (p.1 - p.2) * f p.1 ^ 2| ≤ K * (f p.1 ^ 2 * φ p.2)
        rw [abs_mul, abs_mul, abs_of_nonneg (hp p.2), abs_of_nonneg (sq_nonneg (f p.1))]
        calc
          _ ≤ φ p.2 * K * f p.1 ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK _) (hp _)) (sq_nonneg _)
          _ = _ := by ring
  have hshift (z : E) : ∫ x, V (x - z) * f x ^ 2 ≤ C := by
    let g (x : E) := f (x + z)
    have hg : ContDiff ℝ (⊤ : ℕ∞) g := hf.comp (contDiff_id.add contDiff_const)
    have hgs : HasCompactSupport g := hs.comp_homeomorph (Homeomorph.addRight z)
    have h := hform g hg hgs
    have hgV : (∫ x, V x * g x ^ 2) = ∫ x, V (x - z) * f x ^ 2 := by
      simpa only [add_sub_cancel_right] using
        (integral_add_right_eq_self (fun x => V (x - z) * f x ^ 2) z)
    have hg₂ : (∫ x, g x ^ 2) = ∫ x, f x ^ 2 := integral_add_right_eq_self (fun x => f x ^ 2) z
    have hgD : (∫ x, ∑ i, ∑ j : Fin 2,
        (fderiv ℝ g x (Pi.single i (EuclideanSpace.single j (1 : ℝ)))) ^ 2) =
          ∫ x, D x := by
      have hd (x : E) : fderiv ℝ g x = fderiv ℝ f (x + z) :=
        fderiv_comp_add_right z
      simp_rw [hd]
      exact integral_add_right_eq_self D z
    rwa [hgV, hg₂, hgD] at h
  change _ ≤ C
  calc
    _ = ∫ x, ∫ z, F (x, z) := by
      apply integral_congr_ae
      filter_upwards [hFi.prod_right_ae] with x _
      rw [convolution, ← integral_mul_const]
      rfl
    _ = ∫ z, ∫ x, F (x, z) := integral_integral_swap hFi
    _ ≤ ∫ z, φ z * C := by
      refine integral_mono hFi.integral_prod_right (hφi.mul_const C) fun z => ?_
      have he : (∫ x, F (x, z)) = φ z * ∫ x, V (x - z) * f x ^ 2 := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x => mul_assoc _ _ _)
      rw [he]
      exact mul_le_mul_of_nonneg_left (hshift z) (hp z)
    _ = _ := by rw [integral_mul_const, hmass, one_mul]

/-- Bounded nonnegative potentials admit Lipschitz approximants with the same form constant. -/
public theorem exists_lipschitz_potentials {n : ℕ} {V : (Fin n → Plane) → ℝ}
    (hV : Measurable V) {K Λ : ℝ} (hK : ∀ x, |V x| ≤ K) (hV₀ : ∀ x, 0 ≤ V x)
    (hform : ∀ f : (Fin n → Plane) → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      (∫ x, V x * f x ^ 2) ≤ Λ * (∫ x, f x ^ 2) +
        (∫ x, ∑ i, ∑ j : Fin 2,
          (fderiv ℝ f x (Pi.single i (EuclideanSpace.single j (1 : ℝ)))) ^ 2) / 2) :
    ∃ W : ℕ → (Fin n → Plane) → ℝ,
      (∀ j, ∃ L : ℝ≥0, LipschitzWith L (W j)) ∧
      (∀ j x, 0 ≤ W j x ∧ |W j x| ≤ K) ∧
      (∀ᵐ x ∂volume, Tendsto (fun j => W j x) atTop (𝓝 (V x))) ∧
      ∀ j (f : (Fin n → Plane) → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
        (∫ x, W j x * f x ^ 2) ≤ Λ * (∫ x, f x ^ 2) +
          (∫ x, ∑ i, ∑ k : Fin 2,
            (fderiv ℝ f x (Pi.single i (EuclideanSpace.single k (1 : ℝ)))) ^ 2) / 2 := by
  let E := Fin n → Plane
  let r (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  let b (j : ℕ) : ContDiffBump (0 : E) :=
    ⟨r j, 2 * r j, hr j, by linarith only [hr j]⟩
  let φ (j : ℕ) := (b j).normed (volume : Measure E)
  have hs (j : ℕ) : HasCompactSupport (φ j) := (b j).hasCompactSupport_normed
  have hd (j : ℕ) : ContDiff ℝ 1 (φ j) := (b j).contDiff_normed
  have hi (j : ℕ) : Integrable (φ j) := (hd j).continuous.integrable_of_hasCompactSupport (hs j)
  have hp (j : ℕ) (x : E) : 0 ≤ φ j x := (b j).nonneg_normed x
  have hm (j : ℕ) : ∫ x, φ j x = 1 := (b j).integral_normed
  refine ⟨fun j => φ j ⋆ V, fun j => convolution_lipschitz (hd j) (hs j) hV hK,
    fun j x => abs_le_conv (hi j) (hp j) (hm j) hV hK hV₀ x, ?_, ?_⟩
  · have hloc : LocallyIntegrable V volume :=
      (locallyIntegrable_const K).mono hV.aestronglyMeasurable
        (ae_of_all _ fun x => (hK x).trans (le_abs_self K))
    apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := b) (K := 2)
    · simpa only [b, r, mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    · exact Eventually.of_forall fun _ => le_rfl
    · exact hloc
  · exact fun j _ hf hfS => convolution_form hV hK (hd j).continuous.measurable
      (hi j) (hp j) (hm j) hform hf hfS

end KPZ.Foundations.FormBound
