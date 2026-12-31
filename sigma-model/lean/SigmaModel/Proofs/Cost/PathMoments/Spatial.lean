module

public import SigmaModel.Proofs.Cost.PathMoments.Recurrence
public import SigmaModel.Defs.Cost.Path

/-!
# Normalized spatial powers and their integrals (L5068–L5072)
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostPathMoments

variable {Ω ι : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The expectation of the normalized spatial power. -/
@[expose] noncomputable def spatialPower (μ : Measure Ω) (p : ℝ) (Q : Finset ι)
    (f : ι → Ω → ℝ) : ℝ :=
  (Q.card : ℝ)⁻¹ * ∑ x ∈ Q, ∫ ω, f x ω ^ p ∂μ

theorem spatialPower_eq_moment {p : ℝ} (hp : 0 < p) {Q : Finset ι} (hQ : Q.Nonempty)
    (f : ι → Ω → ℝ) (hf : ∀ x ∈ Q, Continuous (f x))
    (hf₀ : ∀ x ∈ Q, ∀ ω, 0 ≤ f x ω) :
    costSpatialMoment μ p Q f = ENNReal.ofReal (spatialPower μ p Q f) ^ p⁻¹ := by
  have hnon (x : ι) (hx : x ∈ Q) : 0 ≤ ∫ ω, f x ω ^ p ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (hf₀ x hx ω) _
  have hpow (x : ι) (hx : x ∈ Q) : Continuous (fun ω => f x ω ^ p) :=
    (hf x hx).rpow_const fun _ => Or.inr hp.le
  have he (x : ι) (hx : x ∈ Q) : (∫⁻ ω, ENNReal.ofReal (|f x ω| ^ p) ∂μ) =
      ENNReal.ofReal (∫ ω, f x ω ^ p ∂μ) := by
    simp_rw [abs_of_nonneg (hf₀ x hx _)]
    exact (ofReal_integral_eq_lintegral_ofReal
      ((hpow x hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (hf₀ x hx ω) _)).symm
  unfold costSpatialMoment spatialPower
  rw [Finset.sum_congr rfl he, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg hnon, ENNReal.ofReal_inv_of_pos (by
      exact_mod_cast hQ.card_pos)]
  simp

theorem spatialPower_le_one {p : ℝ} (hp : 0 ≤ p) {Q : Finset ι} (hQ : Q.Nonempty)
    (f : ι → Ω → ℝ) (hf : ∀ x ∈ Q, Continuous (f x))
    (hf₀ : ∀ x ∈ Q, ∀ ω, 0 ≤ f x ω) (hf₁ : ∀ x ∈ Q, ∀ ω, f x ω ≤ 1) :
    spatialPower μ p Q f ≤ 1 := by
  unfold spatialPower
  have hcard : 0 < (Q.card : ℝ) := by exact_mod_cast hQ.card_pos
  have hle (x : ι) (hx : x ∈ Q) : (∫ ω, f x ω ^ p ∂μ) ≤ 1 := by
    calc
      _ ≤ ∫ _ω : Ω, (1 : ℝ) ∂μ := by
        apply integral_mono
          (((hf x hx).rpow_const fun _ => Or.inr hp).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) (integrable_const 1)
        intro ω
        change f x ω ^ p ≤ 1
        simpa using Real.rpow_le_rpow (hf₀ x hx ω) (hf₁ x hx ω) hp
      _ = 1 := by simp
  calc
    _ ≤ (Q.card : ℝ)⁻¹ * ∑ _x ∈ Q, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hle) (by positivity)
    _ = 1 := by simp [hcard.ne']

/-- Integrate the pointwise spatial recurrence using the higher error moment on
each parent. -/
theorem spatialPower_step {p b C : ℝ} (hp : 0 < p) (hb : 1 ≤ b) (hC : 0 ≤ C)
    {Q : Finset ι} (hQ : Q.Nonempty) (f g d : ι → Ω → ℝ)
    (hf : ∀ x ∈ Q, Continuous (f x)) (hg : ∀ x ∈ Q, Continuous (g x))
    (hd : ∀ x ∈ Q, Continuous (d x))
    (hf₀ : ∀ x ∈ Q, ∀ ω, 0 ≤ f x ω)
    (hf₁ : ∀ x ∈ Q, ∀ ω, f x ω ≤ Real.sqrt b)
    (hd₀ : ∀ x ∈ Q, ∀ ω, 0 ≤ d x ω)
    (hdm : ∀ x ∈ Q, eLpNorm (d x) (ENNReal.ofReal (3 * p + 3)) μ ≤
      ENNReal.ofReal (C * b ^ (-(2 / 3 : ℝ))))
    (hstep : ∀ ω, (Q.card : ℝ)⁻¹ * ∑ x ∈ Q, g x ω ^ p ≤
      (Q.card : ℝ)⁻¹ * ∑ x ∈ Q, f x ω ^ p * (1 + d x ω)) :
    spatialPower μ p Q g ≤ (1 + b ^ (-(1 / 2 : ℝ))) * spatialPower μ p Q f +
      C ^ (3 * p + 3) * b⁻¹ := by
  have hcard : 0 < (Q.card : ℝ) := by exact_mod_cast hQ.card_pos
  have hfi (x : ι) (hx : x ∈ Q) : Continuous (fun ω => f x ω ^ p) :=
    (hf x hx).rpow_const fun _ => Or.inr hp.le
  have hgi (x : ι) (hx : x ∈ Q) : Continuous (fun ω => g x ω ^ p) :=
    (hg x hx).rpow_const fun _ => Or.inr hp.le
  have hdi (x : ι) (hx : x ∈ Q) : Continuous (fun ω => f x ω ^ p * (1 + d x ω)) :=
    (hfi x hx).mul (continuous_const.add (hd x hx))
  have hint₁ := fun x hx =>
    (hgi x hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ := μ)
  have hint₂ := fun x hx =>
    (hdi x hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ := μ)
  have hsum : (∑ x ∈ Q, ∫ ω, g x ω ^ p ∂μ) ≤
      ∑ x ∈ Q, ∫ ω, f x ω ^ p * (1 + d x ω) ∂μ := by
    rw [← integral_finsetSum Q hint₁, ← integral_finsetSum Q hint₂]
    apply integral_mono (integrable_finsetSum Q hint₁) (integrable_finsetSum Q hint₂)
    intro ω
    exact (mul_le_mul_iff_of_pos_left (inv_pos.mpr hcard)).mp (hstep ω)
  have herr (x : ι) (hx : x ∈ Q) : (∫ ω, f x ω ^ p * (1 + d x ω) ∂μ) ≤
      (1 + b ^ (-(1 / 2 : ℝ))) * (∫ ω, f x ω ^ p ∂μ) + C ^ (3 * p + 3) * b⁻¹ := by
    apply integrated_error hp.le hb hC (hfi x hx) (hd x hx)
      (fun ω => Real.rpow_nonneg (hf₀ x hx ω) _) _ (hd₀ x hx) (hdm x hx)
    intro ω
    rw [show p / 2 = 1 / 2 * p by ring, Real.rpow_mul (by linarith : 0 ≤ b),
      ← Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (hf₀ x hx ω) (hf₁ x hx ω) hp.le
  unfold spatialPower
  refine (mul_le_mul_of_nonneg_left (hsum.trans (Finset.sum_le_sum herr))
    (by positivity)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_add]
  field_simp

end SigmaModel.CostPathMoments

