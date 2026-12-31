module

public import SigmaModel.Proofs.Mob.ProjectionGram.Moments
public import SigmaModel.Proofs.Cost.PathLength.Moments

/-! Normalized counting averages and the integrated step in L5324–L5327. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobProjectionGramAux

noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]

/-- Uniform finite average. -/
@[expose] def avg (f : ι → ℝ) : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i

theorem avg_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem avg_const (a : ℝ) : avg (ι := ι) (fun _ => a) = a := by
  simp [avg, Fintype.card_ne_zero, nsmul_eq_mul]

omit [Nonempty ι] in
theorem avg_add (f g : ι → ℝ) : avg (fun i => f i + g i) = avg f + avg g := by
  rw [avg, Finset.sum_add_distrib, mul_add]; rfl

omit [Nonempty ι] in
theorem avg_sub (f g : ι → ℝ) : avg (fun i => f i - g i) = avg f - avg g := by
  rw [avg, Finset.sum_sub_distrib, mul_sub]; rfl

omit [Nonempty ι] in
theorem avg_mul (a : ℝ) (f : ι → ℝ) : avg (fun i => a * f i) = a * avg f := by
  unfold avg
  rw [← Finset.mul_sum, mul_left_comm]

omit [Nonempty ι] [Nonempty κ] in
theorem avg_prod (f : ι × κ → ℝ) : avg f = avg (fun i => avg (fun k => f (i,k))) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_inv, ← Finset.mul_sum,
    mul_assoc]

omit [IsProbabilityMeasure μ] [Nonempty ι] in
theorem avg_integral (f : ι → Ω → ℝ) (hf : ∀ i, Integrable (f i) μ) :
    avg (fun i => ∫ q, f i q ∂μ) = ∫ q, avg (fun i => f i q) ∂μ := by
  unfold avg
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hf i)]

omit [IsProbabilityMeasure μ] [Nonempty ι] in
theorem integrable_avg (f : ι → Ω → ℝ) (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun q => avg (fun i => f i q)) μ :=
  (integrable_finsetSum _ fun i _ => hf i).const_mul _

/-- The real spatial power of a nonnegative bounded measurable family. -/
@[expose] def meanPower (μ : Measure Ω) (p : ℝ) (f : ι → Ω → ℝ) : ℝ :=
  avg (fun i => ∫ q, f i q ^ p ∂μ)

omit [IsProbabilityMeasure μ] in
theorem meanPower_nonneg {p : ℝ} (f : ι → Ω → ℝ) (hf : ∀ i q, 0 ≤ f i q) :
    0 ≤ meanPower μ p f := by
  rw [← avg_const (ι := ι) 0]
  exact avg_mono fun i => integral_nonneg fun q => Real.rpow_nonneg (hf i q) _

theorem meanPower_le_one {p : ℝ} (hp : 0 ≤ p) (f : ι → Ω → ℝ)
    (hf : ∀ i, Measurable (f i)) (hf₀ : ∀ i q, 0 ≤ f i q) (hf₁ : ∀ i q, f i q ≤ 1) :
    meanPower μ p f ≤ 1 := by
  rw [← avg_const (ι := ι) 1]
  apply avg_mono
  intro i
  have hh := integral_mono (integrable_rpow (μ := μ) (hf i) (hf₀ i) (hf₁ i) hp)
    (integrable_const (1 : ℝ)) (fun q => by
      simpa using Real.rpow_le_rpow (hf₀ i q) (hf₁ i q) hp)
  simpa using hh

omit [IsProbabilityMeasure μ] in
theorem meanPower_eq_moment {p : ℝ} (f : ι → Ω → ℝ)
    (hf₀ : ∀ i q, 0 ≤ f i q) (hf : ∀ i, Integrable (fun q => f i q ^ p) μ) :
    costSpatialMoment μ p Finset.univ f = ENNReal.ofReal (meanPower μ p f) ^ p⁻¹ := by
  unfold costSpatialMoment meanPower avg
  congr 1
  have h (i : ι) : (∫⁻ q, ENNReal.ofReal (|f i q| ^ p) ∂μ) =
      ENNReal.ofReal (∫ q, f i q ^ p ∂μ) := by
    simp_rw [abs_of_nonneg (hf₀ i _)]
    exact (ofReal_integral_eq_lintegral_ofReal (hf i)
      (ae_of_all _ fun q => Real.rpow_nonneg (hf₀ i q) _)).symm
  rw [Finset.sum_congr rfl (fun i _ => h i), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg fun q =>
      Real.rpow_nonneg (hf₀ i q) _), ENNReal.ofReal_inv_of_pos (by
      exact_mod_cast Fintype.card_pos (α := ι))]
  simp

omit [Nonempty κ] in
/-- Integrate the one-step relative moment comparison and truncate its defect. -/
theorem meanPower_step {p r b C D G : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (hb : 1 ≤ b) (hC : 0 ≤ C)
    (f d : ι → Ω → ℝ) (g : κ → Ω → ℝ)
    (hf : ∀ i, Measurable (f i)) (hd : ∀ i, Measurable (d i))
    (hg : ∀ i, Measurable (g i)) (hf₀ : ∀ i q, 0 ≤ f i q)
    (hf₁ : ∀ i q, f i q ^ p ≤ b ^ (r / 2)) (hd₀ : ∀ i q, 0 ≤ d i q)
    (hd₁ : ∀ i q, d i q ≤ D) (hg₀ : ∀ i q, 0 ≤ g i q) (hg₁ : ∀ i q, g i q ≤ G)
    (hdm : ∀ i, eLpNorm (d i) (ENNReal.ofReal (3 * r + 3)) μ ≤
      ENNReal.ofReal (C * b ^ (-(2 / 3 : ℝ))))
    (hstep : ∀ q, avg (fun i => g i q ^ p) ≤
      avg (fun i => f i q ^ p * (1 + d i q))) :
    meanPower μ p g ≤ (1 + b ^ (-(1 / 2 : ℝ))) * meanPower μ p f +
        C ^ (3 * r + 3) * b⁻¹ := by
  have hfi (i : ι) : Integrable (fun q => f i q ^ p) μ := by
    apply Integrable.of_bound ((hf i).pow_const p).aestronglyMeasurable (b ^ (r / 2))
    filter_upwards with q
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (hf₀ i q) _)] using hf₁ i q
  have hgi (i : κ) := integrable_rpow (μ := μ) (hg i) (hg₀ i) (hg₁ i) hp.le
  have hdi (i : ι) : Integrable (fun q => f i q ^ p * (1 + d i q)) μ := by
    apply Integrable.of_bound (((hf i).pow_const p).mul
      (measurable_const.add (hd i))).aestronglyMeasurable (b ^ (r / 2) * (1 + D))
    filter_upwards with q
    change ‖f i q ^ p * (1 + d i q)‖ ≤ _
    have h₀ : 0 ≤ f i q ^ p := Real.rpow_nonneg (hf₀ i q) _
    have hdq := hd₀ i q
    rw [Real.norm_of_nonneg (mul_nonneg h₀ (by linarith))]
    exact mul_le_mul (hf₁ i q) (by linarith [hd₁ i q]) (by linarith) (by positivity)
  have hinter := integral_mono (integrable_avg _ hgi) (integrable_avg _ hdi) hstep
  rw [← avg_integral _ hgi, ← avg_integral _ hdi] at hinter
  refine hinter.trans ?_
  have hbound (i : ι) := integrated_error (μ := μ) hr hb hC ((hf i).pow_const p)
    (hd i) (fun q => Real.rpow_nonneg (hf₀ i q) _) (hf₁ i) (hd₀ i) (hd₁ i) (hdm i)
  refine (avg_mono hbound).trans_eq ?_
  rw [avg_add, avg_mul, avg_const]
  rfl

end

end SigmaModel.MobProjectionGramAux

