module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! A probability kernel contracts the (L^2) norms of its marginals. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.Lift

private theorem enormIntegralSqLe {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (hmass : μ Set.univ ≤ 1) (F : X → ℂ) (hF : AEMeasurable F μ) :
    ‖∫ x, F x ∂μ‖ₑ ^ 2 ≤ ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ := by
  have hh : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have he := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hh hF.enorm
    ((measurable_const : Measurable (fun _ : X => (1 : ℝ≥0∞))).aemeasurable)
  simp only [Pi.mul_def, mul_one, lintegral_const, ENNReal.rpow_ofNat, one_pow, one_mul] at he
  have hpow : (μ Set.univ) ^ (1 / 2 : ℝ) ≤ 1 := by
    simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow hmass (by norm_num : 0 ≤ (1 / 2 : ℝ))
  have hnorm := (enorm_integral_le_lintegral_enorm F).trans (he.trans (mul_le_of_le_one_right' hpow))
  calc
    _ ≤ ((∫⁻ x, ‖F x‖ₑ ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) :=
      pow_le_pow_left' hnorm 2
    _ = _ := by
      rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
      norm_num


variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} {κ : X → Measure Y}

private theorem normToLpSq {α : Type*} [MeasurableSpace α] {m : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 m) :
    ‖hf.toLp f‖ ^ 2 = (∫⁻ y, ‖f y‖ₑ ^ 2 ∂m).toReal := by
  rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  rw [← ENNReal.toReal_pow, ← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
  norm_num

/-- The conditional expectation lies in (L^2) and its norm is at most the input norm. -/
public theorem kernelContraction (hκ : Measurable κ) (hm : μ.bind κ = ν)
    (hp : ∀ x, IsProbabilityMeasure (κ x))
    (hdom : ∀ x, ∃ K : ℝ≥0∞, K < ∞ ∧ κ x ≤ K • ν)
    {f : Y → ℂ} (hf : MemLp f 2 ν) :
    ∃ hg : MemLp (fun x => ∫ y, f y ∂κ x) 2 μ,
      ‖hg.toLp (fun x => ∫ y, f y ∂κ x)‖ ≤ ‖hf.toLp f‖ := by
  let K : Kernel X Y := ⟨κ, hκ⟩
  have hfκ (x : X) : MemLp f 2 (κ x) := by
    obtain ⟨C, hC, hle⟩ := hdom x
    exact (hf.smul_measure hC.ne).mono_measure hle
  have hs : AEStronglyMeasurable f (μ.bind κ) := hm.symm ▸ hf.aestronglyMeasurable
  have hg : AEStronglyMeasurable (fun x => ∫ y, f y ∂κ x) μ := by
    refine ⟨fun x => ∫ y, hs.mk f y ∂K x, hs.stronglyMeasurable_mk.integral_kernel, ?_⟩
    filter_upwards [Measure.ae_ae_of_ae_bind hκ.aemeasurable hs.ae_eq_mk] with x hx
    exact integral_congr_ae hx
  have hfinite : (∫⁻ y, ‖f y‖ₑ ^ 2 ∂ν) < ∞ := by
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ∞) hf.eLpNorm_lt_top
  have hsq : (∫⁻ x, ‖∫ y, f y ∂κ x‖ₑ ^ 2 ∂μ) ≤ ∫⁻ y, ‖f y‖ₑ ^ 2 ∂ν := by
    rw [← hm, Measure.lintegral_bind hκ.aemeasurable (hs.aemeasurable.enorm.pow_const (2 : ℕ))]
    exact lintegral_mono fun x => by
      have := hp x
      exact enormIntegralSqLe (κ x) (by simp) f (hfκ x).aestronglyMeasurable.aemeasurable
  have hout : MemLp (fun x => ∫ y, f y ∂κ x) 2 μ := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hg]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (hsq.trans_lt hfinite).ne
  refine ⟨hout, le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (norm_nonneg _) ?_⟩
  rw [normToLpSq hout, normToLpSq hf]
  exact ENNReal.toReal_mono hfinite.ne hsq

omit [MeasurableSpace X] in
private theorem kernelIntegrable (hp : ∀ x, IsProbabilityMeasure (κ x))
    (hdom : ∀ x, ∃ K : ℝ≥0∞, K < ∞ ∧ κ x ≤ K • ν)
    {f : Y → ℂ} (hf : MemLp f 2 ν) (x : X) : Integrable f (κ x) := by
  obtain ⟨C, hC, hle⟩ := hdom x
  have := hp x
  exact ((hf.smul_measure hC.ne).mono_measure hle).integrable (by norm_num)

/-- A forward kernel preserves convergence of representatives in the (L^2) norms. -/
public theorem kernelTendsto (hκ : Measurable κ) (hm : μ.bind κ = ν)
    (hp : ∀ x, IsProbabilityMeasure (κ x))
    (hdom : ∀ x, ∃ K : ℝ≥0∞, K < ∞ ∧ κ x ≤ K • ν)
    {f : ℕ → Y → ℂ} {g : Y → ℂ} (hf : ∀ n, MemLp (f n) 2 ν) (hg : MemLp g 2 ν)
    (hf' : ∀ n, MemLp (fun x => ∫ y, f n y ∂κ x) 2 μ)
    (hg' : MemLp (fun x => ∫ y, g y ∂κ x) 2 μ)
    (ht : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g))) :
    Tendsto (fun n => (hf' n).toLp (fun x => ∫ y, f n y ∂κ x)) atTop
      (𝓝 (hg'.toLp (fun x => ∫ y, g y ∂κ x))) := by
  rw [tendsto_iff_dist_tendsto_zero] at ht ⊢
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ht
  obtain ⟨hsub, hle⟩ := kernelContraction hκ hm hp hdom ((hf n).sub hg)
  have he : (fun x => ∫ y, (f n - g) y ∂κ x) =
      (fun x => ∫ y, f n y ∂κ x) - (fun x => ∫ y, g y ∂κ x) := by
    funext x
    exact integral_sub (kernelIntegrable hp hdom (hf n) x) (kernelIntegrable hp hdom hg x)
  simp only [dist_eq_norm, ← MemLp.toLp_sub]
  simpa only [he] using hle

end Phi44.Proofs.Lift
