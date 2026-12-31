module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Passing bounded scalar multipliers through the compact-test approximation. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem hsWb_bounded_mul_limit {a : ℕ → Ω → ℝ} {a₀ : Ω → ℝ}
    (ham : ∀ n, AEStronglyMeasurable (a n) μ) (ha : ∀ n y, |a n y| ≤ 1)
    (hat : ∀ᵐ y ∂μ, Tendsto (fun n => a n y) atTop (𝓝 (a₀ y)))
    {q : ℕ → Ω → ℝ} {q₀ : Ω → ℝ}
    (hqi : ∀ n, Integrable (q n) μ) (hq₀ : Integrable q₀ μ)
    (hqt : Tendsto (fun n => eLpNorm (q n - q₀) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, a n y * q n y ∂μ) atTop (𝓝 (∫ y, a₀ y * q₀ y ∂μ)) := by
  have hI : Tendsto (fun n => ∫ y, a n y * q₀ y ∂μ) atTop
      (𝓝 (∫ y, a₀ y * q₀ y ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => |q₀ y|)
      (fun n => (ham n).mul hq₀.aestronglyMeasurable) hq₀.abs
      (fun n => ae_of_all _ fun y => ?_) (hat.mono fun y hy => hy.mul_const _)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (ha n y)
  let d (n : ℕ) (y : Ω) := a n y * (q n y - q₀ y)
  have hdi (n) : Integrable (d n) μ :=
    ((hqi n).sub hq₀).bdd_mul (ham n) (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using ha n y)
  have hdt : Tendsto (fun n => eLpNorm (d n) 1 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hqt (fun _ => bot_le) fun n => ?_
    apply eLpNorm_mono (hdi n).aestronglyMeasurable
    intro y
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show d n y = a n y * (q n y - q₀ y) from rfl, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (ha n y)
  have hD : Tendsto (fun n => ∫ y, d n y ∂μ) atTop (𝓝 0) := by
    have hh := tendsto_integral_of_L1' (μ := μ) (l := atTop) (0 : Ω → ℝ)
      (Eventually.of_forall hdi) (by simpa only [sub_zero] using hdt)
    simpa only [Pi.zero_def, integral_zero] using hh
  have ht := hI.add hD
  rw [add_zero] at ht
  refine ht.congr (fun n => ?_)
  rw [← integral_add (hq₀.bdd_mul (ham n)
    (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using ha n y)) (hdi n)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp [d]
  ring

/-- Bounded continuous scalar tests of an L²-convergent sequence can be paired
against a second sequence converging in L¹. -/
public theorem hsWb_pass_radial {r : ℕ → Ω → ℝ} {r₀ : Ω → ℝ}
    (hrm : ∀ n, AEStronglyMeasurable (r n) μ)
    (hr : Tendsto (fun n => eLpNorm (r n - r₀) 2 μ) atTop (𝓝 0))
    {q : ℕ → Ω → ℝ} {q₀ : Ω → ℝ}
    (hqi : ∀ n, Integrable (q n) μ) (hq₀ : Integrable q₀ μ)
    (hqt : Tendsto (fun n => eLpNorm (q n - q₀) 1 μ) atTop (𝓝 0))
    {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hb : ∀ n y, |χ (r n y)| ≤ 1)
    (h : ∀ n, (∫ y, χ (r n y) * q n y ∂μ) ≤ 0) :
    (∫ y, χ (r₀ y) * q₀ y ∂μ) ≤ 0 := by
  have hμ : TendstoInMeasure μ r atTop r₀ :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hr
  obtain ⟨sub, hsub, hsubae⟩ := hμ.exists_seq_tendsto_ae
  have hlim := hsWb_bounded_mul_limit
    (a := fun n y => χ (r (sub n) y)) (a₀ := fun y => χ (r₀ y))
    (fun n => hχ.comp_aestronglyMeasurable (hrm _)) (fun n => hb (sub n))
    (hsubae.mono fun _ hy => hχ.continuousAt.tendsto.comp hy)
    (fun n => hqi (sub n)) hq₀ (hqt.comp hsub.tendsto_atTop)
  exact le_of_tendsto hlim (Eventually.of_forall fun n => h (sub n))

/-- Testing against the strict superlevel of the first function gives
comparison of the integrals of positive parts at that level. -/
public theorem hsWb_hinge_of_superlevel {r s : Ω → ℝ}
    [IsFiniteMeasure μ] (hr : Integrable r μ) (hs : Integrable s μ) (t : ℝ)
    (h : (∫ y, (if t < r y then 1 else 0) * (r y - s y) ∂μ) ≤ 0) :
    (∫ y, max (r y - t) 0 ∂μ) ≤ ∫ y, max (s y - t) 0 ∂μ := by
  let R (y : Ω) := max (r y - t) 0
  let S (y : Ω) := max (s y - t) 0
  let A (y : Ω) := (if t < r y then (1 : ℝ) else 0) * (r y - s y)
  have hRi : Integrable R μ := (hr.sub (integrable_const t)).sup (integrable_const 0)
  have hSi : Integrable S μ := (hs.sub (integrable_const t)).sup (integrable_const 0)
  have hm : AEStronglyMeasurable (fun y => if t < r y then (1 : ℝ) else 0) μ := by
    have he : (fun y => if t < r y then (1 : ℝ) else 0) =
        {y | t < r y}.indicator (fun _ => 1) := by rfl
    rw [he]
    exact aestronglyMeasurable_const.indicator₀ (hr.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi)
  have hAi : Integrable A μ := (hr.sub hs).bdd_mul (c := 1) hm (ae_of_all _ fun y => by
    split <;> simp)
  have hp (y : Ω) : R y ≤ S y + A y := by
    by_cases hy : t < r y
    · simp only [R, S, A, ite_eq_left hy, one_mul, max_eq_left (sub_nonneg.mpr hy.le)]
      linarith only [le_max_left (s y - t) 0]
    · simp only [R, S, A, ite_eq_right hy, zero_mul, add_zero, max_eq_right (sub_nonpos.mpr (le_of_not_gt hy))]
      exact le_max_right _ _
  calc
    _ ≤ ∫ y, (S y + A y) ∂μ := integral_mono hRi (hSi.add hAi) hp
    _ ≤ _ := by
      rw [integral_add hSi hAi]
      exact add_le_of_nonpos_right h

end Phi44.Proofs
