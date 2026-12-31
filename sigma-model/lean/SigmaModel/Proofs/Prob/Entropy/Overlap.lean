module

public import SigmaModel.Statements.Prob.Entropy
public import SigmaModel.Proofs.Prob.Entropy.Density
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Entropy and overlap (P2:L5937–5939)
Exponential Jensen for affinity and Cauchy–Schwarz for common mass.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.ProbEntropy

variable {Y : Type*} [MeasurableSpace Y]

private theorem scalar_affinity {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p * Real.exp ((Real.log q - Real.log p) / 2) = Real.sqrt (p * q) := by
  have h : (Real.log q - Real.log p) / 2 = Real.log (Real.sqrt (p * q) / p) := by
    rw [Real.log_div (Real.sqrt_pos.2 (mul_pos hp hq)).ne' hp.ne',
      Real.log_sqrt (mul_nonneg hp.le hq.le), Real.log_mul hp.ne' hq.ne']
    ring
  rw [h, Real.exp_log (div_pos (Real.sqrt_pos.2 (mul_pos hp hq)) hp)]
  field_simp

private theorem affinity_lower (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (p q : Y → ℝ) {a b : ℝ} (ha : 0 < a) (hp : Measurable p) (hq : Measurable q)
    (hb : ∀ y, a ≤ p y ∧ p y ≤ b ∧ a ≤ q y ∧ q y ≤ b)
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ = ρ.withDensity fun y => ENNReal.ofReal (p y))
    (hkl : (klDiv μ ν).toReal =
      (∫ y, Real.log (p y) ∂μ) - (∫ y, Real.log (q y) ∂μ)) :
    Real.exp (-(klDiv μ ν).toReal) ≤ (∫ y, Real.sqrt (p y * q y) ∂ρ)^2 := by
  let f : Y → ℝ := fun y => (Real.log (q y) - Real.log (p y)) / 2
  have hf : Measurable f := (hq.log.sub hp.log).div_const _
  have hip := integrable_log_between μ ha hp (fun y => ⟨(hb y).1, (hb y).2.1⟩)
  have hiq := integrable_log_between μ ha hq (fun y => (hb y).2.2)
  have hfi : Integrable f μ := (hiq.sub hip).div_const _
  have hexp := EntropyKL.integrable_exp_bounded μ hf
    (M := (Real.log b - Real.log a) / 2) (fun y => by
      have h1 := Real.log_le_log ha (hb y).1
      have h2 := Real.log_le_log (ha.trans_le (hb y).2.2.1) (hb y).2.2.2
      dsimp [f]
      linarith)
  have hJ := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hfi hexp
  have hfmean : (∫ y, f y ∂μ) = -(klDiv μ ν).toReal / 2 := by
    dsimp [f]
    rw [integral_div, integral_sub hiq hip, hkl]
    ring
  have hE : (∫ y, Real.exp (f y) ∂μ) = ∫ y, Real.sqrt (p y * q y) ∂ρ := by
    rw [hμ, integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have hp0 := ha.trans_le (hb y).1
    have hq0 := ha.trans_le (hb y).2.2.1
    simpa only [ENNReal.toReal_ofReal hp0.le, smul_eq_mul] using scalar_affinity hp0 hq0
  rw [hfmean, hE] at hJ
  have h := pow_le_pow_left₀ (Real.exp_pos _).le hJ 2
  rw [← Real.exp_nat_mul] at h
  convert h using 2
  ring

private theorem affinity_upper (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (p q : Y → ℝ) {b : ℝ} (hp : Measurable p) (hq : Measurable q)
    (hb : ∀ y, 0 ≤ p y ∧ p y ≤ b ∧ 0 ≤ q y ∧ q y ≤ b)
    (hp1 : (∫ y, p y ∂ρ) = 1) (hq1 : (∫ y, q y ∂ρ) = 1) :
    (∫ y, Real.sqrt (p y * q y) ∂ρ)^2 ≤ 2 * ∫ y, min (p y) (q y) ∂ρ := by
  let f : Y → ℝ := fun y => Real.sqrt (min (p y) (q y))
  let g : Y → ℝ := fun y => Real.sqrt (max (p y) (q y))
  have hf : Measurable f := (hp.min hq).sqrt
  have hg : Measurable g := (hp.max hq).sqrt
  have hfn : ∀ y, 0 ≤ f y := fun _ => Real.sqrt_nonneg _
  have hgn : ∀ y, 0 ≤ g y := fun _ => Real.sqrt_nonneg _
  have hfb : ∀ y, ‖f y‖ ≤ Real.sqrt b := fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hfn y)]
    exact Real.sqrt_le_sqrt ((min_le_left _ _).trans (hb y).2.1)
  have hgb : ∀ y, ‖g y‖ ≤ Real.sqrt b := fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hgn y)]
    exact Real.sqrt_le_sqrt (max_le (hb y).2.1 (hb y).2.2.2)
  have hfl : MemLp f (ENNReal.ofReal 2) ρ :=
    MemLp.of_bound hf.aestronglyMeasurable _ (Filter.Eventually.of_forall hfb)
  have hgl : MemLp g (ENNReal.ofReal 2) ρ :=
    MemLp.of_bound hg.aestronglyMeasurable _ (Filter.Eventually.of_forall hgb)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hfn) (Filter.Eventually.of_forall hgn) hfl hgl
  have hfg : ∀ y, f y * g y = Real.sqrt (p y * q y) := fun y => by
    dsimp [f, g]
    rw [← Real.sqrt_mul (le_min (hb y).1 (hb y).2.2.1), min_mul_max]
  have hf2 : ∀ y, f y ^ (2 : ℝ) = min (p y) (q y) := fun y => by
    dsimp [f]
    rw [Real.rpow_two, Real.sq_sqrt (le_min (hb y).1 (hb y).2.2.1)]
  have hg2 : ∀ y, g y ^ (2 : ℝ) = max (p y) (q y) := fun y => by
    dsimp [g]
    rw [Real.rpow_two, Real.sq_sqrt ((hb y).1.trans (le_max_left _ _))]
  simp_rw [hfg, hf2, hg2, ← Real.sqrt_eq_rpow] at h
  have hi : 0 ≤ ∫ y, min (p y) (q y) ∂ρ :=
    integral_nonneg fun y => le_min (hb y).1 (hb y).2.2.1
  have hj : 0 ≤ ∫ y, max (p y) (q y) ∂ρ :=
    integral_nonneg fun y => (hb y).1.trans (le_max_left (p y) (q y))
  have hn : 0 ≤ ∫ y, Real.sqrt (p y * q y) ∂ρ :=
    integral_nonneg fun y => Real.sqrt_nonneg (p y * q y)
  have hmax : (∫ y, max (p y) (q y) ∂ρ) ≤ 2 := by
    have hip := integrable_between ρ hp (fun y => ⟨(hb y).1, (hb y).2.1⟩)
    have hiq := integrable_between ρ hq (fun y => (hb y).2.2)
    have hik := integrable_between ρ (hp.max hq) (a := 0) (b := b)
      (fun y => ⟨(hb y).1.trans (le_max_left _ _), max_le (hb y).2.1 (hb y).2.2.2⟩)
    calc
      _ ≤ ∫ y, p y + q y ∂ρ :=
        integral_mono hik (hip.add hiq) fun y => max_le
          (le_add_of_nonneg_right (hb y).2.2.1) (le_add_of_nonneg_left (hb y).1)
      _ = 2 := by rw [integral_add hip hiq, hp1, hq1]; norm_num
  calc
    _ ≤ (Real.sqrt (∫ y, min (p y) (q y) ∂ρ) *
        Real.sqrt (∫ y, max (p y) (q y) ∂ρ)) ^ 2 := pow_le_pow_left₀ hn h 2
    _ = (∫ y, min (p y) (q y) ∂ρ) * (∫ y, max (p y) (q y) ∂ρ) := by
      rw [mul_pow, Real.sq_sqrt hi, Real.sq_sqrt hj]
    _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_left hmax hi

private theorem overlap : ProbEntropyOverlap.Stmt := by
  intro Y _ ρ _ p q a b ha hab hp hq hb hp1 hq1
  dsimp only
  let μ := ρ.withDensity fun y => ENNReal.ofReal (p y)
  let ν := ρ.withDensity fun y => ENNReal.ofReal (q y)
  have hip := integrable_between ρ hp (fun y => ⟨(hb y).1, (hb y).2.1⟩)
  have hiq := integrable_between ρ hq (fun y => (hb y).2.2)
  let : IsProbabilityMeasure μ :=
    density_probability ρ hip (fun y => ha.le.trans (hb y).1) hp1
  let : IsProbabilityMeasure ν :=
    density_probability ρ hiq (fun y => ha.le.trans (hb y).2.2.1) hq1
  obtain ⟨hfin, hkl⟩ := klDiv_positive_densities ρ p q ha hp hq hb μ ν rfl rfl
  exact ⟨hfin, affinity_lower ρ p q ha hp hq hb μ ν rfl hkl,
    affinity_upper ρ p q hp hq (fun y => ⟨ha.le.trans (hb y).1, (hb y).2.1,
      ha.le.trans (hb y).2.2.1, (hb y).2.2.2⟩) hp1 hq1⟩

end SigmaModel.ProbEntropy

namespace SigmaModel

theorem ProbEntropyOverlap.proof : ProbEntropyOverlap.Stmt := ProbEntropy.overlap

end SigmaModel
