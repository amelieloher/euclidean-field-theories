module

public import KPZ.Defs.Plane
import KPZ.Proofs.Sec06.Contraction.Heat
import KPZ.Proofs.Sec05.Gauss.Lattice
import KPZ.Proofs.Sec05.Free.Heat
import Mathlib.Analysis.Real.Pi.Bounds
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Weight.Lattice

/-! Uniform heat mixing after saturation (the proof of Lemma 6.5).
The unit-time density has a positive uniform lower bound. Subtracting that
constant in the cell convolution contracts the centered density at each step. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Contraction

private abbrev p (t : ℝ) := periodize (1 : ℝ≥0∞) (heatKernel t)
private abbrev μ : Measure Plane := volume.restrict (cell 1)

private theorem p_pos {t : ℝ} (ht : 0 < t) (x : Plane) : 0 < p t x :=
  freeHeat_periodized_pos (by simp) ht x

private theorem unit_prob : IsProbabilityMeasure μ := by
  constructor
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, ← ENNReal.ofReal_one,
    Foundations.Tools.volume_cell zero_lt_one]
  simp

private theorem p_mass {t : ℝ} (ht : 0 < t) (z : Plane) :
    Integrable (fun y => p t (y-z)) μ ∧ ∫ y, p t (y-z) ∂μ = 1 := by
  have hm : Measurable (fun y : Plane => p t (y-z)) :=
    (periodicHeat_measurable 1 t).comp (measurable_id.sub_const z)
  have he := periodicHeat_mass (by simp : (0 : ℝ≥0∞) < 1) (by simp) ht z
  change (∫⁻ y, ENNReal.ofReal (p t (y-z)) ∂μ) = 1 at he
  have hi := integrable_toReal_of_lintegral_ne_top (μ := μ) hm.ennreal_ofReal.aemeasurable
    (by rw [he]; exact ENNReal.one_ne_top)
  simp_rw [ENNReal.toReal_ofReal (p_pos ht _).le] at hi
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (p_pos ht (y-z)).le)
    hm.aestronglyMeasurable, he, ENNReal.toReal_one]

private theorem p_comp {r t : ℝ} (hr : 0 < r) (ht : r < t) (z : Plane) :
    Integrable (fun y => p (t-r) (y-z) * p r y) μ ∧
      ∫ y, p (t-r) (y-z) * p r y ∂μ = p t z := by
  have hm : Measurable (fun y => p (t-r) (y-z) * p r y) :=
    ((periodicHeat_measurable 1 (t-r)).comp (measurable_id.sub_const z)).mul
      (periodicHeat_measurable 1 r)
  have hnn (y : Plane) : 0 ≤ p (t-r) (y-z) * p r y :=
    mul_nonneg (p_pos (sub_pos.mpr ht) _).le (p_pos hr _).le
  have he : (∫⁻ y, ENNReal.ofReal (p (t-r) (y-z) * p r y) ∂μ) = ENNReal.ofReal (p t z) := by
    simp_rw [fun y => ENNReal.ofReal_mul (p_pos (sub_pos.mpr ht) (y-z)).le
      (q := p r y)]
    exact periodicHeat_cell_comp (by simp : (0 : ℝ≥0∞) < 1) (by simp) hr ht z
  have hi := integrable_toReal_of_lintegral_ne_top (μ := μ) hm.ennreal_ofReal.aemeasurable
    (by rw [he]; exact ENNReal.ofReal_ne_top)
  simp_rw [fun y => ENNReal.toReal_ofReal (hnn y)] at hi
  exact ⟨hi, by rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hm.aestronglyMeasurable,
    he, ENNReal.toReal_ofReal (p_pos (hr.trans ht) _).le]⟩

private def m : ℝ := (4 * Real.pi)⁻¹ * Real.exp (-(1/2))

private theorem m_pos : 0 < m := by unfold m; positivity

private theorem m_lt_one : m < 1 := by
  have hp := Real.pi_gt_three
  have he : Real.exp (-(1/2) : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  unfold m
  rw [inv_mul_eq_div, div_lt_iff₀ (by positivity)]
  linarith only [hp, he]

private theorem p_lower_base {u : ℝ} (h₁ : 1 ≤ u) (h₂ : u ≤ 2) (z : Plane) : m ≤ p u z := by
  have hu : 0 < u := zero_lt_one.trans_le h₁
  let β : lattice (1 : ℝ≥0∞) :=
    ⟨z - torusRep 1 z, by
      simpa only [neg_sub] using WeightAux.neg_mem_lattice (WeightAux.torusRep_sub_mem 1 z)⟩
  have hrepr : ‖torusRep 1 z‖ ≤ 1 := by
    simpa only [ENNReal.toReal_one] using
      Foundations.Tools.norm_torusRep_le (by simp : (0 : ℝ≥0∞) < 1) (by simp) z
  have hnorm : ‖z - (β : Plane)‖ ≤ 1 := by
    change ‖z - (z - torusRep 1 z)‖ ≤ 1
    rwa [sub_sub_cancel]
  have hs : Summable (fun β : lattice (1 : ℝ≥0∞) => heatKernel u (z - β)) :=
    freeHeat_summable (by simp) hu z
  refine le_trans ?_ (hs.le_tsum β fun i _ => resolvent_heatKernel_nonneg hu.le _)
  unfold m heatKernel
  apply mul_le_mul
  · apply inv_anti₀ (by positivity)
    have h := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2 * Real.pi by positivity)
    linarith only [h]
  · apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [h₁, pow_le_pow_left₀ (norm_nonneg _) hnorm 2]
  · positivity
  · positivity

private theorem p_upper_base :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Set.Icc (1 : ℝ) 2, ∀ z, p u z ≤ B := by
  obtain ⟨B,hB,h⟩ := gauss_periodized_heat_bound (s := 8) (by norm_num)
  refine ⟨8*B, by positivity, ?_⟩
  intro u hu z
  have hpos : 0 < u := zero_lt_one.trans_le hu.1
  have hpt (y : Plane) : heatKernel u y ≤ 2 * heatKernel 2 y := by
    unfold heatKernel
    have hc : (2 * Real.pi * u)⁻¹ ≤ 2 * (2 * Real.pi * 2)⁻¹ := by
      calc
        _ ≤ (2 * Real.pi * 1)⁻¹ :=
          inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hu.1 (by positivity))
        _ = _ := by ring
    have he : Real.exp (-‖y‖^2 / (2*u)) ≤ Real.exp (-‖y‖^2 / (2*2)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hu.2])
    calc
      _ ≤ (2 * (2 * Real.pi * 2)⁻¹) * Real.exp (-‖y‖^2 / (2*2)) :=
        mul_le_mul hc he (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have hup : p u z ≤ 2 * p 2 z := by
    change (∑' β : lattice (1 : ℝ≥0∞), heatKernel u (z-β)) ≤
      2 * ∑' β : lattice (1 : ℝ≥0∞), heatKernel 2 (z-β)
    rw [← tsum_mul_left]
    exact (freeHeat_summable (by simp) hpos _).tsum_le_tsum (fun β => hpt _)
      ((freeHeat_summable (by simp) (by norm_num : (0 : ℝ) < 2) _).mul_left 2)
  have hz : (1/2 : ℝ) • (2 : ℝ) • z = z := by rw [smul_smul]; norm_num
  have hp := periodized_heat_rescale (1 : ℝ≥0∞)
    (a := 1/2) (t := 2) (by norm_num) (by norm_num) ((2 : ℝ) • z)
  rw [hz] at hp
  have hp' : p 2 z = 4 * periodize 2 (heatKernel 8) ((2 : ℝ) • z) := by
    norm_num [ENNReal.div_eq_inv_mul, ENNReal.ofReal_div_of_pos] at hp
    exact hp
  calc
    _ ≤ 2 * p 2 z := hup
    _ ≤ 8*B := by rw [hp']; linarith only [(h 2 le_rfl ((2 : ℝ) • z)).2]

private theorem p_step {s d : ℝ} (hs : 0 < s)
    (hb : ∀ x, |p s x - 1| ≤ d) (z : Plane) :
    m ≤ p (s+1) z ∧ |p (s+1) z - 1| ≤ (1-m)*d := by
  let : IsProbabilityMeasure μ := unit_prob
  have h1 := p_mass (t := 1) one_pos z
  have h2 := p_mass hs (0 : Plane)
  simp only [sub_zero] at h2
  have hcomp := p_comp hs (lt_add_of_pos_right _ one_pos) z
  rw [add_sub_cancel_left] at hcomp
  let A := fun y : Plane => p 1 (y-z) - m
  let B := fun y : Plane => p s y - 1
  have hA (y : Plane) : 0 ≤ A y :=
    sub_nonneg.mpr (p_lower_base le_rfl (by norm_num) _)
  have hAi : Integrable A μ := h1.1.sub (integrable_const _)
  have hAm : ∫ y, A y ∂μ = 1-m := by
    dsimp only [A]
    rw [integral_sub h1.1 (integrable_const _), h1.2, integral_const, probReal_univ, one_smul]
  have he (y : Plane) : A y * B y =
      (p 1 (y-z) * p s y - m * p s y) - A y := by
    dsimp only [A, B]
    ring
  have hAB : Integrable (fun y => A y * B y) μ :=
    ((hcomp.1.sub (h2.1.const_mul m)).sub hAi).congr (ae_of_all _ fun y => (he y).symm)
  have hABint : ∫ y, A y * B y ∂μ = p (s+1) z - 1 := by
    simp_rw [he]
    rw [integral_sub (by exact hcomp.1.sub (h2.1.const_mul m)) hAi,
      integral_sub hcomp.1 (h2.1.const_mul m), hcomp.2,
      integral_const_mul, h2.2, hAm]
    ring
  constructor
  · have hh : (∫ y, m * p s y ∂μ) ≤ ∫ y, p 1 (y-z) * p s y ∂μ :=
      integral_mono (h2.1.const_mul m) hcomp.1 (fun y =>
        mul_le_mul_of_nonneg_right (p_lower_base le_rfl (by norm_num) _) (p_pos hs _).le)
    rwa [integral_const_mul, h2.2, mul_one, hcomp.2] at hh
  · rw [← hABint, ← Real.norm_eq_abs]
    refine norm_integral_le_integral_norm _ |>.trans ?_
    have hbound (y : Plane) : ‖A y * B y‖ ≤ d * A y := by
      rw [norm_mul, Real.norm_of_nonneg (hA y), mul_comm d]
      exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).trans_le (hb y)) (hA y)
    calc
      _ ≤ ∫ y, d * A y ∂μ := integral_mono hAB.norm (hAi.const_mul d) hbound
      _ = _ := by rw [integral_const_mul, hAm, mul_comm]

public theorem unit_heat_mixing :
    ∃ q D a : ℝ, 0 < q ∧ q < 1 ∧ 0 < D ∧ 0 < a ∧
      ∀ u ∈ Set.Icc (1 : ℝ) 2, ∀ k : ℕ, ∀ z : Plane,
        a ≤ periodize 1 (heatKernel (u+k)) z ∧
        |periodize 1 (heatKernel (u+k)) z - 1| ≤ D*q^k := by
  obtain ⟨B,hB,hup⟩ := p_upper_base
  refine ⟨1-m, B+1, m, sub_pos.mpr m_lt_one, sub_lt_self _ m_pos, by linarith, m_pos, ?_⟩
  intro u hu k
  induction k with
  | zero =>
    intro z
    simp only [Nat.cast_zero, add_zero, pow_zero, mul_one]
    exact ⟨p_lower_base hu.1 hu.2 _, abs_le.mpr ⟨by linarith only [hB,
      (p_pos (zero_lt_one.trans_le hu.1) z).le], by linarith only [hup u hu z]⟩⟩
  | succ k ih =>
    intro z
    have hs : 0 < u + (k : ℝ) := add_pos_of_pos_of_nonneg
      (zero_lt_one.trans_le hu.1) (Nat.cast_nonneg _)
    have h := p_step hs (fun x => (ih x).2) z
    rw [Nat.cast_succ, ← add_assoc, pow_succ]
    exact ⟨h.1, h.2.trans_eq (by ring)⟩

end KPZ.Contraction
