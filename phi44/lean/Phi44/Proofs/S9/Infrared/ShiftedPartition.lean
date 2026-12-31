module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! # Finite shifted partitions and their maximizers -/

public section

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

namespace Phi44.Proofs.Infrared

variable {E X : Type*} [Fintype E] [MeasurableSpace X]

/-- The shifted partition relative to a finite spin measure, with shifts indexed by bonds. -/
@[expose] noncomputable def shiftedPartition (ν : Measure X) (D : X → E → ℝ)
    (J : ℝ) (h : E → ℝ) : ℝ :=
  ∫ v, Real.exp (-(J / 2) * ∑ e, (D v e - h e)^2) ∂ν

private theorem integrand_measurable {D : X → E → ℝ} (hD : Measurable D)
    (J : ℝ) (h : E → ℝ) :
    Measurable (fun v => Real.exp (-(J / 2) * ∑ e, (D v e - h e)^2)) := by
  have he (e : E) : Measurable (fun v => D v e) := (measurable_pi_apply e).comp hD
  fun_prop

omit [MeasurableSpace X] in
private theorem integrand_norm_le_one (D : X → E → ℝ) {J : ℝ} (hJ : 0 ≤ J)
    (h : E → ℝ) (v : X) :
    ‖Real.exp (-(J / 2) * ∑ e, (D v e - h e)^2)‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem shiftedPartition_pos (ν : Measure X) [IsFiniteMeasure ν] (hν : ν ≠ 0)
    (D : X → E → ℝ) (hD : Measurable D) {J : ℝ} (hJ : 0 ≤ J) (h : E → ℝ) :
    0 < shiftedPartition ν D J h := by
  unfold shiftedPartition
  let : NeZero ν := ⟨hν⟩
  exact integral_exp_pos ((integrable_const (1 : ℝ)).mono'
    (integrand_measurable hD J h).aestronglyMeasurable
    (Eventually.of_forall (integrand_norm_le_one D hJ h)))

theorem shiftedPartition_ofReal_eq (ν : Measure X) [IsFiniteMeasure ν]
    (D : X → E → ℝ) (hD : Measurable D) {J : ℝ} (hJ : 0 ≤ J) (h : E → ℝ) :
    ENNReal.ofReal (shiftedPartition ν D J h) =
      ∫⁻ v, ENNReal.ofReal (Real.exp (-(J / 2) * ∑ e, (D v e - h e)^2)) ∂ν := by
  exact ofReal_integral_eq_lintegral_ofReal
    ((integrable_const (1 : ℝ)).mono' (integrand_measurable hD J h).aestronglyMeasurable
      (Eventually.of_forall (integrand_norm_le_one D hJ h)))
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)

private theorem continuous_shiftedPartition (ν : Measure X) [IsFiniteMeasure ν]
    (D : X → E → ℝ) (hD : Measurable D) {J : ℝ} (hJ : 0 ≤ J) :
    Continuous (shiftedPartition ν D J) := by
  rw [continuous_iff_continuousAt]
  intro h
  unfold ContinuousAt shiftedPartition
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun k => (integrand_measurable hD J k).aestronglyMeasurable)
    (Eventually.of_forall fun k => Eventually.of_forall (integrand_norm_le_one D hJ k))
    (integrable_const _) (Eventually.of_forall fun v => ?_)
  exact (show Continuous (fun k : E → ℝ =>
    Real.exp (-(J / 2) * ∑ e, (D v e - k e)^2)) by fun_prop).continuousAt

private theorem tendsto_shiftedExponent (a : E → ℝ) {J : ℝ} (hJ : 0 < J) :
    Tendsto (fun h : E → ℝ => -(J / 2) * ∑ e, (a e - h e)^2) (cocompact _) atBot := by
  refine tendsto_atBot.2 fun M => ?_
  let R : ℝ := max 1 (2 * |M| / J)
  have hR : 1 ≤ R := le_max_left _ _
  have hRJ : 2 * |M| ≤ R * J := (div_le_iff₀ hJ).mp (le_max_right _ _)
  filter_upwards [(tendsto_dist_right_cocompact_atTop a).eventually_gt_atTop R] with h hh
  have hnorm : R < ‖h - a‖ := by simpa only [dist_eq_norm] using hh
  have he : ∃ e, R < ‖(h - a) e‖ := by
    by_contra! hall
    exact (not_le_of_gt hnorm) ((pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ R)).2 hall)
  obtain ⟨e, he⟩ := he
  have hs : R ^ 2 ≤ (a e - h e)^2 := by
    have ha : R ≤ |h e - a e| := he.le
    calc
      R ^ 2 ≤ |h e - a e| ^ 2 := by gcongr
      _ = (a e - h e)^2 := by rw [sq_abs]; ring
  have hs' := hs.trans (Finset.single_le_sum
    (f := fun k => (a k - h k)^2) (fun k _ => sq_nonneg _) (Finset.mem_univ e))
  have hR2 : R ≤ R ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ R by linarith) (sub_nonneg.mpr hR)]
  have hmul := mul_le_mul_of_nonneg_left (hR2.trans hs') hJ.le
  linarith [neg_abs_le M]

private theorem tendsto_shiftedPartition_cocompact (ν : Measure X) [IsFiniteMeasure ν]
    (D : X → E → ℝ) (hD : Measurable D) {J : ℝ} (hJ : 0 < J) :
    Tendsto (shiftedPartition ν D J) (cocompact _) (𝓝 0) := by
  let : (cocompact (E → ℝ)).IsCountablyGenerated := by
    rw [← comap_dist_left_atTop_eq_cocompact (0 : E → ℝ)]
    infer_instance
  unfold shiftedPartition
  rw [← integral_zero X ℝ (μ := ν)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun h => (integrand_measurable hD J h).aestronglyMeasurable)
    (Eventually.of_forall fun h => Eventually.of_forall (integrand_norm_le_one D hJ.le h))
    (integrable_const _) (Eventually.of_forall fun v => ?_)
  exact Real.tendsto_exp_atBot.comp (tendsto_shiftedExponent (D v) hJ)

/-- There is a maximizer with minimal support among all maximizers. -/
theorem exists_shiftedPartition_max_min_support (ν : Measure X) [IsFiniteMeasure ν] (hν : ν ≠ 0)
    (D : X → E → ℝ) (hD : Measurable D) {J : ℝ} (hJ : 0 < J) :
    ∃ h : E → ℝ, (∀ k, shiftedPartition ν D J k ≤ shiftedPartition ν D J h) ∧
      ∀ k : E → ℝ, shiftedPartition ν D J h ≤ shiftedPartition ν D J k →
        (Finset.univ.filter fun e => h e ≠ 0).card ≤
          (Finset.univ.filter fun e => k e ≠ 0).card := by
  classical
  let Z := shiftedPartition ν D J
  have hz : 0 < Z 0 := shiftedPartition_pos ν hν D hD hJ.le 0
  obtain ⟨h₀, hh₀⟩ := (continuous_shiftedPartition ν D hD hJ.le).exists_forall_ge' 0
    ((tendsto_shiftedPartition_cocompact ν D hD hJ).eventually (eventually_le_nhds hz))
  let count (h : E → ℝ) := (Finset.univ.filter fun e => h e ≠ 0).card
  let P (n : ℕ) := ∃ h : E → ℝ, (∀ k, Z k ≤ Z h) ∧ count h = n
  have hex : ∃ n, P n := ⟨count h₀, h₀, hh₀, rfl⟩
  obtain ⟨h, hh, hcount⟩ := Nat.find_spec hex
  refine ⟨h, hh, fun k hk => ?_⟩
  change count h ≤ count k
  rw [hcount]
  exact Nat.find_min' hex ⟨k, fun l => (hh l).trans hk, rfl⟩

end Phi44.Proofs.Infrared
