module

public import SigmaModel.Statements.Cost.Trace
public import SigmaModel.Statements.FormCalc.CostForms
public import SigmaModel.Proofs.Tools.Chain.Scales
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Choices of the bump and the stiffness cutoff in L328 and L5107–L5113. -/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace SigmaModel.CostTraceLow

/-- One smooth even bump with the required positive core and compact support. -/
theorem exists_bump : ∃ φ : ℝ → ℝ, IsBump φ := by
  let φ (x : ℝ) := expNegInvGlue ((0.13 : ℝ) ^ 2 - x ^ 2)
  refine ⟨φ, ⟨expNegInvGlue.contDiff.comp (by fun_prop), ?_, ?_, ?_, ?_⟩⟩
  · intro x
    simp [φ]
  · exact fun x => expNegInvGlue.nonneg _
  · intro x hx
    apply expNegInvGlue.zero_of_nonpos
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.14) hx.le 2
    rw [sq_abs] at h
    linarith
  · intro x hx
    apply expNegInvGlue.pos_of_pos
    have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at h
    linarith

/-- The logarithmic relative scale discrepancy is at most the trace error scale. -/
theorem log_ratio_eventually : ∃ B₀ : ℝ, 1 ≤ B₀ ∧
    ∀ B ≥ B₀, Real.log B / B ≤ B ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp
    (Tools.eventually_log_rpow_le 1 (a := (2 / 3 : ℝ)) (by norm_num) zero_lt_one)
  refine ⟨max 1 b, le_max_left _ _, fun B hB => ?_⟩
  have hpos : 0 < B := zero_lt_one.trans_le ((le_max_left _ _).trans hB)
  have h := hb B ((le_max_right _ _).trans hB)
  rw [Real.rpow_one, one_mul] at h
  apply (div_le_iff₀ hpos).2
  rw [← Real.rpow_add_one hpos.ne']
  norm_num
  exact h

/-- L5109: the small-scale branch follows from the deterministic bound on the trace. -/
theorem small_scale (bounds : FormCalc.TraceRatioBounds.Stmt)
    {n R ℓ : ℕ} [NeZero R] (hn : 3 ≤ n) (hℓ : 0 < ℓ)
    {β B h m C : ℝ} (hβ : 0 < β) (hB : 0 < B) (hh : 0 < h)
    (hm : 0 < m) (hC : 0 ≤ C)
    (hratio : β / B ≤ 1 + C * B ^ (-(1 / 3 : ℝ))) (a : Site R R) :
    TraceBound (n := n) β B a ℓ h m (C * B ^ (-(1 / 3 : ℝ))) := by
  let μ := torusLaw β R R n
  have : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  let D := C * B ^ (-(1 / 3 : ℝ))
  have hD : 0 ≤ D := mul_nonneg hC (Real.rpow_nonneg hB.le _)
  refine ⟨fun _ => D, measurable_const, ?_, Filter.Eventually.of_forall fun η => ⟨hD, ?_⟩⟩
  · change eLpNorm (fun _ : Config (Site R R) n => D) (ENNReal.ofReal m) μ ≤ _
    rw [eLpNorm_const _ (by simpa using hm) (IsProbabilityMeasure.ne_zero μ)]
    rw [Real.enorm_eq_ofReal hD, measure_univ, ENNReal.one_rpow, mul_one]
  · have hz := ((bounds n R R (by omega) β hβ a ℓ hℓ).1 h hh).2.1 η
    have ht : 0 < B / β := div_pos hB hβ
    rw [← div_div]
    change FormCalc.traceRatio β h a ℓ η / (B / β) - 1 ≤ D
    have hz' := div_le_div_of_nonneg_right hz.2 ht.le
    rw [one_div_div] at hz'
    linarith

/-- The square root of the area and stiffness normalization dominates a single
rotation's scale when the tangent dimension is at least one. -/
theorem trace_length_scale_le {ℓ t d : ℝ} (hℓ : 0 ≤ ℓ) (ht : 0 ≤ t) (hd : 1 ≤ d) :
    ℓ * Real.sqrt t ≤ Real.sqrt (ℓ ^ 2 * d * t) := by
  calc
    _ = Real.sqrt (ℓ ^ 2 * t) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hℓ]
    _ ≤ _ := Real.sqrt_le_sqrt (by
      have h := mul_le_mul_of_nonneg_right hd (mul_nonneg (sq_nonneg ℓ) ht)
      nlinarith only [h])

/-- The area-weighted past moment of a subset of the parent volume. -/
theorem trace_area_bound {d a u t C : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (ha : a ≤ u) (hC : 2 ≤ C) : d * a * (2 * t) ≤ C * (u * d * t) := by
  calc
    _ ≤ d * u * (2 * t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hd) (by positivity)
    _ = 2 * (u * d * t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)

/-- The area-weighted past moment of the strip after division by parent area. -/
theorem trace_strip_bound {d a u t C e : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (ha : a ≤ 12 * u * e ^ 2) (hC : 24 ≤ C) :
    d * a * (2 * t) ≤ C * (u * d * t) * e ^ 2 := by
  calc
    _ ≤ d * (12 * u * e ^ 2) * (2 * t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hd) (by positivity)
    _ = 24 * (u * d * t) * e ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (by positivity)) (sq_nonneg _)

end SigmaModel.CostTraceLow
