module

public import KPZ.Statements.Sec11.Kernels
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Scale identities and measurability for the prelimit kernels of Lemma 11.2. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace KPZ.KernelEstimates

variable {Cw : ℝ} (S : KernelScale Cw) (η : Mollifier)

public theorem size_ge_one (r : ℝ) : 1 ≤ S.size η r :=
  le_add_of_nonneg_right (Real.sqrt_nonneg _)

public theorem size_pos (r : ℝ) : 0 < S.size η r :=
  zero_lt_one.trans_le (size_ge_one S η r)

public theorem radius_sq (hT : 0 ≤ S.T) : S.radius η ^ 2 = S.T * S.size η S.T :=
  Real.sq_sqrt (mul_nonneg hT (size_pos S η _).le)

public theorem radius_pos (hT : 0 < S.T) : 0 < S.radius η :=
  Real.sqrt_pos.2 (mul_pos hT (size_pos S η _))

public theorem cutoff_le_side : ENNReal.ofReal S.d ≤ S.side :=
  (ENNReal.ofReal_le_ofReal (S.window.d_le_one.trans (by norm_num : (1 : ℝ) ≤ 8))).trans
    (by simpa using S.side_ge)

private theorem continuous_log_heat {r : ℝ} (hr : 0 < r) :
    Continuous (fun z : Plane => Real.log (heatKernel r z)) := by
  have hh : Continuous (heatKernel r) := by
    change Continuous (fun z : Plane => (2 * Real.pi * r)⁻¹ * Real.exp (-‖z‖ ^ 2 / (2 * r)))
    exact continuous_const.mul (Real.continuous_exp.comp
      ((continuous_id.norm.pow 2).neg.div_const _))
  apply hh.log
  intro z
  unfold heatKernel
  positivity

public theorem endpoint_regular (s t : ℝ) (hst : S.T * s + 2 ≤ S.T * t) :
    (∀ x y : Plane, Measurable (S.landscape η s t x y)) ∧
    (∀ ω, Continuous fun z : Plane × Plane => S.landscape η s t z.1 z.2 ω) := by
  obtain ⟨_, hm, _, hc⟩ :=
    Foundations.twoEndedConvex η S.d S.v S.side S.window.d_pos S.window.v_pos.le
      (cutoff_le_side S) S.Ω S.P S.ξ S.white.toIsWhiteNoise _ _ hst
  unfold KernelScale.landscape freeHeight
  constructor
  · intro x y
    exact (((hm _ _).add_const _).sub_const _).div_const _
  · intro ω
    have hh : Continuous fun z : Plane × Plane =>
        (S.radius η • z.1, S.radius η • z.2) :=
      (continuous_fst.const_smul (S.radius η)).prodMk
        (continuous_snd.const_smul (S.radius η))
    have h : 0 < S.T * t - S.T * s := by linarith
    have hk : Continuous (fun z : Plane × Plane =>
        Real.log (heatKernel (S.T * t - S.T * s) (S.radius η • z.2 - S.radius η • z.1))) :=
      (continuous_log_heat h).comp ((continuous_snd.const_smul (S.radius η)).sub
        (continuous_fst.const_smul (S.radius η)))
    exact (((hc ω).comp hh |>.add hk).sub continuous_const).div_const _

public theorem gain_formula {s t : ℝ} (hT : 0 < S.T) (hst : s < t)
    (x y : Plane) (ω : S.Ω) :
    S.gain η s t x y ω =
      (twoEndedHeight η S.d S.v S.ξ (S.T * s) (S.T * t)
          (S.radius η • x) (S.radius η • y) ω -
        velocity η S.d S.v S.Pp S.ξp * (S.T * (t - s)) -
        Real.log (2 * Real.pi * (S.T * (t - s)))) / S.size η S.T := by
  have hU : 0 < S.T * (t - s) := mul_pos hT (sub_pos.2 hst)
  have he : S.T * t - S.T * s = S.T * (t - s) := by ring
  unfold KernelScale.gain KernelScale.landscape freeHeight
  rw [he, heatKernel, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv,
    Real.log_exp, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (radius_pos S η hT), mul_pow, radius_sq S η hT.le, norm_sub_rev y x]
  field_simp [hT.ne', (sub_pos.2 hst).ne', (size_pos S η _).ne']
  ring

/-- Countable testing for continuous random functions with values in the extended half-line. -/
public theorem measurable_iSup_continuous {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [SeparableSpace X] [Nonempty X] {f : Ω → X → ℝ≥0∞}
    (hm : ∀ x, Measurable (fun ω => f ω x)) (hc : ∀ ω, Continuous (f ω)) :
    Measurable (fun ω => ⨆ x, f ω x) := by
  have he (ω : Ω) : (⨆ x : X, f ω x) = ⨆ n, f ω (denseSeq X n) := by
    refine le_antisymm (iSup_le fun x => ?_) (iSup_le fun x => le_iSup (f ω) (denseSeq X x))
    refine (denseRange_denseSeq X).induction_on x (isClosed_le (hc ω) continuous_const) ?_
    exact fun n => le_iSup (fun n => f ω (denseSeq X n)) n
  simp_rw [he]
  exact Measurable.iSup fun n => hm (denseSeq X n)

public theorem measurable_weightedGain (α s t : ℝ) (hst : S.T * s + 2 ≤ S.T * t) :
    Measurable (fun ω => weightedGain α (fun x y => S.gain η s t x y ω)) := by
  obtain ⟨hm, hc⟩ := endpoint_regular S η s t hst
  have he (ω : S.Ω) :
      weightedGain α (fun x y => S.gain η s t x y ω) =
        ⨆ z : Plane × Plane, ENNReal.ofReal
          (|S.gain η s t z.1 z.2 ω| / (1 + ‖z.1‖ + ‖z.2‖) ^ α) := by
    exact iSup_prod' (fun x y : Plane => ENNReal.ofReal
      (|S.gain η s t x y ω| / (1 + ‖x‖ + ‖y‖) ^ α))
  simp_rw [he]
  refine measurable_iSup_continuous (fun z => ?_) (fun ω => ?_)
  · exact ENNReal.measurable_ofReal.comp
      ((continuous_abs.measurable.comp ((hm z.1 z.2).add_const _)).div_const _)
  · apply ENNReal.continuous_ofReal.comp
    apply Continuous.div
    · exact ((hc ω).add (((continuous_fst.sub continuous_snd).norm.pow 2).div_const _)).abs
    · exact ((continuous_const.add continuous_fst.norm).add continuous_snd.norm).rpow_const
        fun z => Or.inl (ne_of_gt (show 0 < 1 + ‖z.1‖ + ‖z.2‖ by positivity))
    · intro z
      exact (Real.rpow_pos_of_pos (by positivity) _).ne'

end KPZ.KernelEstimates
