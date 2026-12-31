module

public import YMFlow.M2.Proofs.FixedField.CC.SU.LogBound
public import YMFlow.Lib.Taylor.Taylor13
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.Normed
public import YMFlow.Lib.SUChart.SUChart01

/-!
# l.fixedfield, Step 1: `log` near the identity of `SU(N)`

For `|V| ≤ η`: `exp(log V) = V`, `‖log V‖ ≤ ε` and `‖log V‖ ≤ (π/2)|V|`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology
open Filter

open YMFlow.Lib.SUChart (Mat continuousAt_lmat eventually_logSeries_eq_lmat lmat lmat_one skewL skewL_apply_Mixed)
open YMFlow.Lib.Taylor (eventually_expSU_logSU norm_sub_one_eq)

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ}

theorem eventually_skew_log_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in 𝓝 (1 : Mat N), ‖(skewPart (logSeries M) : Lie N)‖ < ε := by
  have ht : Tendsto (fun M => skewL N (lmat N M)) (𝓝 1) (𝓝 0) := by
    have h := ((skewL N).continuous.continuousAt (x := lmat N 1)).comp
      (continuousAt_lmat (N := N))
    have h2 := h.tendsto
    simp only [Function.comp_def, lmat_one, map_zero] at h2
    exact h2
  filter_upwards [eventually_logSeries_eq_lmat, ht.eventually (Metric.ball_mem_nhds 0 hε)]
    with M h1 h2
  rw [h1, ← skewL_apply_Mixed]
  simpa using h2

theorem exists_log_small (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ V : SU N, absSU V ≤ η →
      expSU (logSU V) = V ∧ ‖logSU V‖ ≤ ε ∧ ‖logSU V‖ ≤ Real.pi / 2 * absSU V := by
  have hpN : 0 < min ε (Real.pi / N) := lt_min hε (by have := Real.pi_pos; positivity)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1
    (eventually_expSU_logSU.and (eventually_skew_log_small (N := N) hpN))
  have hs : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  refine ⟨δ / (2 * Real.sqrt N), by positivity, fun V hV => ?_⟩
  have hd : dist (V : Mat N) 1 < δ := by
    rw [dist_eq_norm, norm_sub_one_eq hN]
    calc Real.sqrt N * absSU V ≤ Real.sqrt N * (δ / (2 * Real.sqrt N)) := by gcongr
      _ = δ / 2 := by field_simp
      _ < δ := by linarith
  obtain ⟨h1, h2⟩ := h hd
  have he : expSU (logSU V) = V := h1 V.2
  have hl : ‖logSU V‖ < min ε (Real.pi / N) := h2
  refine ⟨he, (hl.trans_le (min_le_left _ _)).le, ?_⟩
  have := CC.SU.norm_le_absSU_expSU hN (logSU V) (hl.trans_le (min_le_right _ _)).le
  rwa [he] at this

end YMFlow.M2.Proofs.FixedField.S1
