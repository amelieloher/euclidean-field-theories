module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Mixed derivative bounds for a parameter integral

A locally uniform bound on the mixed derivative of the integrand bounds
the same derivative of its integral when the latter is known to be smooth.
-/

open Filter MeasureTheory
open scoped ContDiff Topology

namespace Phi44.Proofs.OddStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem entry_along_line {F : E → ℝ} (hF : ContDiff ℝ ∞ F) {k : ℕ}
    (vs : Fin k → E) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ k F (x + s • v) vs)
      (iteratedFDeriv ℝ (k + 1) F (x + t • v) (Fin.cons v vs)) t := by
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ vs
  have hp : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v).const_add x
  have hd := (hF.differentiable_iteratedFDeriv
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) (x + t • v)).hasFDerivAt
  have h := L.hasFDerivAt.comp_hasDerivAt t (hd.comp_hasDerivAt t hp)
  change HasDerivAt _ (fderiv ℝ (iteratedFDeriv ℝ k F) (x + t • v) v vs) t at h
  rw [fderiv_iteratedFDeriv] at h
  exact h

/-- Uniform local mixed derivative bounds pass through integration.
The proof applies the mean-value bound before taking each difference quotient. -/
public theorem integral_entry_bound {f : ℝ → E → ℝ} {G : E → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ ∞ (f t))
    (hG : ContDiff ℝ ∞ G)
    (hi : ∀ x, IntervalIntegrable (fun t => f t x) volume 0 1)
    (he : ∀ x, G x = ∫ t in (0 : ℝ)..1, f t x)
    {k : ℕ} (vs : Fin k → E) {x : E} {R B : ℝ} (hR : 0 < R)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Metric.ball x R,
      ‖iteratedFDeriv ℝ k (f t) y vs‖ ≤ B) :
    ‖iteratedFDeriv ℝ k G x vs‖ ≤ B := by
  induction k generalizing f G R B with
  | zero =>
    simp only [iteratedFDeriv_zero_apply] at hb ⊢
    rw [he]
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht => hb t (Set.uIoc_subset_uIcc.trans (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]) ht)
        x (Metric.mem_ball_self hR)) |>.trans_eq (by norm_num)
  | succ k ih =>
    let v := vs 0
    let ws := Fin.tail vs
    have hc : Fin.cons v ws = vs := Fin.cons_self_tail vs
    have hd := entry_along_line hG ws x v 0
    rw [zero_smul, add_zero, hc] at hd
    refine le_of_tendsto hd.tendsto_slope_zero.norm ?_
    have hsmall : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ), ‖h‖ * ‖v‖ < R / 2 :=
      (((continuous_norm.mul_const ‖v‖).continuousAt.eventually_lt
        continuousAt_const) (by simp [hR]) : ∀ᶠ h : ℝ in 𝓝 0, ‖h‖ * ‖v‖ < R / 2).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [hsmall, self_mem_nhdsWithin] with h hh hne
    have hh₀ : h ≠ 0 := hne
    let D (P : E → ℝ) (y : E) := P (y + h • v) - P y
    have hshift (P : E → ℝ) (hP : ContDiff ℝ ∞ P) (y : E) :
        iteratedFDeriv ℝ k (D P) y ws =
          iteratedFDeriv ℝ k P (y + h • v) ws - iteratedFDeriv ℝ k P y ws := by
      have hPd : ContDiff ℝ (k : ℕ) P := contDiff_infty.mp hP k
      have hsc : ContDiff ℝ (k : ℕ) (fun z => P (z + h • v)) :=
        hPd.comp (contDiff_id.add contDiff_const)
      change iteratedFDeriv ℝ k ((fun z => P (z + h • v)) - P) y ws = _
      rw [iteratedFDeriv_sub_apply hsc.contDiffAt hPd.contDiffAt,
        sub_apply]
      rw [iteratedFDeriv_comp_add_right]
    have hD (P : E → ℝ) (hP : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (D P) :=
      (hP.comp (contDiff_id.add contDiff_const)).sub hP
    have hbd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : E) (hy : y ∈ Metric.ball x (R / 2)) :
        ‖iteratedFDeriv ℝ k (D (f t)) y ws‖ ≤ B * ‖h‖ := by
      rw [hshift _ (hf t ht)]
      have hg (s : ℝ) := entry_along_line (hf t ht) ws y (h • v) s
      have hg' (s : ℝ) : HasDerivAt
          (fun q : ℝ => iteratedFDeriv ℝ k (f t) (y + q • (h • v)) ws)
          (h • iteratedFDeriv ℝ (k + 1) (f t) (y + s • (h • v)) vs) s := by
        convert hg s using 1
        rw [← hc]
        let A := iteratedFDeriv ℝ (k + 1) (f t) (y + s • (h • v))
        change h • A.curryLeft v ws = A.curryLeft (h • v) ws
        rw [map_smul]
        rfl
      have hn := norm_image_sub_le_of_norm_deriv_le_segment_01'
        (C := B * ‖h‖) (fun s _ => (hg' s).hasDerivWithinAt) (fun s hs => by
          rw [norm_smul, mul_comm B]
          refine mul_le_mul_of_nonneg_left (hb t ht _ ?_) (norm_nonneg _)
          have hsn : ‖s‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hs.1]; exact hs.2.le
          rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
          rw [add_sub_right_comm]
          exact (norm_add_le _ _).trans_lt (by
            rw [norm_smul, norm_smul]
            linarith only [hy, hh, mul_le_of_le_one_left
              (mul_nonneg (norm_nonneg h) (norm_nonneg v)) hsn]))
      simpa only [one_smul, zero_smul, add_zero] using hn
    have hm := ih (f := fun t => D (f t)) (G := D G) (fun t ht => hD _ (hf t ht)) (hD _ hG)
      (fun y => (hi _).sub (hi _))
      (fun y => by unfold D; rw [intervalIntegral.integral_sub (hi _) (hi _), he, he])
      ws (show 0 < R / 2 by positivity) hbd
    rw [hshift _ hG] at hm
    simp only [zero_add, zero_smul, add_zero, norm_smul, norm_inv]
    exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hh₀)).mpr
      (by simpa only [mul_comm B] using hm)

end Phi44.Proofs.OddStep
