module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integration in the resolvent rate

The form identity (e.energy), paper lines 4782–4787. The proof uses the
variational resolvent equation on the graph of the form derivative.
-/

open Filter Set
open scoped InnerProductSpace Topology Interval

namespace Phi44.Proofs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem resolvent_norm_bound {s a b d : ℝ} (hs : 0 < s)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (h : d + s * a ^ 2 ≤ a * b) : a ≤ b / s := by
  by_cases ha' : 0 < a
  · apply (le_div_iff₀ hs).2
    exact le_of_mul_le_mul_left (a := a) (by nlinarith only [h, hd]) ha'
  · exact (le_of_not_gt ha').trans (div_nonneg hb hs.le)

public theorem cubic_form_graph_resolvent_continuousAt
    (D : Submodule ℝ (E × F)) (z : E) (f : ℝ → E) (G : ℝ → F)
    (hf : ∀ s > 0, (f s, G s) ∈ D ∧
      ∀ v ∈ D, ⟪v.2, G s⟫_ℝ + s * ⟪v.1, f s⟫_ℝ = ⟪v.1, z⟫_ℝ)
    {s : ℝ} (hs : 0 < s) : ContinuousAt f s ∧ ContinuousAt G s := by
  have hn (t : ℝ) (ht : 0 < t) : ‖f t‖ ≤ ‖z‖ / t := by
    have h := (hf t ht).2 (f t, G t) (hf t ht).1
    simp only [real_inner_self_eq_norm_sq] at h
    apply resolvent_norm_bound ht (norm_nonneg _) (sq_nonneg ‖G t‖)
    exact h.le.trans (real_inner_le_norm _ _)
  have he (t : ℝ) (ht : 0 < t) :
      ‖G t - G s‖ ^ 2 + s * ‖f t - f s‖ ^ 2 =
        (s - t) * ⟪f t - f s, f t⟫_ℝ := by
    let v := (f t, G t) - (f s, G s)
    have hv := D.sub_mem (hf t ht).1 (hf s hs).1
    have ht' := (hf t ht).2 v hv
    have hs' := (hf s hs).2 v hv
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_sub_right,
      inner_sub_right]
    change ⟪v.2, G t⟫_ℝ - ⟪v.2, G s⟫_ℝ + s * (⟪v.1, f t⟫_ℝ - ⟪v.1, f s⟫_ℝ) =
      (s - t) * ⟪v.1, f t⟫_ℝ
    linear_combination ht' - hs'
  let C := ‖z‖ / (s / 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hfs : ‖f s‖ ≤ C := (hn s hs).trans (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by linarith))
  have hnear : ∀ᶠ t in 𝓝 s, s / 2 < t := Ioi_mem_nhds (by linarith)
  have hbound : ∀ᶠ t in 𝓝 s,
      ‖G t - G s‖ ^ 2 + s * ‖f t - f s‖ ^ 2 ≤ |s - t| * (C + C) * C := by
    filter_upwards [hnear] with t ht
    have ht' : 0 < t := by linarith
    have hft : ‖f t‖ ≤ C := (hn t ht').trans
      (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) ht.le)
    have hd := (norm_sub_le (f t) (f s)).trans (add_le_add hft hfs)
    rw [he t ht']
    calc
      _ ≤ |(s - t) * ⟪f t - f s, f t⟫_ℝ| := le_abs_self _
      _ ≤ |s - t| * ((C + C) * C) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul hd hft (norm_nonneg _) (add_nonneg hC hC))) (abs_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  have hlim : Tendsto (fun t : ℝ => |s - t| * (C + C) * C) (𝓝 s) (𝓝 0) := by
    have hcont : Continuous fun t : ℝ => |s - t| * (C + C) * C := by fun_prop
    simpa only [sub_self, abs_zero, zero_mul] using hcont.continuousAt (x := s) |>.tendsto
  have hG : Tendsto (fun t => ‖G t - G s‖ ^ 2) (𝓝 s) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) _ hlim
    filter_upwards [hbound] with t ht
    exact (le_add_of_nonneg_right (mul_nonneg hs.le (sq_nonneg _))).trans ht
  have hF : Tendsto (fun t => ‖f t - f s‖ ^ 2) (𝓝 s) (𝓝 0) := by
    have hlim' := hlim.div_const s
    rw [zero_div] at hlim'
    apply squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) _ hlim'
    filter_upwards [hbound] with t ht
    apply (le_div_iff₀ hs).2
    rw [mul_comm]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans ht
  constructor
  · apply tendsto_iff_norm_sub_tendsto_zero.2
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hF.sqrt
  · apply tendsto_iff_norm_sub_tendsto_zero.2
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hG.sqrt

/-- The energy integration identity for a nonnegative form given by a graph `D`.
The two components of a resolvent vector are its value and its form gradient.
All pairings are Hilbert-space inner products. -/
public theorem form_resolvent_rate_integration
    (D : Submodule ℝ (E × F)) (z : E) (f : ℝ → E) (G : ℝ → F)
    (hf : ∀ s > 0, (f s, G s) ∈ D ∧
      ∀ v ∈ D, ⟪v.2, G s⟫_ℝ + s * ⟪v.1, f s⟫_ℝ = ⟪v.1, z⟫_ℝ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    b ^ 2 * ‖f b‖ ^ 2 = a ^ 2 * ‖f a‖ ^ 2 + a * ‖G a‖ ^ 2 - b * ‖G b‖ ^ 2 +
      ∫ s in a..b, ‖G s‖ ^ 2 := by
  have hpair (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
      ⟪f t, z⟫_ℝ - ⟪f s, z⟫_ℝ = (s - t) * ⟪f t, f s⟫_ℝ := by
    have hst := (hf s hs).2 (f t, G t) (hf t ht).1
    have hts := (hf t ht).2 (f s, G s) (hf s hs).1
    dsimp only at hst hts
    rw [real_inner_comm (G t) (G s), real_inner_comm (f t) (f s)] at hts
    linarith only [hst, hts]
  have hself (s : ℝ) (hs : 0 < s) :
      ‖G s‖ ^ 2 + s * ‖f s‖ ^ 2 = ⟪f s, z⟫_ℝ := by
    simpa only [real_inner_self_eq_norm_sq] using (hf s hs).2 (f s, G s) (hf s hs).1
  have hderiv (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun t => ⟪f t, z⟫_ℝ) (-‖f s‖ ^ 2) s := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hfc := (cubic_form_graph_resolvent_continuousAt D z f G hf hs).1
    have hn : Tendsto (fun t => -⟪f t, f s⟫_ℝ) (𝓝[≠] s) (𝓝 (-‖f s‖ ^ 2)) := by
      have hc : ContinuousAt (fun t => -⟪f t, f s⟫_ℝ) s :=
        (hfc.inner (𝕜 := ℝ) (g := fun _ => f s) continuousAt_const).neg
      simpa only [real_inner_self_eq_norm_sq] using hc.tendsto.mono_left nhdsWithin_le_nhds
    apply hn.congr'
    have hpos : ∀ᶠ t : ℝ in 𝓝 s, 0 < t := Ioi_mem_nhds hs
    filter_upwards [hpos.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (s := ({s}ᶜ : Set ℝ))] with t ht hne
    rw [slope_def_field, hpair s t hs ht]
    have hne' : t ≠ s := hne
    rw [show s - t = -(t - s) by ring, neg_mul, neg_div, mul_div_cancel_left₀ _ (sub_ne_zero.2 hne')]
  have hderiv' (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun t => t * ⟪f t, z⟫_ℝ) (‖G s‖ ^ 2) s := by
    have hm := (hasDerivAt_id s).mul (hderiv s hs)
    have he : 1 * ⟪f s, z⟫_ℝ + id s * -‖f s‖ ^ 2 = ‖G s‖ ^ 2 := by
      rw [id_eq]
      linarith only [hself s hs]
    rw [he] at hm
    exact hm
  have hintegral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => t * ⟪f t, z⟫_ℝ) (f' := fun t => ‖G t‖ ^ 2) (a := a) (b := b)
  rw [uIcc_of_le hab] at hintegral
  have hcont : ContinuousOn (fun s => ‖G s‖ ^ 2) (Icc a b) := by
    intro s hs
    exact (((cubic_form_graph_resolvent_continuousAt D z f G hf (ha.trans_le hs.1)).2.norm).pow 2).continuousWithinAt
  have hEq := hintegral (fun s hs => hderiv' s (ha.trans_le hs.1))
    (hcont.intervalIntegrable_of_Icc hab)
  rw [hEq, ← hself a ha, ← hself b (ha.trans_le hab)]
  ring

end Phi44.Proofs
