module

public import SigmaModel.Statements.Bg.Complex.LaplaceTwo
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Logarithm of a second-order Laplace expansion

`LaplaceLog.proof` gives the logarithm step at L2480–L2486 and L2522–L2525.

-/

public section

open Filter Asymptotics Topology Real

namespace SigmaModel.Bg

private theorem tendsto_id0 :
    Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

private theorem bdd_of_tendsto {h : ℝ → ℝ} {x : ℝ}
    (hh : Tendsto h (𝓝[>] 0) (𝓝 x)) : h =O[𝓝[>] 0] fun _ => (1 : ℝ) :=
  hh.isBigO_one ℝ

/-- `log r(t) = α t + (ζ - α²/2) t² + O(t³)`. -/
private theorem log_factor {α ζ : ℝ} :
    (fun t : ℝ => log (1 + α * t + ζ * t ^ 2) - (α * t + (ζ - α ^ 2 / 2) * t ^ 2))
      =O[𝓝[>] 0] fun t => t ^ 3 := by
  have h1 : (fun u : ℝ => log (1 + u) - (u - u ^ 2 / 2)) =O[𝓝 0] fun u => u ^ 3 := by
    have hb : ∀ᶠ u : ℝ in 𝓝 0, |u| < 1 / 2 := by
      have := (continuous_abs.tendsto (0 : ℝ)).eventually
        (gt_mem_nhds (show |(0 : ℝ)| < 1 / 2 by norm_num))
      simpa using this
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hb] with u hu
    have h := abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h
    have h2 : |u| ^ (2 + 1) / (1 - |u|) ≤ 2 * |u| ^ 3 := by
      rw [div_le_iff₀ (by linarith)]
      have h4 : 0 ≤ |u| ^ 3 * (1 - 2 * |u|) :=
        mul_nonneg (pow_nonneg (abs_nonneg u) 3) (by linarith)
      norm_num
      linarith
    have h3 : log (1 + u) - (u - u ^ 2 / 2) =
        0 + (-u) ^ (0 + 1) / (((0 : ℕ) : ℝ) + 1) +
          (-u) ^ (1 + 1) / (((1 : ℕ) : ℝ) + 1) + log (1 + u) := by
      push_cast; ring
    rw [Real.norm_eq_abs, h3, norm_pow, Real.norm_eq_abs]
    exact h.trans h2
  have ht : Tendsto (fun t : ℝ => α * t + ζ * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id0.const_mul α).add ((tendsto_id0.pow 2).const_mul ζ)
  have h2 := h1.comp_tendsto ht
  have h3 : (fun t : ℝ => α * t + ζ * t ^ 2) =O[𝓝[>] 0] fun t => t := by
    have : (fun t : ℝ => (α + ζ * t) * t) =O[𝓝[>] 0] fun t => (1 : ℝ) * t :=
      (bdd_of_tendsto (tendsto_const_nhds.add (tendsto_id0.const_mul ζ))).mul (isBigO_refl _ _)
    refine this.congr (fun t => by ring) fun t => by ring
  have h4 := h2.trans (h3.pow 3)
  have h5 : (fun t : ℝ => -(α * ζ + ζ ^ 2 / 2 * t) * t ^ 3) =O[𝓝[>] 0] fun t => (1 : ℝ) * t ^ 3 :=
    (bdd_of_tendsto (tendsto_const_nhds.add (tendsto_id0.const_mul (ζ ^ 2 / 2))).neg).mul
      (isBigO_refl _ _)
  simp only [one_mul] at h5
  refine (h4.add h5).congr_left fun t => ?_
  simp only [Function.comp, add_assoc]
  ring

private theorem log_perturbation {e : ℝ → ℝ}
    (he : e =O[𝓝[>] 0] fun t => t ^ 3) :
    (fun t => log (1 + e t)) =O[𝓝[>] 0] fun t => t ^ 3 := by
  have hlog : (fun u : ℝ => log (1 + u)) =O[𝓝 0] fun u => u := by
    have hd : HasDerivAt (fun u : ℝ => log (1 + u)) 1 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add 1).log (by norm_num)
    simpa using hd.isBigO_sub
  have hc : Tendsto (fun t : ℝ => t ^ 3) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_id0.pow 3
  exact (hlog.comp_tendsto (he.trans_tendsto hc)).trans he

theorem LaplaceLog.proof : LaplaceLog.Stmt := by
  intro f z a b hz hf
  let r (t : ℝ) := 1 + (a / z) * t + (b / z) * t ^ 2
  let e (t : ℝ) := (z * r t)⁻¹ * (f t - z * r t)
  have hr : Tendsto r (𝓝[>] 0) (𝓝 1) := by
    simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_id0.const_mul (a / z)) |>.add ((tendsto_id0.pow 2).const_mul (b / z))
  have hzrt : Tendsto (fun t => z * r t) (𝓝[>] 0) (𝓝 z) := by
    simpa using hr.const_mul z
  have he : e =O[𝓝[>] 0] fun t => t ^ 3 := by
    have h := (bdd_of_tendsto (hzrt.inv₀ hz.ne')).mul (hf.congr_left (f₂ :=
      fun t => f t - z * r t) (fun t => by dsimp [r]; field_simp))
    simpa [e] using h
  have hc : Tendsto (fun t : ℝ => t ^ 3) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_id0.pow 3
  have hpos : ∀ᶠ t in 𝓝[>] 0, 0 < r t := hr.eventually (lt_mem_nhds one_pos)
  have hsmall : ∀ᶠ t in 𝓝[>] 0, 0 < 1 + e t := by
    have ht := (he.trans_tendsto hc).const_add 1
    exact ht.eventually (lt_mem_nhds (by norm_num))
  have hfactor : ∀ᶠ t in 𝓝[>] 0, f t = z * (r t * (1 + e t)) := by
    filter_upwards [hpos] with t ht
    have hrt := ht.ne'
    dsimp [e]
    field_simp
    ring
  constructor
  · filter_upwards [hfactor, hpos, hsmall] with t ht hrt het
    rw [ht]
    exact mul_pos hz (mul_pos hrt het)
  · refine ((log_perturbation he).add (log_factor (α := a / z) (ζ := b / z))).congr'
      ?_ EventuallyEq.rfl
    filter_upwards [hfactor, hpos, hsmall] with t ht hrt het
    rw [ht, log_mul hz.ne' (mul_pos hrt het).ne', log_mul hrt.ne' het.ne']
    dsimp [r]
    ring

end SigmaModel.Bg
