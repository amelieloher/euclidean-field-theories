module

public import SigmaModel.Statements.Drift.Expansion
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring

/-!
# DriftExpansion, L2201 and L2458–2491

Uniqueness and substitution for fixed-period expansions in inverse coupling.
Adapted from an earlier survey.

-/

public section

open Filter Asymptotics Real
open scoped Topology

namespace SigmaModel

private theorem tendsto_id_zero_right :
    Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

/-- A polynomial of degree two with a cubic remainder bound has zero coefficients. -/
private theorem polynomial_zero {c a b : ℝ}
    (h : (fun t : ℝ => c + a * t + b * t ^ 2) =O[𝓝[>] 0] fun t => t ^ 3) :
    c = 0 ∧ a = 0 ∧ b = 0 := by
  have hne : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≠ 0 :=
    eventually_nhdsWithin_of_forall fun t ht => ne_of_gt ht
  have hp (k : ℕ) (hk : k ≠ 0) : Tendsto (fun t : ℝ => t ^ k) (𝓝[>] 0) (𝓝 0) := by
    simpa [hk] using tendsto_id_zero_right.pow k
  have hc : c = 0 := by
    have hzero := h.trans_tendsto (hp 3 (by norm_num))
    have hlimit : Tendsto (fun t : ℝ => c + a * t + b * t ^ 2)
        (𝓝[>] 0) (𝓝 (c + a * 0 + b * 0)) :=
      (tendsto_const_nhds.add (tendsto_id_zero_right.const_mul a)).add
        ((hp 2 (by norm_num)).const_mul b)
    simpa using tendsto_nhds_unique hlimit hzero
  subst c
  have ha : a = 0 := by
    have hlinear : (fun t : ℝ => a + b * t) =O[𝓝[>] 0] fun t => t ^ 2 := by
      have hdiv := h.mul (isBigO_refl (fun t : ℝ => t⁻¹) (𝓝[>] 0))
      refine hdiv.congr' ?_ ?_ <;> filter_upwards [hne] with t ht <;> field_simp
      ring
    have hlimit : Tendsto (fun t : ℝ => a + b * t) (𝓝[>] 0) (𝓝 (a + b * 0)) :=
      tendsto_const_nhds.add (tendsto_id_zero_right.const_mul b)
    simpa using tendsto_nhds_unique hlimit (hlinear.trans_tendsto (hp 2 (by norm_num)))
  subst a
  refine ⟨rfl, rfl, ?_⟩
  have hconstant : (fun _ : ℝ => b) =O[𝓝[>] 0] fun t => t := by
    have hdiv := h.mul (isBigO_refl (fun t : ℝ => (t ^ 2)⁻¹) (𝓝[>] 0))
    refine hdiv.congr' ?_ ?_ <;> filter_upwards [hne] with t ht <;> field_simp
    ring
  exact tendsto_nhds_unique tendsto_const_nhds (hconstant.trans_tendsto tendsto_id_zero_right)

private theorem expansion_unique {f : ℝ → ℝ} {l c a b l' c' a' b' : ℝ}
    (hf : DriftExpansion f l c a b) (hf' : DriftExpansion f l' c' a' b') :
    l = l' ∧ c = c' ∧ a = a' ∧ b = b' := by
  let P := fun t : ℝ => (c' - c) + (a' - a) * t + (b' - b) * t ^ 2
  have h : (fun t : ℝ => (l' - l) * log t + P t) =O[𝓝[>] 0] fun t => t ^ 3 := by
    refine (IsBigO.sub hf hf').congr_left fun t => ?_
    dsimp [P]
    ring
  have hl : l' - l = 0 := by
    by_contra hne
    have hzero := h.trans_tendsto (by simpa using tendsto_id_zero_right.pow 3)
    have hP : Tendsto P (𝓝[>] 0) (𝓝 ((c' - c) + (a' - a) * 0 + (b' - b) * 0 ^ 2)) :=
      (tendsto_const_nhds.add (tendsto_id_zero_right.const_mul _)).add
        ((tendsto_id_zero_right.pow 2).const_mul _)
    have hlog := ((hzero.sub hP).const_mul (l' - l)⁻¹).congr (f₂ := log) fun t => by
      field_simp
      ring
    exact not_tendsto_nhds_of_tendsto_atBot tendsto_log_nhdsGT_zero _ hlog
  rw [hl] at h
  obtain ⟨hc, ha, hb⟩ := polynomial_zero (by simpa [P] using h)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem coupling_tendsto (α ζ : ℝ) :
    Tendsto (driftCoupling α ζ) (𝓝[>] 0) (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := 𝓝[>] (0 : ℝ))).add
    (tendsto_id_zero_right.const_mul α) |>.add ((tendsto_id_zero_right.pow 2).const_mul ζ)
  change Tendsto (fun t : ℝ => 1 + α * t + ζ * t ^ 2) (𝓝[>] 0) (𝓝 1)
  simpa using h

private theorem log_one_add_remainder :
    (fun u : ℝ => log (1 + u) - (u - u ^ 2 / 2)) =O[𝓝 0] fun u => u ^ 3 := by
  have hsmall : ∀ᶠ u : ℝ in 𝓝 0, |u| < 1 / 2 := by
    have h := (continuous_abs.tendsto (0 : ℝ)).eventually
      (gt_mem_nhds (show |(0 : ℝ)| < 1 / 2 by norm_num))
    simpa using h
  refine IsBigO.of_bound 2 ?_
  filter_upwards [hsmall] with u hu
  have h := abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h
  have hbound : |u| ^ (2 + 1) / (1 - |u|) ≤ 2 * |u| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have hprod := mul_nonneg (pow_nonneg (abs_nonneg u) 3)
      (show 0 ≤ 1 - 2 * |u| by linarith)
    norm_num
    linarith
  have heq : log (1 + u) - (u - u ^ 2 / 2) =
      0 + (-u) ^ (0 + 1) / (((0 : ℕ) : ℝ) + 1) +
        (-u) ^ (1 + 1) / (((1 : ℕ) : ℝ) + 1) + log (1 + u) := by
    push_cast
    ring
  rw [Real.norm_eq_abs, heq, norm_pow, Real.norm_eq_abs]
  exact h.trans hbound

private theorem coupling_log (α ζ : ℝ) :
    (fun t : ℝ => log (driftCoupling α ζ t) - (α * t + (ζ - α ^ 2 / 2) * t ^ 2))
      =O[𝓝[>] 0] fun t => t ^ 3 := by
  have ht : Tendsto (fun t : ℝ => α * t + ζ * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id_zero_right.const_mul α).add
      ((tendsto_id_zero_right.pow 2).const_mul ζ)
  have hlinear : (fun t : ℝ => α * t + ζ * t ^ 2) =O[𝓝[>] 0] fun t => t := by
    have h : (fun t : ℝ => (α + ζ * t) * t) =O[𝓝[>] 0] fun t => (1 : ℝ) * t :=
      ((tendsto_const_nhds.add (tendsto_id_zero_right.const_mul ζ)).isBigO_one ℝ).mul
        (isBigO_refl _ _)
    exact h.congr (fun t => by ring) (fun t => by ring)
  have hlog := (log_one_add_remainder.comp_tendsto ht).trans (hlinear.pow 3)
  have hterms : (fun t : ℝ => -(α * ζ + ζ ^ 2 / 2 * t) * t ^ 3)
      =O[𝓝[>] 0] fun t => (1 : ℝ) * t ^ 3 :=
    ((tendsto_const_nhds.add (tendsto_id_zero_right.const_mul (ζ ^ 2 / 2))).neg.isBigO_one ℝ).mul
      (isBigO_refl _ _)
  simp only [one_mul] at hterms
  refine (hlog.add hterms).congr_left fun t => ?_
  simp only [Function.comp, driftCoupling, add_assoc]
  ring

private theorem coupling_inv (α ζ : ℝ) :
    (fun t : ℝ => (driftCoupling α ζ t)⁻¹ - (1 - α * t)) =O[𝓝[>] 0] fun t => t ^ 2 := by
  have hr := coupling_tendsto α ζ
  have hcoeff : Tendsto (fun t : ℝ => α ^ 2 - ζ + α * ζ * t) (𝓝[>] 0)
      (𝓝 (α ^ 2 - ζ + α * ζ * 0)) :=
    tendsto_const_nhds.add (tendsto_id_zero_right.const_mul (α * ζ))
  have h : (fun t : ℝ => (driftCoupling α ζ t)⁻¹ * (α ^ 2 - ζ + α * ζ * t) * t ^ 2)
      =O[𝓝[>] 0] fun t => (1 : ℝ) * t ^ 2 :=
    (((hr.inv₀ one_ne_zero).mul hcoeff).isBigO_one ℝ).mul (isBigO_refl _ _)
  simp only [one_mul] at h
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [hr.eventually_ne one_ne_zero] with t ht
  rw [mul_assoc, inv_mul_eq_div, div_eq_iff ht, sub_mul, inv_mul_cancel₀ ht]
  unfold driftCoupling
  ring

private theorem coupling_inv_sq (α ζ : ℝ) :
    (fun t : ℝ => (driftCoupling α ζ t)⁻¹ ^ 2 - 1) =O[𝓝[>] 0] fun t => t := by
  have hsq : (fun t : ℝ => t ^ 2) =O[𝓝[>] 0] fun t => t := by
    exact ((isBigO_refl (fun t : ℝ => t) _).mul
      (tendsto_id_zero_right.isBigO_one ℝ)).congr (fun t => by ring) (fun t => by ring)
  have hlinear := (isBigO_refl (fun t : ℝ => t) (𝓝[>] 0)).const_mul_left (-α)
  have hdiff : (fun t : ℝ => (driftCoupling α ζ t)⁻¹ - 1) =O[𝓝[>] 0] fun t => t :=
    (((coupling_inv α ζ).trans hsq).add hlinear).congr_left fun t => by ring
  have hsum := (((coupling_tendsto α ζ).inv₀ one_ne_zero).add
    (tendsto_const_nhds (x := (1 : ℝ)))).isBigO_one ℝ
  exact (hdiff.mul hsum).congr (fun t => by ring) (fun t => by ring)

private theorem expansion_comp_coupling {f : ℝ → ℝ} {l c a b : ℝ} (α ζ : ℝ)
    (hf : DriftExpansion f l c a b) :
    DriftExpansion (fun t => f (t / driftCoupling α ζ t)) l c
      (a - l * α) (b - a * α - l * (ζ - α ^ 2 / 2)) := by
  let r := driftCoupling α ζ
  have hr := coupling_tendsto α ζ
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < r t := hr.eventually (lt_mem_nhds one_pos)
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := eventually_nhdsWithin_of_forall fun _ ht => ht
  have ht : Tendsto (fun t => t / r t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [Pi.div_def] using tendsto_id_zero_right.div hr one_ne_zero, ?_⟩
    filter_upwards [hpos, hp] with t hrt ht using div_pos ht hrt
  have hlinear : (fun t => t / r t) =O[𝓝[>] 0] fun t => t := by
    exact ((isBigO_refl (fun t : ℝ => t) _).mul ((hr.inv₀ one_ne_zero).isBigO_one ℝ)).congr
      (fun t => (div_eq_mul_inv _ _).symm) (fun t => mul_one t)
  have hremainder : (fun t =>
      f (t / r t) - (l * log (t / r t) + c + a * (t / r t) + b * (t / r t) ^ 2))
      =O[𝓝[>] 0] fun t => t ^ 3 :=
    ((IsBigO.comp_tendsto hf ht).trans (hlinear.pow 3))
  have hlog := (coupling_log α ζ).const_mul_left (-l)
  have hfirst : (fun t => a * (t * ((r t)⁻¹ - (1 - α * t)))) =O[𝓝[>] 0] fun t => t ^ 3 :=
    (((isBigO_refl (fun t : ℝ => t) _).mul (coupling_inv α ζ)).const_mul_left a).congr_right
      fun t => by ring
  have hsecond : (fun t => b * (t ^ 2 * ((r t)⁻¹ ^ 2 - 1))) =O[𝓝[>] 0] fun t => t ^ 3 :=
    (((isBigO_refl (fun t : ℝ => t ^ 2) _).mul (coupling_inv_sq α ζ)).const_mul_left b).congr_right
      fun t => by ring
  refine ((hremainder.add hlog).add (hfirst.add hsecond)).congr' ?_ EventuallyEq.rfl
  filter_upwards [hpos, hp] with t hrt ht0
  rw [log_div ht0.ne' hrt.ne']
  simp only [div_eq_mul_inv, r]
  ring

theorem DriftExpansion.proof : DriftExpansion.Stmt :=
  ⟨fun _ _ _ _ _ _ _ _ _ => expansion_unique,
    fun _ _ _ _ _ α ζ => expansion_comp_coupling α ζ⟩

end SigmaModel
