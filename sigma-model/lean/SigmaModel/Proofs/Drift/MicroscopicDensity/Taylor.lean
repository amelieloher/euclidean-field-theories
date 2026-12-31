module

public import Mathlib.Analysis.Asymptotics.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Taylor estimates for the microscopic density, L2507–L2521 -/

public section

open Asymptotics Filter Finset
open scoped Topology

namespace SigmaModel.DriftMicroDensity

noncomputable section

private theorem weaken_order {E : Type*} [NormedAddCommGroup E] {m n : ℕ} (h : m ≤ n) :
    (fun q : E => ‖q‖ ^ n) =O[𝓝 0] (fun q => ‖q‖ ^ m) := by
  refine IsBigO.of_bound 1 ?_
  have hn := continuous_norm.continuousAt (x := (0 : E))
  filter_upwards [hn.eventually (gt_mem_nhds (show ‖(0 : E)‖ < 1 by simp))] with q hq
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg q) _), one_mul]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le h

@[expose] def height (x : ℝ) : ℝ := Real.sqrt (1 - x)

private theorem sqrt_second :
    (fun x : ℝ => height x - (1 - x / 2 - x ^ 2 / 8)) =O[𝓝 0] (fun x => ‖x‖ ^ 3) := by
  let p (x : ℝ) := 1 - x / 2 - x ^ 2 / 8
  have hc : ContinuousAt (fun x : ℝ => height x + p x) 0 := by
    unfold height p
    fun_prop
  have hz : height 0 + p 0 = 2 := by norm_num [height, p]
  have hI := ((hz ▸ hc.tendsto).inv₀ (by norm_num : (2 : ℝ) ≠ 0)).isBigO_one ℝ
  have hP : (fun x : ℝ => -(1 / 8 + x / 64)) =O[𝓝 0] (fun _ => (1 : ℝ)) :=
    (show ContinuousAt (fun x : ℝ => -(1 / 8 + x / 64)) 0 by fun_prop).tendsto.isBigO_one ℝ
  have hpow : (fun x : ℝ => x ^ 3) =O[𝓝 0] (fun x => ‖x‖ ^ 3) :=
    IsBigO.of_norm_le fun x => le_of_eq (norm_pow x 3)
  refine (((hP.mul hI).mul hpow).congr' ?_ EventuallyEq.rfl).congr_right ?_
  · have hb : ∀ᶠ x : ℝ in 𝓝 0, x < 1 := gt_mem_nhds zero_lt_one
    have hd : ∀ᶠ x : ℝ in 𝓝 0, 0 < height x + p x :=
      hc.tendsto.eventually (lt_mem_nhds (by rw [hz]; norm_num))
    filter_upwards [hb, hd] with x hx hd
    have hs : height x ^ 2 = 1 - x := Real.sq_sqrt (sub_nonneg.mpr hx.le)
    change -(1 / 8 + x / 64) * (height x + p x)⁻¹ * x ^ 3 = height x - p x
    rw [mul_right_comm, ← div_eq_mul_inv, div_eq_iff hd.ne']
    rw [show (height x - p x) * (height x + p x) = height x ^ 2 - p x ^ 2 by ring, hs]
    dsimp [p]
    ring
  · intro x
    ring

private theorem log_second :
    (fun x : ℝ => Real.log (1 + x) - (x - x ^ 2 / 2)) =O[𝓝 0] (fun x => ‖x‖ ^ 3) := by
  refine IsBigO.of_bound 2 ?_
  have hh : ∀ᶠ x : ℝ in 𝓝 0, |x| < 1 / 2 := by
    simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).eventually
      (gt_mem_nhds (show |(0 : ℝ)| < 1 / 2 by norm_num))
  filter_upwards [hh] with x h
  have h₁ := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 2
  have h₂ : |x| ^ 3 / (1 - |x|) ≤ 2 * |x| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (pow_nonneg (abs_nonneg x) 3) (show 0 ≤ 1 - 2 * |x| by linarith)]
  have heq : (∑ i ∈ range 2, (-x) ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - -x) =
      Real.log (1 + x) - (x - x ^ 2 / 2) := by
    norm_num [sum_range_succ]
    ring
  rw [heq, abs_neg] at h₁
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg x) _)] using h₁.trans h₂

private theorem inv_square_first :
    (fun x : ℝ => ((1 + x) ^ 2)⁻¹ - (1 - 2 * x)) =O[𝓝 0] (fun x => ‖x‖ ^ 2) := by
  have hc : ContinuousAt (fun x : ℝ => (1 + x) ^ 2) 0 := by fun_prop
  have hi := (hc.inv₀ (by norm_num)).tendsto.isBigO_one ℝ
  have hj := (show ContinuousAt (fun x : ℝ => 3 + 2 * x) 0 by fun_prop).tendsto.isBigO_one ℝ
  have hpow : (fun x : ℝ => x ^ 2) =O[𝓝 0] (fun x => ‖x‖ ^ 2) :=
    IsBigO.of_norm_le fun x => le_of_eq (norm_pow x 2)
  refine (((hi.mul hj).mul hpow).congr' ?_ EventuallyEq.rfl).congr_right ?_
  · filter_upwards [hc.tendsto.eventually
      (lt_mem_nhds (show (0 : ℝ) < (1 + 0) ^ 2 by norm_num))] with x hx
    change ((1 + x) ^ 2)⁻¹ * (3 + 2 * x) * x ^ 2 = _
    calc
      _ = ((3 + 2 * x) * x ^ 2) / (1 + x) ^ 2 := by rw [div_eq_mul_inv]; ring
      _ = _ := by
        rw [div_eq_iff hx.ne', sub_mul, inv_mul_cancel₀ hx.ne']
        ring
  · intro x
    ring

variable {ι : Type*} [Fintype ι]

private theorem weaken_to_first {E : Type*} [NormedAddCommGroup E] :
    (fun q : E => ‖q‖ ^ 2) =O[𝓝 0] (fun q => ‖q‖) := by
  simpa only [pow_one] using (weaken_order (E := E) (by decide : 1 ≤ 2))

private theorem coordinate_order (i : ι) :
    (fun q : ι → ℝ => q i) =O[𝓝 0] (fun q => ‖q‖) :=
  IsBigO.of_norm_le fun q => norm_le_pi_norm q i

private theorem sqrt_coord_second (i : ι) :
    (fun q : ι → ℝ => height (q i) - (1 - q i / 2 - q i ^ 2 / 8))
      =O[𝓝 0] (fun q => ‖q‖ ^ 3) :=
  by
    have ht : Tendsto (fun q : ι → ℝ => q i) (𝓝 0) (𝓝 0) := (continuous_apply i).tendsto 0
    have hh := sqrt_second.comp_tendsto ht
    exact hh.trans (by simpa only [Function.comp_def] using (coordinate_order i).norm_left.pow 3)

private theorem sqrt_coord_first (i : ι) :
    (fun q : ι → ℝ => height (q i) - (1 - q i / 2)) =O[𝓝 0] (fun q => ‖q‖ ^ 2) := by
  refine (((sqrt_coord_second i).trans (weaken_order (by decide : 2 ≤ 3))).sub
    (((coordinate_order i).pow 2).const_mul_left (1 / 8 : ℝ))).congr_left ?_
  intro q
  ring

theorem bond_inverse_second (i j : ι) :
    (fun q : ι → ℝ => ((height (q i) + height (q j)) ^ 2)⁻¹ -
      (1 / 4 + (q i + q j) / 8)) =O[𝓝 0] (fun q => ‖q‖ ^ 2) := by
  let m (q : ι → ℝ) := (height (q i) + height (q j)) / 2 - 1
  let a (q : ι → ℝ) := -(q i + q j) / 4
  have ha : a =O[𝓝 0] (fun q => ‖q‖) := by
    refine (((coordinate_order i).add (coordinate_order j)).const_mul_left (-1 / 4 : ℝ))
      |>.congr_left ?_
    intro q
    dsimp [a]
    ring
  have hma : (fun q => m q - a q) =O[𝓝 0] (fun q => ‖q‖ ^ 2) := by
    refine (((sqrt_coord_first i).add (sqrt_coord_first j)).const_mul_left (1 / 2 : ℝ))
      |>.congr_left ?_
    intro q
    dsimp [m, a]
    ring
  have hm : m =O[𝓝 0] (fun q => ‖q‖) :=
    ((hma.trans (weaken_to_first)).add ha).congr_left fun q => sub_add_cancel _ _
  have ht : Tendsto m (𝓝 0) (𝓝 0) := by
    have hc : Continuous m := by unfold m height; fun_prop
    simpa [m, height] using hc.tendsto (0 : ι → ℝ)
  have h := (inv_square_first.comp_tendsto ht).trans
    (by simpa only [Function.comp_def] using hm.norm_left.pow 2)
  refine (((h.sub (hma.const_mul_left 2)).const_mul_left (1 / 4 : ℝ))).congr_left ?_
  intro q
  dsimp [Function.comp, m, a]
  have he : 1 + ((height (q i) + height (q j)) / 2 - 1) =
      (height (q i) + height (q j)) / 2 := by ring
  rw [he, div_pow, inv_div]
  ring

@[expose] def heightMean (q : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, height (q i)

private theorem mean_second [Nonempty ι] :
    (fun q : ι → ℝ => heightMean q - 1 -
      (-(Fintype.card ι : ℝ)⁻¹ / 2 * (∑ i, q i) -
      (Fintype.card ι : ℝ)⁻¹ / 8 * ∑ i, q i ^ 2)) =O[𝓝 0] (fun q => ‖q‖ ^ 3) := by
  have h := IsBigO.fun_sum (s := (univ : Finset ι)) fun i _ => sqrt_coord_second i
  refine (h.const_mul_left (Fintype.card ι : ℝ)⁻¹).congr_left ?_
  intro q
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp only [heightMean, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    div_eq_mul_inv, ← sum_mul, mul_sub]
  rw [mul_one, inv_mul_cancel₀ hc]
  ring

private theorem log_mean_second [Nonempty ι] :
    (fun q : ι → ℝ => Real.log (heightMean q) -
      (-(Fintype.card ι : ℝ)⁻¹ / 2 * (∑ i, q i) -
        (Fintype.card ι : ℝ)⁻¹ / 8 * (∑ i, q i ^ 2) -
        (((Fintype.card ι : ℝ)⁻¹ / 2) * ∑ i, q i) ^ 2 / 2)) =O[𝓝 0] (fun q => ‖q‖ ^ 3) := by
  let v : ℝ := Fintype.card ι
  let m (q : ι → ℝ) := heightMean q - 1
  let a (q : ι → ℝ) := -v⁻¹ / 2 * ∑ i, q i
  let b (q : ι → ℝ) := -v⁻¹ / 8 * ∑ i, q i ^ 2
  have ha : a =O[𝓝 0] (fun q => ‖q‖) :=
    (IsBigO.fun_sum (s := (univ : Finset ι)) fun i _ => coordinate_order i).const_mul_left _
  have hb : b =O[𝓝 0] (fun q => ‖q‖ ^ 2) :=
    (IsBigO.fun_sum (s := (univ : Finset ι)) fun i _ => (coordinate_order i).pow 2).const_mul_left _
  have hr : (fun q => m q - (a q + b q)) =O[𝓝 0] (fun q => ‖q‖ ^ 3) := by
    refine (mean_second (ι := ι)).congr_left fun q => ?_
    dsimp [m, a, b, v]
    ring
  have he : (fun q => m q - a q) =O[𝓝 0] (fun q => ‖q‖ ^ 2) :=
    ((hr.trans (weaken_order (by decide : 2 ≤ 3))).add hb).congr_left fun _ => by ring
  have hm : m =O[𝓝 0] (fun q => ‖q‖) :=
    ((he.trans (weaken_to_first)).add ha).congr_left fun _ => by ring
  have ht : Tendsto m (𝓝 0) (𝓝 0) := by
    have hc : Continuous m := by unfold m heightMean height; fun_prop
    have hv : (Fintype.card ι : ℝ) ≠ 0 := by positivity
    simpa [m, heightMean, height, hv] using hc.tendsto (0 : ι → ℝ)
  have hlog := (log_second.comp_tendsto ht).trans
    (by simpa only [Function.comp_def] using hm.norm_left.pow 3)
  have hsq := (he.mul (hm.add ha)).congr_right (g₂ := fun q => ‖q‖ ^ 3) fun _ => by ring
  refine ((hlog.add hr).sub (hsq.const_mul_left (1 / 2 : ℝ))).congr_left ?_
  intro q
  simp only [Function.comp, m, a, b, v, add_sub_cancel]
  ring

@[expose] def logArea (d : ℕ) (q : ι → ℝ) : ℝ :=
  -(∑ i, Real.log (1 - q i)) / 2 + d * Real.log (heightMean q)

theorem log_area_second [Nonempty ι] (d : ℕ) :
    let v : ℝ := Fintype.card ι
    (fun q : ι → ℝ => logArea d q -
      ((1 - d / v) / 2 * (∑ i, q i) +
        ((1 / 4 - d / (8 * v)) * (∑ i, q i ^ 2) -
          d / (8 * v ^ 2) * (∑ i, q i) ^ 2))) =O[𝓝 0] (fun q => ‖q‖ ^ 3) := by
  dsimp only
  have h (i : ι) : (fun q : ι → ℝ => Real.log (1 - q i) - (-q i - q i ^ 2 / 2))
      =O[𝓝 0] (fun q => ‖q‖ ^ 3) := by
    have hc : Continuous (fun q : ι → ℝ => -q i) := by fun_prop
    have ht : Tendsto (fun q : ι → ℝ => -q i) (𝓝 0) (𝓝 0) := by
      simpa only [Pi.zero_apply, neg_zero] using hc.tendsto (0 : ι → ℝ)
    have hh := log_second.comp_tendsto ht
    have hp : (fun q : ι → ℝ => ‖-q i‖ ^ 3) =O[𝓝 0] (fun q => ‖q‖ ^ 3) := by
      exact IsBigO.of_norm_le fun q => by
        rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm q i) _
    refine (hh.trans (by simpa only [Function.comp_def] using hp)).congr_left fun q => ?_
    simp [Function.comp, sub_eq_add_neg]
  have hsum := IsBigO.fun_sum (s := (univ : Finset ι)) fun i _ => h i
  refine ((hsum.const_mul_left (-1 / 2 : ℝ)).add
    ((log_mean_second (ι := ι)).const_mul_left (d : ℝ))).congr_left ?_
  intro q
  simp only [logArea, sum_sub_distrib, sum_neg_distrib, div_eq_mul_inv, ← sum_mul]
  ring

end

end SigmaModel.DriftMicroDensity
