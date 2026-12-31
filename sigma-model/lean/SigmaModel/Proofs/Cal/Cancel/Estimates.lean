module

public import SigmaModel.Statements.Cal.Cancel
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Estimates for `CalCancel`, the bad patches of l.cal.cancel, P2:L4878-4884 and L4963-4971

The logarithmic thresholds, the comparison of the strengths across the lag, the `Lp` bound of
a function which is small off a set of small probability, and the probability that one of the
bonds of a patch is long.
-/

public section

namespace SigmaModel.CalCancel

open MeasureTheory Filter
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal NNReal Topology

/-- The square of the logarithmic scale is eventually below every multiple of the strength. -/
theorem eventually_logScale_sq_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop, (1+logScale b)^2 ≤ c*b := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 2 / (1*x + (-2))) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 2 one_ne_zero
  have h2 : Tendsto (fun b : ℝ => 2+b) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  have h3 := (h1.comp h2).eventually_le_const (show (0 : ℝ) < c/4 by positivity)
  filter_upwards [h3, eventually_gt_atTop 0, eventually_ge_atTop (4/c)] with b hb hb0 hbc
  have e : 1*(2+b) + (-2) = b := by ring
  rw [Function.comp_apply, e, div_le_iff₀ hb0] at hb
  have h4 : 4 ≤ c*b := by
    rw [div_le_iff₀ hc] at hbc
    linarith
  unfold logScale
  nlinarith [sq_nonneg (Real.log (2+b) - 1)]

/-- Across a lag which is short compared with the strength, the strength drops by at most a
fixed factor. The two comparisons are those of the clock with the depth, P2:L2958-2971. -/
theorem strength_across {H CL b b₁ : ℝ} {m h : ℕ} (hCL : 0 < CL)
    (hb : b ≤ CL*(H+((m+h : ℕ) : ℝ))) (hb₁ : (H+(m : ℝ))/CL ≤ b₁)
    (hh : CL*(h : ℝ) ≤ b/2) : b/(4*CL^2) ≤ b₁ := by
  rw [div_le_iff₀ hCL] at hb₁
  push_cast at hb
  have h1 : CL*(H+(m : ℝ)) ≤ CL*(b₁*CL) := mul_le_mul_of_nonneg_left hb₁ hCL.le
  have h2 : 0 ≤ (h : ℝ) := Nat.cast_nonneg _
  have h3 : 0 ≤ CL*(h : ℝ) := mul_nonneg hCL.le h2
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- The noise at a strength which is at least a fixed fraction of `b`. -/
theorem spinNoise_le {CL b b₁ : ℝ} (hCL : 0 < CL) (hb : 0 < b) (h : b/(4*CL^2) ≤ b₁) :
    spinNoise b₁ ≤ 2*CL/Real.sqrt b := by
  have h1 : Real.sqrt b/(2*CL) ≤ Real.sqrt b₁ := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, Real.sq_sqrt hb.le, show (2*CL)^2 = 4*CL^2 by ring]
    exact h
  have h2 : 0 < Real.sqrt b/(2*CL) := div_pos (Real.sqrt_pos.mpr hb) (by positivity)
  refine (inv_anti₀ h2 h1).trans_eq ?_
  rw [inv_div]

/-- A function bounded by `A` off a set and by `A+B` everywhere. -/
theorem eLpNorm_le_of_small_set {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Ω → F}
    (hf : AEStronglyMeasurable f ν) {S : Set Ω} (hS : MeasurableSet S) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hgood : ∀ᵐ x ∂ν, x ∉ S → ‖f x‖ ≤ A)
    (hall : ∀ᵐ x ∂ν, ‖f x‖ ≤ B) :
    eLpNorm f p ν ≤ ENNReal.ofReal A + ENNReal.ofReal B * ν S ^ (1/p.toReal) := by
  have h1 : ∀ᵐ x ∂ν, ‖f x‖ ≤ ((fun _ : Ω => A) + S.indicator (fun _ => B)) x := by
    filter_upwards [hgood, hall] with x h1 h2
    by_cases hx : x ∈ S
    · rw [Pi.add_apply, Set.indicator_of_mem hx]
      linarith
    · rw [Pi.add_apply, Set.indicator_of_notMem hx, add_zero]
      exact h1 hx
  refine (eLpNorm_mono_ae_real hf h1).trans ?_
  refine (eLpNorm_add_le hp).trans (add_le_add ?_ ?_)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero ν), measure_univ,
      ENNReal.one_rpow, mul_one, Real.enorm_of_nonneg hA]
  · refine (eLpNorm_indicator_const_le _ _ hS.nullMeasurableSet).trans_eq ?_
    rw [Real.enorm_of_nonneg hB]

/-- The chord of a bond is measurable in the field. -/
theorem measurable_chord {n R : ℕ} (e : Bond R) :
    Measurable (fun V : Config (Site R R) n => chord V e) := by
  unfold chord
  fun_prop

/-- Unit spins give chords at most two. -/
theorem chord_le_two {n R : ℕ} (V : Config (Site R R) n) (e : Bond R) : ‖chord V e‖ ≤ 2 := by
  unfold chord
  rw [norm_norm]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ∀ x : Sph n, ‖(x : Amb n)‖ = 1 := fun x => by simp
  rw [h1, h1]
  norm_num

/-- Markov's inequality for one chord at the order `q`. -/
theorem measure_chord_ge_le {n R : ℕ} (ν : Measure (Config (Site R R) n))
    [IsProbabilityMeasure ν] (e : Bond R) {q : ℝ≥0} (hq : 1 ≤ q) {M t : ℝ} (ht : 0 < t)
    (hM : euclidLp ν q (fun V => chord V e) ≤ M) :
    ν {V : Config (Site R R) n | t ≤ chord V e} ≤ ENNReal.ofReal ((M/t)^(q : ℝ)) := by
  have hq0 : (q : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le hq).ne'
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg.trans hM
  have hmem : MemLp (fun V => chord V e) (q : ℝ≥0∞) ν :=
    MemLp.of_bound (measurable_chord e).aestronglyMeasurable 2
      (Eventually.of_forall fun V => chord_le_two V e)
  have hnorm : eLpNorm (fun V => chord V e) (q : ℝ≥0∞) ν ≤ ENNReal.ofReal M :=
    (ENNReal.le_ofReal_iff_toReal_le hmem.eLpNorm_ne_top hM0).mpr hM
  have hset : {V : Config (Site R R) n | t ≤ chord V e} =
      {V : Config (Site R R) n | ENNReal.ofReal t ≤ ‖chord V e‖ₑ} := by
    ext V
    have h : 0 ≤ chord V e := norm_nonneg _
    simp only [Set.mem_ofPred_eq]
    rw [Real.enorm_of_nonneg h, ENNReal.ofReal_le_ofReal_iff h]
  rw [hset]
  refine (meas_ge_le_mul_pow_eLpNorm_enorm ν hq0 ENNReal.coe_ne_top
    (ENNReal.ofReal_pos.mpr ht).ne' (by simp)).trans ?_
  rw [ENNReal.coe_toReal]
  refine (mul_le_mul_right (ENNReal.rpow_le_rpow hnorm q.coe_nonneg) _).trans_eq ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ q.coe_nonneg, mul_comm, ← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos ht,
    ENNReal.ofReal_rpow_of_nonneg (div_nonneg hM0 ht.le) q.coe_nonneg]

/-- A square of radius `m` has at most `(2m+1)²` sites. -/
theorem card_ball_le {R : ℕ} (x : Site R R) (m : ℕ) : (Compact.ball x m).card ≤ (2*m+1)^2 := by
  unfold Compact.ball SigmaModel.square
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range, sq]

/-- The union bound over the bonds which start in a patch. -/
theorem measure_long_bond_le {n R : ℕ} [NeZero R] (ν : Measure (Config (Site R R) n))
    [IsProbabilityMeasure ν] (x : Site R R) (m : ℕ) {q : ℝ≥0} (hq : 1 ≤ q) {M t : ℝ}
    (ht : 0 < t) (hM : ∀ e : Bond R, euclidLp ν q (fun V => chord V e) ≤ M) :
    ν (⋃ e ∈ Compact.ball x m ×ˢ (Finset.univ : Finset (Fin 2)),
      {V : Config (Site R R) n | t ≤ chord V e}) ≤
      ENNReal.ofReal (2*(2*(m : ℝ)+1)^2 * (M/t)^(q : ℝ)) := by
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg.trans (hM (x, 0))
  have h0 : 0 ≤ (M/t)^(q : ℝ) := Real.rpow_nonneg (div_nonneg hM0 ht.le) _
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun e _ => measure_chord_ge_le ν e hq ht (hM e)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ h0)
  have h1 : (Compact.ball x m ×ˢ (Finset.univ : Finset (Fin 2))).card ≤ 2*(2*m+1)^2 := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul_left 2 (card_ball_le x m)
  exact_mod_cast h1

/-- The count of the bonds of a logarithmic patch times the Markov factor at a high order. -/
theorem patch_probability_le {m₁ K b N p : ℝ} {q : ℝ≥0} (hm₁ : 0 < m₁) (hK : 0 ≤ K)
    (hb : 1 ≤ b) (hq : (q : ℝ) = 4*(N*p+1)) (hlog : (1+logScale b)^2 ≤ 1*b) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ K*b^(-(1/4 : ℝ))) :
    2*(2*(⌈m₁*logScale b⌉₊ : ℝ)+1)^2 * r^(q : ℝ) ≤
      (2*(2*m₁+3)^2*K^(q : ℝ)) * b^(-(N*p)) := by
  have hb0 : 0 < b := by linarith
  have hl : 0 ≤ logScale b := Real.log_nonneg (by linarith)
  have hm : (⌈m₁*logScale b⌉₊ : ℝ) ≤ m₁*logScale b + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hm₁.le hl)).le
  have h1 : 2*(⌈m₁*logScale b⌉₊ : ℝ)+1 ≤ (2*m₁+3)*(1+logScale b) := by
    nlinarith [mul_nonneg hm₁.le hl]
  have h2 : (2*(⌈m₁*logScale b⌉₊ : ℝ)+1)^2 ≤ (2*m₁+3)^2*b := by
    refine (pow_le_pow_left₀ (by positivity) h1 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have h3 : r^(q : ℝ) ≤ K^(q : ℝ) * b^(-(N*p)-1) := by
    refine (Real.rpow_le_rpow hr0 hr q.coe_nonneg).trans_eq ?_
    rw [Real.mul_rpow hK (Real.rpow_nonneg hb0.le _), ← Real.rpow_mul hb0.le, hq]
    congr 2
    ring
  calc 2*(2*(⌈m₁*logScale b⌉₊ : ℝ)+1)^2 * r^(q : ℝ)
      ≤ 2*((2*m₁+3)^2*b) * (K^(q : ℝ) * b^(-(N*p)-1)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) h3
          (Real.rpow_nonneg hr0 _) (by positivity)
    _ = (2*(2*m₁+3)^2*K^(q : ℝ)) * b^(-(N*p)) := by
        rw [Real.rpow_sub_one hb0.ne']
        field_simp

end SigmaModel.CalCancel
