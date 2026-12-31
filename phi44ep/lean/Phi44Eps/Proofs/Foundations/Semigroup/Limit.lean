module

public import Phi44Eps.Proofs.Foundations.Semigroup.Yosida
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The semigroup of a family of resolvents

The limit `yosidaLimit R` of the Yosida approximation is a strongly continuous semigroup of contractions. It is the limit of the powers `(R (k/t))^k`, and `R κ` is its Laplace transform (paper, lines 5831,
6126–6177). If the operators `R κ` are symmetric, then so is the semigroup.
-/

public section

open NormedSpace Set Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace Phi44Eps.Proofs.Semigroup.IsResolventFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {R : ℝ → E →L[ℝ] E} (hR : IsResolventFamily R)

include hR

theorem yosidaLimit_zero (f : E) : yosidaLimit R 0 f = f :=
  tendsto_nhds_unique (hR.tendsto_yosidaLimit le_rfl f) (by simp)

theorem norm_yosidaLimit_sub_le {t : ℝ} (ht : 0 ≤ t) (f g : E) : ‖yosidaLimit R t f - yosidaLimit R t g‖ ≤ ‖f - g‖ := by
  refine le_of_tendsto ((hR.tendsto_yosidaLimit ht f).sub (hR.tendsto_yosidaLimit ht g)).norm ((eventually_gt_atTop 0).mono fun l hl => ?_)
  rw [← map_sub]
  exact hR.exp_apply_le hl ht _

theorem norm_yosidaLimit_le {t : ℝ} (ht : 0 ≤ t) (f : E) : ‖yosidaLimit R t f‖ ≤ ‖f‖ :=
  le_of_tendsto (hR.tendsto_yosidaLimit ht f).norm ((eventually_gt_atTop 0).mono fun _ hl => hR.exp_apply_le hl ht _)

/-- Contractions applied to a convergent family. -/
private theorem tendsto_exp_apply {t : ℝ} (ht : 0 ≤ t) {v : ℝ → E} {f : E} (hv : Tendsto v atTop (𝓝 f)) :
    Tendsto (fun l : ℝ => exp (t • yosida R l) (v l)) atTop (𝓝 (yosidaLimit R t f)) := by
  have h : Tendsto (fun l : ℝ => exp (t • yosida R l) (v l - f)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun l hl => hR.exp_apply_le hl ht _) ?_
    simpa using (hv.sub_const f).norm
  simpa using h.add (hR.tendsto_yosidaLimit ht f)

theorem yosidaLimit_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : E) : yosidaLimit R (s + t) f = yosidaLimit R s (yosidaLimit R t f) := by
  refine tendsto_nhds_unique (hR.tendsto_yosidaLimit (add_nonneg hs ht) f) ((hR.tendsto_exp_apply hs (hR.tendsto_yosidaLimit ht f)).congr fun l => ?_)
  rw [add_smul, exp_add_eq_mul (((Commute.refl _).smul_left _).smul_right _)]
  rfl

/-- The exponential formula. -/
theorem tendsto_pow {t : ℝ} (ht : 0 < t) (f : E) : Tendsto (fun k : ℕ => (R (k / t) ^ k) f) atTop (𝓝 (yosidaLimit R t f)) := by
  have hk (k : ℕ) (hk : 0 < k) : 0 < (k : ℝ) / t := div_pos (Nat.cast_pos.2 hk) ht
  have key (y : E) (k : ℕ) (h : 0 < k) : ‖(R (k / t) ^ k) (R 1 (R 1 y)) - exp (t • yosida R (k / t)) (R 1 (R 1 y))‖ ≤ 4 * ‖y‖ * t ^ 2 / k := by
    have hk₀ : (0 : ℝ) < k := Nat.cast_pos.2 h
    have h₁ := norm_exp_sub_pow_le (hR.norm_le _ (hk k h)) (R 1 (R 1 y)) k
    have h₂ : t • yosida R (k / t) = (k : ℝ) • (R (k / t) - 1) := by
      rw [yosida, smul_smul, mul_div_cancel₀ _ ht.ne']
    have h₃ : (R (k / t) - 1) ((R (k / t) - 1) (R 1 (R 1 y))) = (t / k * (t / k)) • yosida R (k / t) (yosida R (k / t) (R 1 (R 1 y))) := by
      have : t / k * (t / k) * (k / t * (k / t)) = 1 := by field_simp
      simp only [yosida, smul_apply, map_smul, smul_smul]
      rw [this, one_smul]
    rw [norm_sub_rev, h₂]
    refine h₁.trans ?_
    rw [h₃, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (k : ℝ) * (t / k * (t / k) * (4 * ‖y‖)) := by
          gcongr
          exact hR.norm_yosida_sq_le (hk k h) y
      _ = _ := by field_simp
  have hpow (k : ℕ) (h : 0 < k) (x : E) : ‖(R (k / t) ^ k) x‖ ≤ ‖x‖ := by
    have (n : ℕ) : ‖(R (k / t) ^ n) x‖ ≤ ‖x‖ := by
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [pow_succ']
        exact (hR.apply_le (hk k h) _).trans ih
    exact this k
  have hT := (hR.tendsto_yosidaLimit ht.le f).comp (tendsto_natCast_atTop_atTop.atTop_div_const ht)
  suffices h : Tendsto (fun k : ℕ => (R (k / t) ^ k) f - exp (t • yosida R (k / t)) f) atTop (𝓝 0) by simpa using h.add hT
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨y, hy⟩ := hR.exists_near f (δ := δ / 4) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * ‖y‖ * t ^ 2 / δ)
  refine ⟨N + 1, fun k h => ?_⟩
  have h₀ : 0 < k := (Nat.succ_pos N).trans_le h
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.2 h₀
  have h₁ : 4 * ‖y‖ * t ^ 2 / k < δ / 2 := by
    have : (N : ℝ) ≤ k := Nat.cast_le.2 ((Nat.le_succ N).trans h)
    have h₂ := (div_lt_iff₀ hδ).1 (hN.trans_le this)
    rw [div_lt_iff₀ hk₀]
    linarith only [h₂]
  have e : (R (k / t) ^ k) f - exp (t • yosida R (k / t)) f = (R (k / t) ^ k) (f - R 1 (R 1 y))
      + ((R (k / t) ^ k) (R 1 (R 1 y)) - exp (t • yosida R (k / t)) (R 1 (R 1 y))) - exp (t • yosida R (k / t)) (f - R 1 (R 1 y)) := by
    rw [map_sub, map_sub]
    abel
  rw [dist_zero_right, e]
  have h₃ := (norm_sub_le ((R (k / t) ^ k) (f - R 1 (R 1 y)) + ((R (k / t) ^ k) (R 1 (R 1 y)) - exp (t • yosida R (k / t)) (R 1 (R 1 y)))) (exp (t • yosida R (k / t)) (f - R 1 (R 1 y)))).trans
    (add_le_add_left (norm_add_le _ _) _)
  linarith only [h₁, h₃, key y k h₀, hpow k h₀ (f - R 1 (R 1 y)), hR.exp_apply_le (hk k h₀) ht.le (f - R 1 (R 1 y)), hy]

private theorem norm_yosidaLimit_sub_self_le {t : ℝ} (ht : 0 ≤ t) (z : E) : ‖yosidaLimit R t (R 1 z) - R 1 z‖ ≤ t * (2 * ‖z‖) :=
  le_of_tendsto ((hR.tendsto_yosidaLimit ht _).sub_const _).norm ((eventually_gt_atTop 0).mono fun _ hl =>
    (norm_exp_sub_self_le (fun _ hs => hR.norm_exp_le hl hs) ht _).trans (mul_le_mul_of_nonneg_left (hR.norm_yosida_apply_le hl z) ht))

private theorem norm_yosidaLimit_time_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (z : E) : ‖yosidaLimit R t (R 1 z) - yosidaLimit R s (R 1 z)‖ ≤ (t - s) * (2 * ‖z‖) := by
  have h := hR.yosidaLimit_add hs (sub_nonneg.2 hst) (R 1 z)
  rw [add_sub_cancel] at h
  rw [h]
  exact (hR.norm_yosidaLimit_sub_le hs _ _).trans (hR.norm_yosidaLimit_sub_self_le (sub_nonneg.2 hst) z)

/-- Strong continuity. -/
theorem continuousOn_yosidaLimit (f : E) : ContinuousOn (fun t => yosidaLimit R t f) (Ici 0) := by
  refine continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_
  obtain ⟨δ, hδ, hu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨y, hy⟩ := hR.exists_near f hδ
  refine ⟨fun t => yosidaLimit R t (R 1 (R 1 y)), ?_, fun t ht => hu ?_⟩
  · refine (LipschitzOnWith.of_dist_le_mul (K := (2 * ‖R 1 y‖).toNNReal) fun s hs t ht => ?_).continuousOn
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by positivity), mul_comm]
    rcases le_total s t with h | h
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
      exact hR.norm_yosidaLimit_time_le hs h _
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact hR.norm_yosidaLimit_time_le ht h _
  · rw [dist_eq_norm]
    exact (hR.norm_yosidaLimit_sub_le ht _ _).trans_lt hy

private theorem integral_exp {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) (g : E) : ∫ t in Ioi (0 : ℝ), Real.exp (-κ * t) • exp (t • yosida R l) (κ • g - yosida R l g) = g := by
  let G : ℝ → E := fun t => -(Real.exp (-κ * t) • exp (t • yosida R l) g)
  have hd (t : ℝ) : HasDerivAt G (Real.exp (-κ * t) • exp (t • yosida R l) (κ • g - yosida R l g)) t := by
    have h₁ : HasDerivAt (fun t : ℝ => Real.exp (-κ * t)) (Real.exp (-κ * t) * (-κ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-κ)).exp
    refine (h₁.smul (hasDerivAt_exp_apply (yosida R l) g t)).neg.congr_deriv ?_
    rw [map_sub, map_smul, smul_sub, mul_neg, neg_smul, mul_smul]
    abel
  have hc : Continuous fun t : ℝ => exp (t • yosida R l) (κ • g - yosida R l g) := continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_apply (yosida R l) _ t).continuousAt
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-κ * t) • exp (t • yosida R l) (κ • g - yosida R l g)) (Ioi 0) := by
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hκ).mul_const ‖κ • g - yosida R l g‖) (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hR.exp_apply_le hl (le_of_lt ht) _) (Real.exp_pos _).le
  have ht : Tendsto G atTop (𝓝 0) := by
    have h₁ : Tendsto (fun t : ℝ => Real.exp (-κ * t) * ‖g‖) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)).mul_const ‖g‖
      simpa [Function.comp_def] using this
    refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => ?_) h₁
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hR.exp_apply_le hl ht _) (Real.exp_pos _).le
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hd 0).continuousAt.continuousWithinAt (fun t _ => hd t) hi ht]
  simp [G]

/-- The resolvent is the Laplace transform of the semigroup. -/
theorem resolvent_eq_integral {κ : ℝ} (hκ : 0 < κ) (f : E) : R κ f = ∫ t in Ioi (0 : ℝ), (κ * Real.exp (-κ * t)) • yosidaLimit R t f := by
  let v : ℝ → E := fun l => κ • R κ f - yosida R l (R κ f)
  have hv : Tendsto v atTop (𝓝 (κ • f)) := by
    have h₁ : Tendsto (fun l : ℝ => κ • R κ f - R l (yosida R κ f)) atTop (𝓝 (κ • R κ f - yosida R κ f)) := tendsto_const_nhds.sub (hR.tendsto_resolvent _)
    have h₂ : κ • R κ f - yosida R κ f = κ • f := by
      simp only [yosida, smul_apply, sub_apply, one_apply_eq_self, smul_sub]
      abel
    rw [h₂] at h₁
    refine h₁.congr' ((eventually_gt_atTop 0).mono fun l hl => ?_)
    simp only [v, hR.yosida_resolvent hκ hl]
  have hb : ∀ᶠ l : ℝ in atTop, ‖v l‖ ≤ ‖κ • f‖ + 1 := (hv.norm.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
  have key : Tendsto (fun l : ℝ => ∫ t in Ioi (0 : ℝ), Real.exp (-κ * t) • exp (t • yosida R l) (v l)) atTop (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-κ * t) • yosidaLimit R t (κ • f))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => Real.exp (-κ * t) * (‖κ • f‖ + 1)) (Eventually.of_forall fun l => ?_) ?_ ((exp_neg_integrableOn_Ioi 0 hκ).mul_const _) ?_
    · have hc : Continuous fun t : ℝ => exp (t • yosida R l) (v l) := continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_apply (yosida R l) _ t).continuousAt
      fun_prop
    · filter_upwards [hb, eventually_gt_atTop 0] with l h hl
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left ((hR.exp_apply_le hl (le_of_lt ht) _).trans h) (Real.exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hR.tendsto_exp_apply (le_of_lt ht) hv).const_smul _
  have h₁ : R κ f = ∫ t in Ioi (0 : ℝ), Real.exp (-κ * t) • yosidaLimit R t (κ • f) :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun l hl => (hR.integral_exp hκ hl (R κ f)).symm)) key
  rw [h₁]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have h₂ : yosidaLimit R t (κ • f) = κ • yosidaLimit R t f := by
    refine tendsto_nhds_unique (hR.tendsto_yosidaLimit (le_of_lt ht) _) (((hR.tendsto_yosidaLimit (le_of_lt ht) f).const_smul κ).congr fun l => ?_)
    rw [map_smul]
  simp only [h₂, smul_smul, mul_comm]

omit hR in
/-- The semigroup of a family of symmetric resolvents is symmetric. -/
theorem inner_yosidaLimit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {R : ℝ → H →L[ℝ] H} (hR : IsResolventFamily R)
    (hs : ∀ κ, 0 < κ → ∀ f h : H, ⟪h, R κ f⟫_ℝ = ⟪R κ h, f⟫_ℝ) {t : ℝ} (ht : 0 < t) (f h : H) : ⟪h, yosidaLimit R t f⟫_ℝ = ⟪yosidaLimit R t h, f⟫_ℝ := by
  refine tendsto_nhds_unique ((tendsto_const_nhds (x := h)).inner (hR.tendsto_pow ht f)) (((hR.tendsto_pow ht h).inner (tendsto_const_nhds (x := f))).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with k hk
  have h₀ : 0 < (k : ℝ) / t := div_pos (Nat.cast_pos.2 hk) ht
  have (n : ℕ) : ∀ f h : H, ⟪(R (k / t) ^ n) h, f⟫_ℝ = ⟪h, (R (k / t) ^ n) f⟫_ℝ := by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro f h
      rw [pow_succ, mul_apply_eq_comp, ih, ← hs _ h₀, ← mul_apply_eq_comp, ← pow_succ', pow_succ]
  exact this k f h

end Phi44Eps.Proofs.Semigroup.IsResolventFamily
