module

public import Phi44Eps.Proofs.S1112.Covariance.Lattice
import Phi44Eps.Proofs.Foundations.InteractionWeight.Weight
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Lattice sums with the weight `|x|^{α-3}`

Paper `paper/phi44eps.tex`, lines 3893–3899. For a bounded function `F` with bounded support that is continuous almost everywhere, `R^{-α} ∑ₓ |x|^{α-3} F(x/R)` converges to `∫ |v|^{α-3} F(v) dv`
(`tendsto_radial`): the sum is the integral of a step function, and `|x/R|^{α-3} ≤ 2^{3-α} |v|^{α-3}` on the cell of `x ≠ 0`. A weight that is at most `η |x|^{α-3}` at large `x` has sums that are at most
`η ∫ |v|^{α-3} |F(v)| dv` in the limit (`eventually_small`).
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LimitCov

variable {a : ℝ} {F : Space → ℝ}

/-- A bounded function with bounded support that is continuous almost everywhere. -/
structure IsWeightFn (F : Space → ℝ) (M A : ℝ) : Prop where
  nonneg : 0 ≤ A
  bound : ∀ v, |F v| ≤ M
  zero : ∀ v : Space, A < ‖v‖ → F v = 0
  meas : Measurable F
  cont : ∀ᵐ v : Space, ContinuousAt F v

theorem isWeightFn_of_isCc (hF : IsCc F) : ∃ M A : ℝ, IsWeightFn F M A := by
  obtain ⟨A, h0, hA⟩ := exists_radius hF
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, ‖F x‖ ≤ M := hF.1.bounded_above_of_compact_support hF.2
  exact ⟨M, A, h0, hM, hA, hF.1.measurable, ae_of_all _ fun v => hF.1.continuousAt⟩

theorem IsWeightFn.abs {M A : ℝ} (h : IsWeightFn F M A) : IsWeightFn (fun v => |F v|) M A :=
  ⟨h.nonneg, fun v => by rw [abs_abs]; exact h.bound v, fun v hv => by rw [h.zero v hv, abs_zero], continuous_abs.measurable.comp h.meas, h.cont.mono fun _ hv => hv.abs⟩

theorem isWeightFn_ball {r : ℝ} (hr : 0 ≤ r) : IsWeightFn ((Metric.closedBall (0 : Space) r).indicator fun _ => 1) 1 r where
  nonneg := hr
  bound v := by
    by_cases h : v ∈ Metric.closedBall (0 : Space) r <;> simp [h]
  zero v hv := Set.indicator_of_notMem (by simpa using hv) _
  meas := measurable_const.indicator Metric.isClosed_closedBall.measurableSet
  cont := by
    have h : volume (frontier (Metric.closedBall (0 : Space) r)) = 0 := by
      refine measure_mono_null Metric.frontier_closedBall_subset_sphere ?_
      exact Measure.addHaar_sphere volume (0 : Space) r
    filter_upwards [compl_mem_ae_iff.2 h] with v hv
    by_cases h1 : v ∈ interior (Metric.closedBall (0 : Space) r)
    · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [mem_interior_iff_mem_nhds.1 h1] with y hy
      rw [Set.indicator_of_mem hy]
    · have h2 : v ∉ Metric.closedBall (0 : Space) r := fun h3 => hv ⟨subset_closure h3, h1⟩
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds h2] with y hy
      rw [Set.indicator_of_notMem hy]

theorem integrableOn_radial (ha : 0 < a) (r : ℝ) : IntegrableOn (fun v : Space => ‖v‖ ^ (a - 3)) (Metric.ball 0 r) := by
  refine (integrableOn_fun_norm_addHaar volume (f := fun y : ℝ => y ^ (a - 3))).2 ?_
  have h : IntegrableOn (fun y : ℝ => y ^ (a - 1)) (Set.Ioo 0 r) := by
    rcases le_or_gt r 0 with h0 | h0
    · rw [Set.Ioo_eq_empty (not_lt.2 h0)]
      exact integrableOn_empty
    · exact (intervalIntegral.integrableOn_Ioo_rpow_iff h0).2 (by linarith)
  refine h.congr_fun (fun y hy => ?_) measurableSet_Ioo
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  rw [← Real.rpow_natCast, ← Real.rpow_add hy.1]
  congr 1
  push_cast
  ring

theorem IsWeightFn.integrable {M A : ℝ} (h : IsWeightFn F M A) (ha : 0 < a) : Integrable fun v : Space => ‖v‖ ^ (a - 3) * F v := by
  have h2 : IntegrableOn (fun v : Space => ‖v‖ ^ (a - 3) * M) (Metric.ball 0 (A + 1)) := Integrable.mul_const (integrableOn_radial ha (A + 1)) M
  have h1 := h2.integrable_indicator Metric.isOpen_ball.measurableSet
  refine h1.mono' ((measurable_norm.pow_const _).mul h.meas).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  by_cases hv : v ∈ Metric.ball (0 : Space) (A + 1)
  · rw [Set.indicator_of_mem hv, norm_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (h.bound v) (by positivity)
  · rw [Set.indicator_of_notMem hv, h.zero v, mul_zero, norm_zero]
    have : A + 1 ≤ ‖v‖ := by simpa using hv
    linarith

theorem norm_scaledSite {R : ℝ} (hR : 0 < R) (x : Site) : ‖scaledSite R x‖ = R⁻¹ * siteNorm x := by
  rw [scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, siteNorm]

theorem siteNorm_zero : siteNorm 0 = 0 := by
  have : siteToSpace 0 = 0 := by ext k; simp [siteToSpace]
  rw [siteNorm, this, norm_zero]

private theorem tendsto_nearest (v : Space) : Tendsto (fun R : ℝ => scaledSite R (nearest R v)) atTop (𝓝 v) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ tendsto_inv_atTop_zero)
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [norm_sub_rev]
  exact norm_sub_nearest_le hR v

/-- **Riemann sums with the weight `|x|^{a-3}`**, `0 < a < 3`. -/
theorem tendsto_radial (h0 : 0 < a) (h3 : a < 3) {M A : ℝ} (h : IsWeightFn F M A) :
    Tendsto (fun R : ℝ => R ^ (-a) * ∑' x : Site, siteNorm x ^ (a - 3) * F (scaledSite R x)) atTop (𝓝 (∫ v : Space, ‖v‖ ^ (a - 3) * F v)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h.bound 0)
  have hs : a - 3 < 0 := by linarith
  -- the sum is the integral of a step function
  have e {R : ℝ} (hR : 0 < R) : R ^ (-a) * ∑' x : Site, siteNorm x ^ (a - 3) * F (scaledSite R x) =
      ∫ v, ‖scaledSite R (nearest R v)‖ ^ (a - 3) * F (scaledSite R (nearest R v)) := by
    rw [(integral_nearest hR (G := fun x => ‖scaledSite R x‖ ^ (a - 3) * F (scaledSite R x)) (finite_support hR h.zero _)).2, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [norm_scaledSite hR, Real.mul_rpow (x := R⁻¹) (y := siteNorm x) (inv_nonneg.2 hR.le) (norm_nonneg _), Real.inv_rpow hR.le, ← Real.rpow_neg hR.le, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    congr 2
    rw [inv_pow, ← Real.rpow_natCast R 3, ← Real.rpow_neg hR.le, ← Real.rpow_add hR]
    congr 1
    push_cast
    ring
  have hb' : IntegrableOn (fun v : Space => ‖v‖ ^ (a - 3) * (2 ^ (3 - a) * M)) (Metric.ball 0 (A + 2)) := Integrable.mul_const (integrableOn_radial h0 (A + 2)) _
  have hb := hb'.integrable_indicator Metric.isOpen_ball.measurableSet
  refine Tendsto.congr' ((eventually_gt_atTop 0).mono fun R hR => (e hR).symm) ?_
  have hne : ∀ᵐ v : Space, v ≠ 0 := compl_mem_ae_iff.2 (measure_singleton (0 : Space))
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hb ?_
  · filter_upwards [eventually_gt_atTop 0] with R hR
    exact (integral_nearest hR (G := fun x => ‖scaledSite R x‖ ^ (a - 3) * F (scaledSite R x)) (finite_support hR h.zero _)).1.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with R hR
    have hR0 : 0 < R := one_pos.trans_le hR
    filter_upwards [hne] with v hv
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hd := norm_sub_nearest_le hR0 v
    have hd1 : ‖v‖ ≤ ‖scaledSite R (nearest R v)‖ + R⁻¹ := by linarith [norm_sub_norm_le v (scaledSite R (nearest R v))]
    have hR1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
    by_cases hA : A < ‖scaledSite R (nearest R v)‖
    · rw [h.zero _ hA, mul_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
    have hvA : v ∈ Metric.ball (0 : Space) (A + 2) := by
      rw [mem_ball_zero_iff]
      linarith [not_lt.1 hA]
    rw [Set.indicator_of_mem hvA, norm_mul, Real.norm_of_nonneg (by positivity), ← mul_assoc]
    refine mul_le_mul ?_ (h.bound _) (norm_nonneg _) (by positivity)
    rcases eq_or_ne (nearest R v) 0 with hx | hx
    · rw [hx, norm_scaledSite hR0, siteNorm_zero, mul_zero, Real.zero_rpow hs.ne]
      positivity
    · have h1 : R⁻¹ ≤ ‖scaledSite R (nearest R v)‖ := by
        rw [norm_scaledSite hR0]
        exact le_mul_of_one_le_right (inv_nonneg.2 hR0.le) (DynWeight.one_le_siteNorm hx)
      have h2 : ‖v‖ / 2 ≤ ‖scaledSite R (nearest R v)‖ := by linarith
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) h2 hs.le).trans_eq ?_
      rw [Real.div_rpow hv0.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num), neg_sub]
  · filter_upwards [hne, h.cont] with v hv hc
    have h1 := tendsto_nearest v
    exact ((h1.norm).rpow_const (Or.inl (norm_ne_zero_iff.2 hv))).mul (hc.tendsto.comp h1)

/-- A weight which is at most `η |x|^{a-3}` at large `x`. -/
theorem eventually_small (h0 : 0 < a) (h3 : a < 3) {M A : ℝ} (h : IsWeightFn F M A) {w : Site → ℝ} {η L : ℝ} (hw : ∀ x : Site, L ≤ siteNorm x → |w x| ≤ η * siteNorm x ^ (a - 3))
    {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ R : ℝ in atTop, |R ^ (-a) * ∑' x : Site, w x * F (scaledSite R x)| ≤ η * (∫ v : Space, ‖v‖ ^ (a - 3) * |F v|) + κ := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h.bound 0)
  have hfin : {x : Site | siteNorm x < L}.Finite := (finite_ball one_pos L).subset fun x hx => by
    have : ‖scaledSite 1 x‖ = siteNorm x := by rw [norm_scaledSite one_pos, inv_one, one_mul]
    rw [Set.mem_ofPred_eq, this]
    exact le_of_lt hx
  set T := ∑ x ∈ hfin.toFinset, (|w x| + |η| * siteNorm x ^ (a - 3)) with hT
  have hsn (x : Site) : 0 ≤ siteNorm x ^ (a - 3) := Real.rpow_nonneg (norm_nonneg _) _
  have hT0 : 0 ≤ T := sum_nonneg fun x _ => add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (hsn x))
  have l1 : Tendsto (fun R : ℝ => R ^ (-a) * (T * M)) atTop (𝓝 0) := by simpa using (tendsto_rpow_neg_atTop h0).mul_const (T * M)
  have l2 := (tendsto_radial h0 h3 h.abs).const_mul η
  have l3 := (l2.add l1).eventually_le_const (show η * (∫ v : Space, ‖v‖ ^ (a - 3) * |F v|) + 0 < η * (∫ v : Space, ‖v‖ ^ (a - 3) * |F v|) + κ by linarith)
  filter_upwards [l3, eventually_gt_atTop 0] with R hR hR0
  refine le_trans ?_ hR
  have hz (x : Site) (hx : x ∉ (finite_ball hR0 A).toFinset) : F (scaledSite R x) = 0 := h.zero _ (by simpa using hx)
  have hp : 0 ≤ R ^ (-a) := Real.rpow_nonneg hR0.le _
  rw [abs_mul, abs_of_nonneg hp, tsum_eq_sum fun x hx => by rw [hz x hx, mul_zero], tsum_eq_sum (s := (finite_ball hR0 A).toFinset) fun x hx => by rw [hz x hx, abs_zero, mul_zero],
    mul_left_comm, ← mul_add]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) hp
  classical
  have key (x : Site) : |w x * F (scaledSite R x)| ≤ η * (siteNorm x ^ (a - 3) * |F (scaledSite R x)|) + if x ∈ hfin.toFinset then (|w x| + |η| * siteNorm x ^ (a - 3)) * M else 0 := by
    rw [abs_mul]
    split_ifs with hx
    · have h1 : |w x| * |F (scaledSite R x)| ≤ |w x| * M := mul_le_mul_of_nonneg_left (h.bound _) (abs_nonneg _)
      have h2 : siteNorm x ^ (a - 3) * |F (scaledSite R x)| ≤ siteNorm x ^ (a - 3) * M := mul_le_mul_of_nonneg_left (h.bound _) (hsn x)
      have h4 : 0 ≤ siteNorm x ^ (a - 3) * |F (scaledSite R x)| := mul_nonneg (hsn x) (abs_nonneg _)
      have h5 := mul_le_mul_of_nonneg_right (neg_abs_le η) h4
      have h6 := mul_le_mul_of_nonneg_left h2 (abs_nonneg η)
      linarith
    · have h1 := hw x (by simpa using hx)
      rw [add_zero, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  refine (sum_le_sum fun x _ => key x).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_ite, sum_const_zero, add_zero, ← sum_mul]
  gcongr
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.1 hx).2) fun x _ _ => add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (hsn x))

/-- If `w` is asymptotic to `κ |x|^{a-3}`, then the sums of `w` converge as those of `κ |x|^{a-3}`. -/
theorem tendsto_asymptotic (h0 : 0 < a) (h3 : a < 3) {M A : ℝ} (h : IsWeightFn F M A) {w : Site → ℝ} {κ C : ℝ} (hw : ∀ x : Site, x ≠ 0 → |w x - κ * siteNorm x ^ (a - 3)| ≤ C * siteNorm x ^ (a - 5)) :
    Tendsto (fun R : ℝ => R ^ (-a) * ∑' x : Site, w x * F (scaledSite R x)) atTop (𝓝 (κ * ∫ v : Space, ‖v‖ ^ (a - 3) * F v)) := by
  set J := ∫ v : Space, ‖v‖ ^ (a - 3) * |F v|
  have hJ : 0 ≤ J := integral_nonneg fun v => by positivity
  have l1 := (tendsto_radial h0 h3 h).const_mul κ
  have l2 : Tendsto (fun R : ℝ => R ^ (-a) * ∑' x : Site, (w x - κ * siteNorm x ^ (a - 3)) * F (scaledSite R x)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    set θ := η / (2 * (J + 1)) with hθ
    have hθ0 : 0 < θ := by positivity
    have hL (x : Site) (hx : max 1 ((|C| + 1) / θ) ≤ siteNorm x) : |w x - κ * siteNorm x ^ (a - 3)| ≤ θ * siteNorm x ^ (a - 3) := by
      have h1 : 1 ≤ siteNorm x := (le_max_left _ _).trans hx
      have h2 : 0 < siteNorm x := one_pos.trans_le h1
      have h4 : x ≠ 0 := by rintro rfl; rw [siteNorm_zero] at h2; exact lt_irrefl _ h2
      refine (hw x h4).trans ?_
      have h5 : siteNorm x ^ (a - 5) = siteNorm x ^ (a - 3) * (siteNorm x ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast (siteNorm x) 2, ← Real.rpow_neg h2.le, ← Real.rpow_add h2]
        congr 1
        push_cast
        ring
      have h6 : |C| + 1 ≤ siteNorm x * θ := (div_le_iff₀ hθ0).1 ((le_max_right _ _).trans hx)
      have h7 : C * (siteNorm x ^ 2)⁻¹ ≤ θ := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        have h8 : siteNorm x * θ ≤ siteNorm x ^ 2 * θ := mul_le_mul_of_nonneg_right (by nlinarith) hθ0.le
        linarith [le_abs_self C]
      rw [h5]
      calc C * (siteNorm x ^ (a - 3) * (siteNorm x ^ 2)⁻¹) = C * (siteNorm x ^ 2)⁻¹ * siteNorm x ^ (a - 3) := by ring
        _ ≤ θ * siteNorm x ^ (a - 3) := mul_le_mul_of_nonneg_right h7 (by positivity)
    filter_upwards [eventually_small h0 h3 h hL (κ := η / 4) (by positivity)] with R hR
    rw [Real.dist_eq, sub_zero]
    have h1 : θ * J ≤ η / 2 := by
      have : θ * J ≤ θ * (J + 1) := by gcongr; linarith
      refine this.trans_eq ?_
      rw [hθ]
      field_simp
    linarith
  have l3 := l1.add l2
  rw [add_zero] at l3
  refine l3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hs (v : Site → ℝ) : Summable fun x => v x * F (scaledSite R x) := summable_of_hasFiniteSupport (finite_support hR h.zero v)
  rw [mul_left_comm, ← mul_add, ← tsum_mul_left, ← Summable.tsum_add (by simpa only [mul_assoc] using hs fun x => κ * siteNorm x ^ (a - 3)) (hs _)]
  congr 1
  exact tsum_congr fun x => by ring

/-- `∑_{|x| ≤ R}` as a sum over the lattice with the indicator function of the unit ball. -/
theorem sum_siteBall {R : ℝ} (hR : 0 < R) (w : Site → ℝ) : ∑ x ∈ siteBall R, w x = ∑' x, w x * (Metric.closedBall (0 : Space) 1).indicator (fun _ => 1) (scaledSite R x) := by
  have hmem (x : Site) : x ∈ siteBall R ↔ scaledSite R x ∈ Metric.closedBall (0 : Space) 1 := by
    rw [mem_closedBall_zero_iff, norm_scaledSite hR, inv_mul_le_iff₀ hR, mul_one]
    refine ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨?_, h⟩⟩
    refine Fintype.mem_piFinset.2 fun k => ?_
    have h1 : ‖siteToSpace x k‖ ≤ siteNorm x := PiLp.norm_apply_le (siteToSpace x) k
    have h2 : |(x k : ℝ)| ≤ (⌈R⌉₊ : ℝ) := h1.trans (h.trans (Nat.le_ceil R))
    have h3 : |x k| ≤ (⌈R⌉₊ : ℤ) := by exact_mod_cast h2
    exact Finset.mem_Icc.2 (abs_le.1 h3)
  rw [tsum_eq_sum (s := siteBall R) fun x hx => by rw [Set.indicator_of_notMem (fun h => hx ((hmem x).2 h)), mul_zero]]
  exact sum_congr rfl fun x hx => by rw [Set.indicator_of_mem ((hmem x).1 hx), mul_one]

end Phi44Eps.Proofs.LimitCov
