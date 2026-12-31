module

public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Proofs.S7.RefZ4Kernels.Volume
import Phi44.Proofs.S7.RefZ4Limit.LevelsKernels
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Transferring the kernel bounds to the lattice

The bounds in paper lines 621–635 pass first through the volume limit and
then through the right-hand mass limit of line 790.
-/

open Filter MeasureTheory
open scoped Matrix Topology

namespace Phi44.Proofs.RefZ4Bounds

open RefZ4Volume

private theorem extend_bound (f : ℝ → ℝ) {B t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) (h : ∀ u ∈ Set.Ioc (0 : ℝ) 1, f u ≤ B) :
    f t ≤ B := by
  rcases eq_or_lt_of_le ht.1 with h0t | hp
  · subst t
    exact refZ4_le_at_zero h0 h
  · exact h t ⟨hp, ht.2⟩

public theorem inv_value (h : ReferenceZ4.limit.Stmt) {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b)
    (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (c C : ℝ) (x : Site)
    (H : ∀ n : ℕ, ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ y z : TorusSite (side n),
      |(refCov b m (side n) ν u)⁻¹ y z| ≤ C * Real.exp (-c * torusDist y z)) :
    |refInvZ4 b m ν t x| ≤ C * Real.exp (-c * siteNorm x) := by
  apply extend_bound (fun u => |refInvZ4 b m ν u x|) ht (((h b hb ho m ν hν).2.2 x 0).2.1.abs)
  intro u hu
  have hh := (inv h hb ho m hν hu x 0).abs
  rw [sub_zero] at hh
  apply le_of_tendsto hh
  filter_upwards [dist_eventually_base x 0] with n hn
  have hh' := H n u hu (refZ4Reduce _ x) (refZ4Reduce _ 0)
  rw [hn, sub_zero] at hh'
  exact hh'

private theorem reduce_add_unit (s : ℕ) [NeZero s] (x : Site) :
    ∀ᶠ n in atTop, ∀ k : Fin 4,
      refZ4Reduce (s * side n) (x + unitVec k) = refZ4Reduce (s * side n) x + unitSite k := by
  have H := Filter.eventually_all.mpr fun k : Fin 4 =>
    refZ4_eventually_coord (x + unitVec k) (refZ4_tendsto_side s)
  filter_upwards [refZ4_eventually_coord x (refZ4_tendsto_side s), H] with n hx hy
  intro k
  funext j
  have hx' := congrFun (refZ4_torusLift_reduce (N := s * side n) x hx) j
  have hy' := congrFun (refZ4_torusLift_reduce (N := s * side n) (x + unitVec k) (hy k)) j
  have hcast (w : Site) : ((torusLift (refZ4Reduce (s * side n) w) j : ℤ) : ZMod (s * side n)) =
      refZ4Reduce (s * side n) w j := ZMod.coe_valMinAbs _
  rw [← hcast (x + unitVec k), Pi.add_apply, ← hcast x, hx', hy', Pi.add_apply, Int.cast_add]
  congr 1
  by_cases hj : j = k <;> simp [unitVec, unitSite, hj]

/-- The profile value and its four forward differences pass together to the lattice. -/
public theorem mean_value_gradient (h : ReferenceZ4.limit.Stmt) {b : ℕ} [NeZero b]
    (hb : 3 ≤ b) (ho : Odd b) (i m : ℕ) (hi : i ≤ m) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) (c C : ℝ) (x y : Site)
    (H : ∀ n : ℕ, ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ (x : TorusSite (b ^ (m - i) * side n)) (y : TorusSite (side n)),
      |condMean b i m (side n) ν u x y| + (b : ℝ) ^ (m - i) *
        ∑ k, |condMean b i m (side n) ν u (x + unitSite k) y - condMean b i m (side n) ν u x y| ≤
          C * ((b : ℝ) ^ (m - i))⁻¹ *
            Real.exp (-c * torusDist x (scaleSite (b ^ (m - i)) y) / (b : ℝ) ^ (m - i))) :
    |condMeanZ4 b i m ν t x y| + (b : ℝ) ^ (m - i) *
      ∑ k, |condMeanZ4 b i m ν t (x + unitVec k) y - condMeanZ4 b i m ν t x y| ≤
        C * ((b : ℝ) ^ (m - i))⁻¹ *
          Real.exp (-c * siteNorm (x - ((b ^ (m - i) : ℕ) : ℤ) • y) / (b : ℝ) ^ (m - i)) := by
  let J (u : ℝ) (w : Site) := condMeanZ4 b i m ν u w y
  let s := b ^ (m - i)
  have hc (w : Site) : Tendsto (fun u => J u w) (𝓝[>] 0) (𝓝 (J 0 w)) :=
    (h b hb ho m ν hν).2.2 w y |>.2.2.2.2 i hi
  apply extend_bound (fun u => |J u x| + (b : ℝ) ^ (m - i) *
    ∑ k, |J u (x + unitVec k) - J u x|) ht
  · exact (hc x).abs.add ((tendsto_finsetSum _ fun k _ => ((hc (x + unitVec k)).sub (hc x)).abs).const_mul _)
  · intro u hu
    have H₀ := mean h hb ho i m hi hν hu x y
    have H₁ (k : Fin 4) := mean h hb ho i m hi hν hu (x + unitVec k) y
    have H₂ := H₀.abs.add ((tendsto_finsetSum Finset.univ fun k _ => ((H₁ k).sub H₀).abs).const_mul ((b : ℝ) ^ (m - i)))
    apply le_of_tendsto H₂
    filter_upwards [scale_dist_eventually s x y, reduce_add_unit s x] with n hn hunit
    let Jn (w : TorusSite (s * side n)) : ℝ :=
      condMean b i m (side n) ν u w (refZ4Reduce _ y)
    let X := refZ4Reduce (s * side n) x
    have hsum : (∑ k : Fin 4, |Jn (refZ4Reduce _ (x + unitVec k)) - Jn X|) =
        ∑ k : Fin 4, |Jn (X + unitSite k) - Jn X| :=
      Finset.sum_congr rfl fun k _ => congrArg (fun w => |Jn w - Jn X|) (hunit k)
    change |Jn X| + (b : ℝ) ^ (m - i) *
      (∑ k : Fin 4, |Jn (refZ4Reduce _ (x + unitVec k)) - Jn X|) ≤ _
    rw [hsum, ← hn]
    exact H n u hu X (refZ4Reduce _ y)

public theorem gamma_value (h : ReferenceZ4.limit.Stmt) {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b)
    (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (c C : ℝ) (x y : Site)
    (H : ∀ n : ℕ, ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ x y : TorusSite (b * side n),
      |refGamma b m (side n) ν u x y| ≤ C * Real.exp (-c * torusDist x y / b)) :
    |refGammaZ4 b m ν t x y| ≤ C * Real.exp (-c * siteNorm (x - y) / b) := by
  apply extend_bound (fun u => |refGammaZ4 b m ν u x y|) ht (((h b hb ho m ν hν).2.2 x y).2.2.1.abs)
  intro u hu
  apply le_of_tendsto (gamma h hb ho m hν hu x y).abs
  filter_upwards [dist_eventually b x y] with n hn
  rw [← hn]
  exact H n u hu _ _

public theorem cov_value (h : ReferenceZ4.limit.Stmt) {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b)
    (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (C : ℝ) (x : Site)
    (H : ∀ n : ℕ, ∀ u ∈ Set.Ioc (0 : ℝ) 1, 1 ≤ u * (side n : ℝ) ^ 2 → ∀ x y : TorusSite (side n),
      |refCov b m (side n) ν u x y| ≤ C / (1 + torusDist x y) ^ 2) :
    |refCovKernelZ4 b m ν t x| ≤ C / (1 + siteNorm x) ^ 2 := by
  apply extend_bound (fun u => |refCovKernelZ4 b m ν u x|) ht (((h b hb ho m ν hν).2.2 x 0).1.abs)
  intro u hu
  have hh := (cov h hb ho m hν hu x 0).abs
  rw [sub_zero] at hh
  apply le_of_tendsto hh
  filter_upwards [dist_eventually_base x 0, refZ4_eventually_side (max 1 u⁻¹)] with n hn hN
  have hs : 1 ≤ u * (side n : ℝ) ^ 2 := by
    have h1 := (le_max_left 1 u⁻¹).trans hN.le
    have h2 := (le_max_right 1 u⁻¹).trans hN.le
    have h3 : 1 ≤ u * (side n : ℝ) := by
      simpa only [mul_inv_cancel₀ hu.1.ne'] using mul_le_mul_of_nonneg_left h2 hu.1.le
    have h4 : (side n : ℝ) ≤ (side n : ℝ) ^ 2 :=
      le_self_pow₀ h1 (by norm_num)
    exact h3.trans (mul_le_mul_of_nonneg_left h4 hu.1.le)
  have hh' := H n u hu hs (refZ4Reduce _ x) (refZ4Reduce _ 0)
  rwa [hn, sub_zero] at hh'

private theorem le_deriv_of_pair_bound {f : ℝ → ℝ} {ν B : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (hd : DifferentiableAt ℝ f ν)
    (H : ∀ v ∈ Set.Icc (1 / 2 : ℝ) 2, |f v - f ν| ≤ B * |v - ν|) : |deriv f ν| ≤ B := by
  have hh := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
  have hB (v : ℝ) (hv : v ∈ Set.Icc (1 / 2 : ℝ) 2) (hne : v ≠ ν) : |slope f ν v| ≤ B := by
    rw [slope_def_field, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))]
    exact H v hv
  by_cases hlt : ν < 2
  · have hh' := hh.mono_left (nhdsWithin_mono _ (show Set.Ioi ν ⊆ {ν}ᶜ from
      fun _ hv => ne_of_gt hv))
    apply le_of_tendsto hh'.abs
    filter_upwards [Ioc_mem_nhdsGT hlt] with v hv
    exact hB v ⟨hν.1.trans hv.1.le, hv.2⟩ (ne_of_gt hv.1)
  · have hlt' : 1 / 2 < ν := (by norm_num : (1 / 2 : ℝ) < 2).trans_le (le_of_not_gt hlt)
    have hh' := hh.mono_left (nhdsWithin_mono _ (show Set.Iio ν ⊆ {ν}ᶜ from
      fun _ hv => ne_of_lt hv))
    apply le_of_tendsto hh'.abs
    filter_upwards [Ico_mem_nhdsLT hlt'] with v hv
    exact hB v ⟨hv.1, hv.2.le.trans hν.2⟩ (ne_of_lt hv.2)

/-- A stiffness derivative bound passes through the volume and mass limits by
applying the mean-value inequality before taking either limit. -/
public theorem stiffness_bound (K : ℝ → ℝ → ℝ) (T : ℕ → ℝ → ℝ → ℝ)
    {ν t B : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hd : DifferentiableAt ℝ (fun v => K v t) ν)
    (hK : ∀ v ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      Tendsto (fun n => T n v u) atTop (𝓝 (K v u)))
    (h0 : ∀ v ∈ Set.Icc (1 / 2 : ℝ) 2, Tendsto (K v) (𝓝[>] 0) (𝓝 (K v 0)))
    (hT : ∀ n : ℕ, ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Icc (1 / 2 : ℝ) 2,
      DifferentiableAt ℝ (fun v => T n v u) v)
    (hB : ∀ᶠ n in atTop, ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ v ∈ Set.Icc (1 / 2 : ℝ) 2,
      |deriv (fun v => T n v u) v| ≤ B) :
    |deriv (fun v => K v t) ν| ≤ B := by
  apply le_deriv_of_pair_bound hν hd
  intro v hv
  apply extend_bound (fun u => |K v u - K ν u|) ht (((h0 v hv).sub (h0 ν hν)).abs)
  intro u hu
  apply le_of_tendsto (((hK v hv u hu).sub (hK ν hν u hu)).abs)
  filter_upwards [hB] with n hn
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (hT n u hu)
      (fun w hw => by simpa only [Real.norm_eq_abs] using hn u hu w hw) (convex_Icc _ _) hν hv

/-- The link row bound follows from the bounds of all its finite subsums. -/
public theorem link_row (h : ReferenceZ4.limit.Stmt) {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b)
    (m : ℕ) {ν t B : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Site)
    (H : ∀ n : ℕ, ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ x : TorusSite (b * side n),
      ∑ y, |refJ b m (side n) ν (u / (b : ℝ) ^ 2) x y| ≤ B) :
    Summable (fun y => |refJZ4 b m ν (t / (b : ℝ) ^ 2) x y|) ∧ (∑' y, |refJZ4 b m ν (t / (b : ℝ) ^ 2) x y|) ≤ B := by
  classical
  have hb₀ : (0 : ℝ) < (b : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos _)) _
  have hb₁ : (1 : ℝ) ≤ (b : ℝ) ^ 2 :=
    one_le_pow₀ (Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne _))
  have hsc : Tendsto (fun u : ℝ => u / (b : ℝ) ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun u : ℝ => u / (b : ℝ) ^ 2) 0 :=
        continuous_id.continuousAt.div_const _
      simpa only [zero_div] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with u hu using div_pos hu hb₀
  have hsum (S : Finset Site) : ∑ y ∈ S, |refJZ4 b m ν (t / (b : ℝ) ^ 2) x y| ≤ B := by
    apply extend_bound (fun u => ∑ y ∈ S, |refJZ4 b m ν (u / (b : ℝ) ^ 2) x y|) ht
      (by simpa only [Function.comp_def, zero_div] using
        (tendsto_finsetSum S fun y _ => (((h b hb ho m ν hν).2.2 x y).2.2.2.1.comp hsc).abs))
    intro u hu
    have hu' : u / (b : ℝ) ^ 2 ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨div_pos hu.1 hb₀, (div_le_self hu.1.le hb₁).trans hu.2⟩
    apply le_of_tendsto (tendsto_finsetSum S fun y _ => (link h hb ho m hν hu' x y).abs)
    have hS : ∀ᶠ n in atTop, ∀ y ∈ S, torusLift (refZ4Reduce (side n) y) = y := by
      apply (S.eventually_all).mpr
      intro y _
      filter_upwards [refZ4_eventually_coord y side_tendsto] with n hn
      exact refZ4_torusLift_reduce y hn
    filter_upwards [hS] with n hn
    let a (y : Site) := refZ4Reduce (side n) y
    have hinj : Set.InjOn a S := fun y hy z hz he => by
      exact (hn y hy).symm.trans ((congrArg torusLift he).trans (hn z hz))
    let g (y : TorusSite (side n)) := |refJ b m (side n) ν (u / (b : ℝ) ^ 2) (refZ4Reduce _ x) y|
    change (∑ y ∈ S, g (a y)) ≤ B
    rw [← Finset.sum_image (f := g) hinj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (S.image a))
      (fun _ _ _ => abs_nonneg _)).trans (H n u hu _)
  exact ⟨summable_of_sum_le (fun _ => abs_nonneg _) hsum, Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) hsum⟩

/-- The convergent row total of the conditional mean, including mass zero. -/
public theorem mean_row_total (h : ReferenceZ4.limit.Stmt) {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b)
    (m : ℕ) {ν t A a : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hA : 0 ≤ A) (ha : 0 < a) (x : Site)
    (Hmean : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ y : Site,
      |condMeanZ4 b 0 m ν u x y| ≤ A * Real.exp (-a * siteNorm (x - ((b ^ m : ℕ) : ℤ) • y)))
    (H : ∀ (N : ℕ) [NeZero N], Even N → ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∀ x : TorusSite (b ^ m * N),
      ∑ y, condMean b 0 m N ν u x y = ((b : ℝ) ^ m)⁻¹ * (1 + tau b m * u)⁻¹) :
    HasSum (fun y => condMeanZ4 b 0 m ν t x y) (((b : ℝ) ^ m)⁻¹ * (1 + tau b m * t)⁻¹) := by
  have hc (u : ℝ) (hu : u ∈ Set.Ioc (0 : ℝ) 1) :=
    mean_row_total_pos h hb ho m hν hu (fun N _ hN => H N hN u hu) x
  rcases eq_or_lt_of_le ht.1 with h0 | hp
  · subst t
    let g (y : Site) := (A * Real.exp (a * siteNorm x)) * Real.exp (-(a * ((b ^ m : ℕ) : ℝ)) * siteNorm (y - 0))
    have hg : Summable g := (refZ4_exp_summable (mul_pos ha (Nat.cast_pos.mpr (NeZero.pos _))) 0).mul_left _
    have hbnd (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (y : Site) :
        ‖condMeanZ4 b 0 m ν u x y‖ ≤ g y := by
      have hy := refZ4_siteNorm_sub_le (((b ^ m : ℕ) : ℤ) • y) x 0
      rw [sub_zero, sub_zero, refZ4_siteNorm_smul, refZ4_siteNorm_sub_comm _ x] at hy
      rw [Real.norm_eq_abs]
      apply (Hmean u hu y).trans
      unfold g
      rw [mul_assoc, ← Real.exp_add, sub_zero]
      apply mul_le_mul_of_nonneg_left _ hA
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hy ha.le]
    have hs := hg.of_norm_bounded (hbnd 0 ht)
    convert hs.hasSum using 1
    symm
    apply tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ))
    · refine tendsto_tsum_of_dominated_convergence hg
        (fun y => ((h b hb ho m ν hν).2.2 x y).2.2.2.2 0 (Nat.zero_le m)) ?_
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with u hu using hbnd u ⟨hu.1.le, hu.2⟩
    · have hcont : ContinuousAt (fun u : ℝ => ((b : ℝ) ^ m)⁻¹ * (1 + tau b m * u)⁻¹) 0 :=
        continuousAt_const.mul ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).inv₀ (by simp))
      apply (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with u hu using (hc u hu).tsum_eq.symm
  · exact hc t ⟨hp, ht.2⟩

end Phi44.Proofs.RefZ4Bounds
