module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Phi44.Defs.P1b.Dynamics
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Interval.Set.Union
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Phi44.Proofs.P1.Linear.Evaluation
import Phi44.Proofs.P1.Linear.NoiseIncrements

/-!
# The weak equation along a moving Schwartz test
-/

section

/-!
# Cancellation of drift for moving tests

The frozen-test time integral and the frozen-distribution time integral
both approach the same diagonal integral as the mesh tends to zero.
This estimate uses joint continuity on the compact time rectangle.
-/

open Filter MeasureTheory Set Topology

namespace Phi44.Proofs.Linear

/-- The two ways of freezing one time variable in the weak equation
differ by at most a prescribed modulus times the interval length. -/
public theorem ou_moving_test_drift_bound {a b : ℝ} (H : ℝ × ℝ → ℝ)
    (hH : ContinuousOn H (Icc a b ×ˢ Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (t : ℕ → ℝ) (N : ℕ), Monotone t → t 0 = a → t N = b →
      (∀ k < N, t (k + 1) - t k < δ) →
      ‖∑ k ∈ Finset.range N, ∫ s in t k..t (k + 1), H (s, t k) - H (t (k + 1), s)‖ ≤
        ε * (b - a) := by
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH) (ε / 2)
      (by positivity)
  refine ⟨δ, hδ, fun t N ht hzero hlast hmesh => ?_⟩
  have ht_mem {k : ℕ} (hk : k ≤ N) : t k ∈ Icc a b :=
    ⟨hzero ▸ ht (Nat.zero_le k), hlast ▸ ht hk⟩
  calc
    _ ≤ ∑ k ∈ Finset.range N, ‖∫ s in t k..t (k + 1), H (s, t k) - H (t (k + 1), s)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range N, ε * (t (k + 1) - t k) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkN := Finset.mem_range.mp hk
      have hle : t k ≤ t (k + 1) := ht (Nat.le_succ k)
      rw [← abs_of_nonneg (sub_nonneg.mpr hle)]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [uIoc_of_le hle] at hs
      have hka := ht_mem hkN.le
      have hkb := ht_mem hkN
      have hsa : s ∈ Icc a b := ⟨hka.1.trans hs.1.le, hs.2.trans hkb.2⟩
      have h₁ := hmod (x := (s, t k)) ⟨hsa, hka⟩ (y := (s, s)) ⟨hsa, hsa⟩ (by
        rw [dist_prod_same_left, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.1.le)]
        linarith [hmesh k hkN, hs.2])
      have h₂ := hmod (x := (s, s)) ⟨hsa, hsa⟩ (y := (t (k + 1), s)) ⟨hkb, hsa⟩ (by
        rw [dist_prod_same_right, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
        linarith [hmesh k hkN, hs.1])
      exact ((dist_triangle (H (s, t k)) (H (s, s)) (H (t (k + 1), s))).trans_lt
        ((add_lt_add h₁ h₂).trans_eq (add_halves ε))).le
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub t, hzero, hlast]

/-- For successive partitions with mesh tending to zero, the two
drift contributions cancel in the limit. -/
public theorem ou_moving_test_drift_limit {a b : ℝ} (H : ℝ × ℝ → ℝ)
    (hH : ContinuousOn H (Icc a b ×ˢ Icc a b))
    (t : ℕ → ℕ → ℝ) (N : ℕ → ℕ) (ht : ∀ n, Monotone (t n))
    (hzero : ∀ n, t n 0 = a) (hlast : ∀ n, t n (N n) = b)
    (hmesh : ∀ δ > 0, ∀ᶠ n in atTop, ∀ k < N n, t n (k + 1) - t n k < δ) :
    Tendsto (fun n => ∑ k ∈ Finset.range (N n),
      ∫ s in t n k..t n (k + 1), H (s, t n k) - H (t n (k + 1), s)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hab : a ≤ b := by rw [← hzero 0, ← hlast 0]; exact ht 0 (Nat.zero_le _)
  let d := b - a
  have hd : 0 ≤ d := sub_nonneg.mpr hab
  obtain ⟨δ, hδ, hbound⟩ := ou_moving_test_drift_bound H hH
    (show 0 < ε / (d + 1) by positivity)
  filter_upwards [hmesh δ hδ] with n hn
  rw [dist_zero_right]
  exact (hbound (t n) (N n) (ht n) (hzero n) (hlast n) hn).trans_lt (by
    change ε / (d + 1) * d < ε
    simpa [div_mul_eq_mul_div] using
      (div_lt_iff₀ (show 0 < d + 1 by positivity)).mpr (by nlinarith : ε * d < ε * (d + 1)))

end Phi44.Proofs.Linear

end

section

/-!
# Testing the linear equation along a backward orbit

Evaluate the weak equation at deterministic step tests and use the
opposite derivative of the moving test to cancel the drift. The two
terms freeze different time variables, so their cancellation uses
joint continuity of distribution evaluation.
-/

open Filter MeasureTheory Set Topology
open scoped Laplacian

namespace Phi44.Proofs.Linear

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : (ℝ × Space → ℝ) → Ω → ℝ} {D : ℝ → Ω → RealDistribution}
  {η ν : ℝ}

/-- The continuum noise test obtained by freezing the spatial Schwartz
test at the left endpoint of each slab. -/
@[expose] public noncomputable def ouMovingStep (t : ℕ → ℝ) (N : ℕ) (f : ℝ → SchwartzTestFn) :
    ℝ × Space → ℝ :=
  ∑ k ∈ Finset.range N, (timeTestFn (t (k + 1)) (f (t k)) - timeTestFn (t k) (f (t k)))

private theorem ou_moving_step_memLp (t : ℕ → ℝ) (N : ℕ) (f : ℝ → SchwartzTestFn) :
    MemLp (ouMovingStep t N f) 2 continuumNoiseIntensity := by
  apply memLp_finsetSum'
  intro k _
  exact (ou_continuum_time_test_memLp _ _).sub (ou_continuum_time_test_memLp _ _)

private theorem ou_linear_moving_drift_continuous {a b : ℝ} (ha : 0 ≤ a)
    (F : ℝ → RealDistribution) (hF : ∀ f, ContinuousOn (fun s => F s f) (Ici 0))
    (v : ℝ → SchwartzTestFn) (hv : ContinuousOn v (Icc a b)) :
    ContinuousOn (fun z : ℝ × ℝ => F z.1 ((η * ν) • Δ (v z.2))) (Icc a b ×ˢ Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let I := Icc a b
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hC := ou_distribution_evaluation_continuous (fun s : I => F s) fun f =>
    ((hF f).mono fun _ hs => ha.trans hs.1).domRestrict
  have hs : Continuous (fun z : ↥(I ×ˢ I) => (⟨z.val.1, z.property.1⟩ : I)) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have ht : Continuous (fun z : ↥(I ×ˢ I) => (⟨z.val.2, z.property.2⟩ : I)) :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have hvC := hv.domRestrict.comp ht
  have hΔ : Continuous (fun f : SchwartzTestFn => Δ f) :=
    (LineDeriv.laplacianCLM ℝ Space SchwartzTestFn).continuous
  exact hC.comp (hs.prodMk ((hΔ.comp hvC).const_smul (η * ν)))

/-- Weak-to-mild testing for a backward orbit on a compact interval.
The noise test is specified by the L² limit of the left-step tests. -/
public theorem ou_linear_backward_test (h : IsLinearSolution η ν ξ D P)
    {a b : ℝ} (ha : 0 ≤ a) (v : ℝ → SchwartzTestFn) (hv : ContinuousOn v (Icc a b))
    (hderiv : ∀ F : RealDistribution, ∀ s ∈ Ioo a b,
      HasDerivAt (fun u => F (v u)) (-F ((η * ν) • Δ (v s))) s)
    (t : ℕ → ℕ → ℝ) (N : ℕ → ℕ) (ht : ∀ n, Monotone (t n))
    (hzero : ∀ n, t n 0 = a) (hlast : ∀ n, t n (N n) = b)
    (hmesh : ∀ δ > 0, ∀ᶠ n in atTop, ∀ k < N n, t n (k + 1) - t n k < δ)
    (f : ℝ × Space → ℝ) (hf : MemLp f 2 continuumNoiseIntensity)
    (hlim : Tendsto (fun n => lpNorm (ouMovingStep (t n) (N n) v - f)
      2 continuumNoiseIntensity) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, D b ω (v b) = D a ω (v a) + √(2 * η) * ξ f ω := by
  have ht0 (n k : ℕ) : 0 ≤ t n k := ha.trans (hzero n ▸ ht n (Nat.zero_le k))
  have hmem {n k : ℕ} (hk : k ≤ N n) : t n k ∈ Icc a b :=
    ⟨hzero n ▸ ht n (Nat.zero_le k), hlast n ▸ ht n hk⟩
  have hw (n : ℕ) := ae_all_iff.mpr fun k =>
    ou_linear_weak_increment h (ht0 n k) (ht n (Nat.le_succ k)) (v (t n k))
  have hsum (n : ℕ) := ou_white_noise_finset_sum h.noise (Finset.range (N n))
    (fun k => timeTestFn (t n (k + 1)) (v (t n k)) - timeTestFn (t n k) (v (t n k)))
    (fun _ _ => (ou_continuum_time_test_memLp _ _).sub (ou_continuum_time_test_memLp _ _))
  obtain ⟨ns, hns, hnoise⟩ := ou_white_noise_ae_subsequence h.noise
    (fun n => ouMovingStep (t n) (N n) v) f (fun n => ou_moving_step_memLp (t n) (N n) v) hf hlim
  filter_upwards [h.continuous, ae_all_iff.mpr hw, ae_all_iff.mpr hsum, hnoise]
    with ω hω hweak hξsum hξlim
  let H : ℝ × ℝ → ℝ := fun z => D z.1 ω ((η * ν) • Δ (v z.2))
  have hH : ContinuousOn H (Icc a b ×ˢ Icc a b) :=
    ou_linear_moving_drift_continuous ha (fun s => D s ω) hω v hv
  have hslab (n k : ℕ) (hk : k < N n) :
      D (t n (k + 1)) ω (v (t n (k + 1))) - D (t n k) ω (v (t n k)) =
        (∫ s in t n k..t n (k + 1), H (s, t n k) - H (t n (k + 1), s)) +
        √(2 * η) * ξ (timeTestFn (t n (k + 1)) (v (t n k)) - timeTestFn (t n k) (v (t n k))) ω := by
    have hu := ht n (Nat.le_succ k)
    have hI : Icc (t n k) (t n (k + 1)) ⊆ Icc a b :=
      Icc_subset_Icc (hmem hk.le).1 (hmem hk).2
    have h₁ : IntervalIntegrable (fun s => H (s, t n k)) volume (t n k) (t n (k + 1)) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hu]
      exact hH.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hI hs, hmem hk.le⟩)
    have h₂ : IntervalIntegrable (fun s => H (t n (k + 1), s)) volume (t n k) (t n (k + 1)) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hu]
      exact hH.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs => ⟨hmem hk, hI hs⟩)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
      (((D (t n (k + 1)) ω).continuous.comp_continuousOn hv).mono hI)
      (fun s hs => hderiv _ s ⟨(hmem hk.le).1.trans_lt hs.1, hs.2.trans_le (hmem hk).2⟩) h₂.neg
    have hweak' := hweak n k
    rw [intervalIntegral.integral_neg] at hftc
    rw [intervalIntegral.integral_sub h₁ h₂]
    change D (t n (k + 1)) ω (v (t n k)) - D (t n k) ω (v (t n k)) = _ at hweak'
    dsimp only [H] at hftc ⊢
    simp only [Function.comp_apply, Nat.succ_eq_add_one] at hftc hweak'
    linarith only [hftc, hweak']
  have htel (n : ℕ) : D b ω (v b) - D a ω (v a) =
      (∑ k ∈ Finset.range (N n), ∫ s in t n k..t n (k + 1), H (s, t n k) - H (t n (k + 1), s)) +
        √(2 * η) * ξ (ouMovingStep (t n) (N n) v) ω := by
    rw [ouMovingStep, hξsum n, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← hlast n, ← hzero n, ← Finset.sum_range_sub (fun k => D (t n k) ω (v (t n k)))]
    exact Finset.sum_congr rfl fun k hk => hslab n k (Finset.mem_range.mp hk)
  have hDrift := (ou_moving_test_drift_limit H hH t N ht hzero hlast hmesh).comp hns.tendsto_atTop
  have htotal := hDrift.add (hξlim.const_mul (√(2 * η)))
  rw [zero_add] at htotal
  have hh := tendsto_nhds_unique
    (htotal.congr fun i => (htel (ns i)).symm) (tendsto_const_nhds (x := D b ω (v b) - D a ω (v a)))
  linarith

end Phi44.Proofs.Linear

end

section

/-!
# Space-time tests for a moving Schwartz test

The cumulative indicators in the left-step approximation select
exactly one slab on the union of the half-open time intervals.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Phi44.Proofs.Linear

/-- The actual moving deterministic test on a time slab. -/
@[expose] public noncomputable def ouMovingNoise (a b : ℝ) (v : ℝ → SchwartzTestFn) :
    ℝ × Space → ℝ :=
  (Ioc a b ×ˢ univ).indicator (fun z => v z.1 z.2)

/-- The moving noise test is measurable for a continuous Schwartz orbit. -/
public theorem ou_moving_noise_measurable {a b : ℝ} {v : ℝ → SchwartzTestFn}
    (hv : ContinuousOn v (Icc a b)) : Measurable (ouMovingNoise a b v) := by
  classical
  let J := SchwartzMap.toBoundedContinuousFunctionCLM ℝ Space ℝ
  have hC : ContinuousOn (fun z : ℝ × Space => J (v z.1) z.2) (Ioc a b ×ˢ univ) := by
    have h₁ : ContinuousOn (fun z : ℝ × Space => J (v z.1)) (Ioc a b ×ˢ univ) := J.continuous.comp_continuousOn
      (hv.comp continuous_fst.continuousOn
        (fun z (hz : z ∈ Ioc a b ×ˢ univ) => ⟨hz.1.1.le, hz.1.2⟩))
    exact h₁.eval continuous_snd.continuousOn
  have hh := hC.measurable_piecewise (continuousOn_const (c := (0 : ℝ)))
    (measurableSet_Ioc.prod MeasurableSet.univ)
  convert hh using 1
  funext z
  by_cases hz : z ∈ Ioc a b ×ˢ (univ : Set Space) <;> simp [ouMovingNoise, hz, J]

/-- At a point in a slab, the actual left-step test is evaluation at its
left endpoint. -/
public theorem ou_moving_step_on_slab (t : ℕ → ℝ) (ht : Monotone t) (h0 : 0 ≤ t 0)
    (N : ℕ) {k : ℕ} (hk : k < N) (v : ℝ → SchwartzTestFn) {s : ℝ}
    (hs : s ∈ Ioc (t k) (t (k + 1))) (y : Space) :
    ouMovingStep t N v (s, y) = v (t k) y := by
  have hs0 : 0 ≤ s := (h0.trans (ht (Nat.zero_le k))).trans hs.1.le
  unfold ouMovingStep
  rw [Finset.sum_apply]
  refine (Finset.sum_eq_single k (fun j _ hjk => ?_) (fun hh => False.elim (hh (Finset.mem_range.mpr hk)))).trans ?_
  · rcases lt_or_gt_of_ne hjk with h | h
    · have hnot : ¬ s ≤ t (j + 1) := not_le.mpr ((ht h).trans_lt hs.1)
      have hnot' : ¬ s ≤ t j := not_le.mpr ((ht h.le).trans_lt hs.1)
      simp [timeTestFn, hnot, hnot']
    · have hle : s ≤ t j := hs.2.trans (ht h)
      have hle' : s ≤ t (j + 1) := hle.trans (ht (Nat.le_succ j))
      simp [timeTestFn, hs0, hle, hle']
  · simp [timeTestFn, hs0, hs.2, not_le.mpr hs.1]

/-- Outside its time interval the left-step test vanishes. -/
public theorem ou_moving_step_off_interval (t : ℕ → ℝ) (ht : Monotone t) (N : ℕ)
    (v : ℝ → SchwartzTestFn) {s : ℝ} (hs : s ∉ Ioc (t 0) (t N)) (y : Space) :
    ouMovingStep t N v (s, y) = 0 := by
  unfold ouMovingStep
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjN := Finset.mem_range.mp hj
  by_cases hs0 : 0 ≤ s
  · rcases le_or_gt s (t 0) with h | h
    · have h₁ : s ≤ t j := h.trans (ht (Nat.zero_le j))
      have h₂ : s ≤ t (j + 1) := h₁.trans (ht (Nat.le_succ j))
      simp [timeTestFn, hs0, h₁, h₂]
    · have h₁ : ¬ s ≤ t (j + 1) := fun hle => hs ⟨h, hle.trans (ht hjN)⟩
      have h₂ : ¬ s ≤ t j := fun hle => h₁ (hle.trans (ht (Nat.le_succ j)))
      simp [timeTestFn, h₁, h₂]
  · simp [timeTestFn, hs0]

/-- Every observation time in the interval belongs to one slab of the
monotone partition. -/
public theorem ou_moving_step_at_time (t : ℕ → ℝ) (ht : Monotone t) (h0 : 0 ≤ t 0)
    (N : ℕ) (v : ℝ → SchwartzTestFn) {s : ℝ} (hs : s ∈ Ioc (t 0) (t N)) :
    ∃ k < N, s ∈ Ioc (t k) (t (k + 1)) ∧ ∀ y, ouMovingStep t N v (s, y) = v (t k) y := by
  obtain ⟨k, hk, hks⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc N t hs)
  exact ⟨k, Finset.mem_range.mp hk, hks, ou_moving_step_on_slab t ht h0 N (Finset.mem_range.mp hk) v hks⟩

end Phi44.Proofs.Linear

end

section

/-!
# L² convergence of the moving continuum noise tests

Continuity of the Schwartz orbit gives a uniform L² modulus on its
compact time interval. Integrating the square of this modulus in time
bounds the left-step approximation error.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Phi44.Proofs.Linear

private theorem ou_lpNorm_sq_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private theorem ou_schwartz_lp_energy (v : SchwartzTestFn) :
    ‖v.toLp 2 volume‖ ^ 2 = ∫ y, v y ^ 2 := by
  rw [SchwartzMap.toLp, Lp.norm_toLp, toReal_eLpNorm]
  exact ou_lpNorm_sq_eq_integral v.continuous.aestronglyMeasurable

private theorem ou_space_time_energy {a b C : ℝ} (hC : 0 ≤ C) {F : ℝ × Space → ℝ}
    (hF : AEStronglyMeasurable F continuumNoiseIntensity)
    (hs : ∀ s, Integrable (fun y => F (s, y) ^ 2))
    (hbound : ∀ s, (∫ y, F (s, y) ^ 2) ≤ (Ioc a b).indicator (fun _ => C) s) :
    MemLp F 2 continuumNoiseIntensity ∧
      lpNorm F 2 continuumNoiseIntensity ^ 2 ≤ C * |b| + C * |a| := by
  let m := (volume : Measure ℝ).restrict (Ici 0)
  let A := (Ioc a b).indicator fun _ => C
  have hvol : (volume : Measure ℝ) (Ioc a b) ≠ ⊤ := by simp [Real.volume_Ioc]
  have hAint : Integrable A m :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (ne_top_of_le_ne_top hvol (Measure.restrict_apply_le _ _)))
  have he (s : ℝ) : ∫ y, ‖F (s, y) ^ 2‖ = ∫ y, F (s, y) ^ 2 := by
    apply integral_congr_ae
    exact Eventually.of_forall fun y => Real.norm_of_nonneg (sq_nonneg (F (s, y)))
  have hE : Integrable (fun z => F z ^ 2) (m.prod volume) := by
    refine (integrable_prod_iff (hF.pow 2)).mpr ⟨Eventually.of_forall hs, ?_⟩
    refine hAint.mono' (hF.pow 2).norm.integral_prod_right' ?_
    refine Eventually.of_forall fun s => ?_
    change ‖∫ y, ‖F (s, y) ^ 2‖‖ ≤ A s
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), he]
    exact hbound s
  refine ⟨(memLp_two_iff_integrable_sq hF).mpr hE, ?_⟩
  rw [ou_lpNorm_sq_eq_integral hF, continuumNoiseIntensity, integral_prod _ hE]
  apply (integral_mono_ae hE.integral_prod_left hAint (Eventually.of_forall hbound)).trans
  unfold A
  rw [integral_indicator_const C measurableSet_Ioc, smul_eq_mul, mul_comm, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hC
  refine (ENNReal.toReal_mono hvol (Measure.restrict_apply_le _ _)).trans ?_
  rw [Real.volume_Ioc]
  by_cases hab : a ≤ b
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    linarith [le_abs_self b, neg_abs_le a]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (le_of_not_ge hab)), ENNReal.toReal_zero]
    positivity

/-- The moving Schwartz test belongs to space-time L². -/
public theorem ou_moving_noise_memLp {a b : ℝ} {v : ℝ → SchwartzTestFn}
    (hv : ContinuousOn v (Icc a b)) : MemLp (ouMovingNoise a b v) 2 continuumNoiseIntensity := by
  let J := SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure Space)
  have hc : ContinuousOn (fun s => ‖J (v s)‖ ^ 2) (Icc a b) :=
    ((J.continuous.comp_continuousOn hv).norm).pow 2
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  have hs (s : ℝ) : Integrable (fun y => ouMovingNoise a b v (s, y) ^ 2) := by
    by_cases h : s ∈ Ioc a b
    · simpa [ouMovingNoise, h] using
        (memLp_two_iff_integrable_sq (v s).continuous.aestronglyMeasurable).mp ((v s).memLp 2)
    · simp [ouMovingNoise, h]
  refine (ou_space_time_energy (a := a) (b := b) (le_max_right B 0)
    (ou_moving_noise_measurable hv).aestronglyMeasurable hs ?_).1
  intro s
  by_cases h : s ∈ Ioc a b
  · simp only [ouMovingNoise, mem_prod, h, mem_univ, and_self, indicator_of_mem]
    rw [← ou_schwartz_lp_energy]
    exact (hB ⟨s, ⟨h.1.le, h.2⟩, rfl⟩).trans (le_max_left B 0)
  · simp [ouMovingNoise, h]

/-- The left-step noise tests converge to the genuine moving test in
space-time L² when the mesh tends to zero. -/
public theorem ou_moving_noise_step_limit {a b : ℝ} (ha : 0 ≤ a)
    {v : ℝ → SchwartzTestFn} (hv : ContinuousOn v (Icc a b))
    (t : ℕ → ℕ → ℝ) (N : ℕ → ℕ) (ht : ∀ n, Monotone (t n))
    (hzero : ∀ n, t n 0 = a) (hlast : ∀ n, t n (N n) = b)
    (hmesh : ∀ δ > 0, ∀ᶠ n in atTop, ∀ k < N n, t n (k + 1) - t n k < δ) :
    Tendsto (fun n => lpNorm (ouMovingStep (t n) (N n) v - ouMovingNoise a b v)
      2 continuumNoiseIntensity) atTop (𝓝 0) := by
  let J := SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure Space)
  have hc : ContinuousOn (J ∘ v) (Icc a b) := J.continuous.comp_continuousOn hv
  have huc := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hc)
  let M := |b| + |a|
  have hM : 0 ≤ M := by positivity
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let e := ε / (M + 1)
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨δ, hδ, hmod⟩ := huc e he
  filter_upwards [hmesh δ hδ] with n hn
  let F := ouMovingStep (t n) (N n) v - ouMovingNoise a b v
  have hmemStep : MemLp (ouMovingStep (t n) (N n) v) 2 continuumNoiseIntensity := by
    unfold ouMovingStep
    exact memLp_finsetSum' _ fun _ _ =>
      (ou_continuum_time_test_memLp _ _).sub (ou_continuum_time_test_memLp _ _)
  have hF := (hmemStep.sub (ou_moving_noise_memLp hv)).aestronglyMeasurable
  have hslice (s : ℝ) :
      ∃ w : SchwartzTestFn, (∀ y, F (s, y) = w y) ∧
        ‖w.toLp 2 volume‖ ^ 2 ≤ (Ioc a b).indicator (fun _ => e ^ 2) s := by
    by_cases hs : s ∈ Ioc a b
    · obtain ⟨k, hk, hks, hstep⟩ := ou_moving_step_at_time (t n) (ht n) (hzero n ▸ ha) (N n) v
        (hzero n ▸ hlast n ▸ hs)
      refine ⟨v (t n k) - v s, fun y => ?_, ?_⟩
      · change ouMovingStep (t n) (N n) v (s, y) - ouMovingNoise a b v (s, y) = _
        rw [hstep]
        simp [ouMovingNoise, hs]
      · have hk₁ : a ≤ t n k := hzero n ▸ ht n (Nat.zero_le k)
        have hk₂ : t n k ≤ b := hlast n ▸ ht n hk.le
        have hclose : dist (t n k) s < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hks.1.le)]
          linarith [hn k hk, hks.2]
        have hsmall := hmod (t n k) ⟨hk₁, hk₂⟩ s ⟨hs.1.le, hs.2⟩ hclose
        rw [Function.comp_apply, Function.comp_apply, dist_eq_norm, ← map_sub] at hsmall
        rw [indicator_of_mem hs]
        exact pow_le_pow_left₀ (norm_nonneg _) hsmall.le 2
    · refine ⟨0, fun y => ?_, by
        rw [indicator_of_notMem hs, ← SchwartzMap.toLpCLM_apply (𝕜 := ℝ), map_zero, norm_zero]
        norm_num⟩
      change ouMovingStep (t n) (N n) v (s, y) - ouMovingNoise a b v (s, y) = _
      rw [ou_moving_step_off_interval (t n) (ht n) (N n) v (hzero n ▸ hlast n ▸ hs)]
      simp [ouMovingNoise, hs]
  have hi (s : ℝ) : Integrable (fun y => F (s, y) ^ 2) := by
    obtain ⟨w, hw, _⟩ := hslice s
    simpa only [hw] using
      (memLp_two_iff_integrable_sq w.continuous.aestronglyMeasurable).mp (w.memLp 2)
  have hE := (ou_space_time_energy (a := a) (b := b) (F := F) (sq_nonneg e) hF hi (fun s => by
    obtain ⟨w, hw, hle⟩ := hslice s
    simpa only [hw, ou_schwartz_lp_energy] using hle)).2
  have hsq : e ^ 2 * M < ε ^ 2 := by
    unfold e
    rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < (M + 1) ^ 2)]
    exact mul_lt_mul_of_pos_left (by nlinarith : M < (M + 1) ^ 2) (by positivity)
  rw [dist_zero_right, Real.norm_of_nonneg lpNorm_nonneg]
  change lpNorm F 2 continuumNoiseIntensity < ε
  nlinarith [lpNorm_nonneg (f := F) (p := 2) (μ := continuumNoiseIntensity),
    show lpNorm F 2 continuumNoiseIntensity ^ 2 ≤ e ^ 2 * M by
      simpa only [M, mul_add, Real.norm_eq_abs] using hE]

end Phi44.Proofs.Linear

end

section

/-!
# Mild identity along a backward Schwartz orbit

Apply the moving-test argument to equally spaced partitions. Their
cutoff noise tests converge to the actual space-time evaluation.
-/

open Filter MeasureTheory Set Topology
open scoped Laplacian

namespace Phi44.Proofs.Linear

/-- A weak solution tested along any continuous backward Schwartz orbit
satisfying the scalar backward equation obeys the mild identity. -/
public theorem ou_linear_mild_backward_orbit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : (ℝ × Space → ℝ) → Ω → ℝ} {D : ℝ → Ω → RealDistribution} {η ν : ℝ}
    (h : IsLinearSolution η ν ξ D P) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (v : ℝ → SchwartzTestFn) (hv : ContinuousOn v (Icc a b))
    (hderiv : ∀ F : RealDistribution, ∀ s ∈ Ioo a b,
      HasDerivAt (fun u => F (v u)) (-F ((η * ν) • Δ (v s))) s) :
    ∀ᵐ ω ∂P, D b ω (v b) = D a ω (v a) + √(2 * η) * ξ (ouMovingNoise a b v) ω := by
  let t (n k : ℕ) := a + (b - a) * (k : ℝ) / (n + 1)
  have ht (n : ℕ) : Monotone (t n) := by
    intro k j hkj
    change a + (b - a) * (k : ℝ) / (n + 1) ≤ a + (b - a) * (j : ℝ) / (n + 1)
    gcongr
  have hzero (n : ℕ) : t n 0 = a := by simp [t]
  have hlast (n : ℕ) : t n (n + 1) = b := by
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simp [t, mul_div_cancel_right₀, hn]
  have hmesh (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n : ℕ in atTop, ∀ k < n + 1, t n (k + 1) - t n k < δ := by
    obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / δ)
    filter_upwards [eventually_ge_atTop m] with n hn k _
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hdiff : t n (k + 1) - t n k = (b - a) / (n + 1) := by
      simp only [t, Nat.cast_add, Nat.cast_one]
      ring
    rw [hdiff]
    apply (div_lt_iff₀ hpos).mpr
    have hm' := (div_lt_iff₀ hδ).mp hm
    have hn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hn
    nlinarith
  exact ou_linear_backward_test h ha v hv hderiv t (fun n => n + 1) ht hzero hlast hmesh _
    (ou_moving_noise_memLp hv) (ou_moving_noise_step_limit ha hv t (fun n => n + 1) ht hzero hlast hmesh)

end Phi44.Proofs.Linear

end
