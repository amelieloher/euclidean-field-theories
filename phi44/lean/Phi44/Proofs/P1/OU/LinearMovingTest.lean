module

public import Phi44.Defs.P1b.Dynamics
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Phi44.Proofs.P1.OU.DistributionEvaluation
import Phi44.Proofs.P1.OU.LinearWeakIncrements
import Phi44.Proofs.P1.OU.MovingTestDrift
import Phi44.Proofs.P1.OU.WhiteNoiseSteps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Testing the linear equation along a backward orbit

Evaluate the weak equation at deterministic step tests and use the
opposite derivative of the moving test to cancel the drift. The two
terms freeze different time variables, so their cancellation uses
joint continuity of distribution evaluation.
-/

open Filter MeasureTheory Set Topology
open scoped Laplacian

namespace Phi44.Proofs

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

end Phi44.Proofs
