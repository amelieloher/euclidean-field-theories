module

public import Phi44.Proofs.P1.OU.FrequencyBump
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.TemperateGrowth

/-!
# Compact Fourier approximation in Schwartz space

A smooth even frequency cutoff which equals one near zero converges
to the identity when its support radius grows. Weighted derivative
bounds control the Schwartz topology.
-/

open Filter MeasureTheory Set Topology Metric
open scoped FourierTransform ContDiff SchwartzMap

namespace Phi44.Proofs

private theorem ou_cutoff_deriv_bound (m : Space → ℝ) (hm : m.HasTemperateGrowth) (n : ℕ) :
    ∃ (l : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∀ i ≤ n, ∀ p : Space,
      ‖iteratedFDeriv ℝ i (fun x => m (r • x)) p‖ ≤ C * (1 + ‖p‖) ^ l := by
  obtain ⟨l, C, hC, hM⟩ := hm.norm_iteratedFDeriv_le_uniform n
  refine ⟨l, C, hC, fun r hr i hi p => ?_⟩
  rw [iteratedFDeriv_comp_const_smul r (hm.1.of_le (show (i : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)),
    norm_smul, Real.norm_of_nonneg (pow_nonneg hr.1 _)]
  refine ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.1 hr.2)).trans (hM i hi (r • p))).trans ?_
  · apply mul_le_mul_of_nonneg_left _ hC
    apply pow_le_pow_left₀ (by positivity) _ l
    have hh : ‖r • p‖ ≤ ‖p‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr.1]
      exact mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _) |>.trans_eq (one_mul _)
    exact add_le_add_right hh _

/-- Expanding the Fourier cutoff gives convergence in all Schwartz
seminorms. -/
public theorem ou_cutoff_spectrum_tendsto (F : SchwartzMap Space ℂ) :
    Tendsto (fun r : ℝ => ouCutoffSpectrum r F) (𝓝[>] 0) (𝓝 F) := by
  refine ((schwartz_withSeminorms ℝ Space ℂ).tendsto_nhds _ _).mpr ?_
  rintro ⟨k, n⟩ ε hε
  let m := fun p : Space => ouFrequencyBump p - 1
  have hm : m.HasTemperateGrowth := ou_frequency_bump_temperate.sub (Function.HasTemperateGrowth.const 1)
  obtain ⟨l, C, hC, hDer⟩ := ou_cutoff_deriv_bound m hm n
  let B := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
    (C * 2 ^ l) * SchwartzMap.seminorm ℝ (k + l + 1) (n - i) F
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC (by positivity))) (apply_nonneg _ _)
  let δ := min 1 (ε / (B + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hr₀ : 0 < r := hr.1
  have hr₁ : r ≤ 1 := hr.2.le.trans (min_le_left _ _)
  change SchwartzMap.seminorm ℝ k n (ouCutoffSpectrum r F - F) < ε
  have hnorm :
      SchwartzMap.seminorm ℝ k n (ouCutoffSpectrum r F - F) ≤ B * r := by
    refine (ouCutoffSpectrum r F - F).seminorm_le_bound ℝ k n (mul_nonneg hB hr₀.le) fun p => ?_
    have hf : ⇑(ouCutoffSpectrum r F - F) = fun p => m (r • p) • F p := by
      funext p
      simp only [sub_apply, ou_cutoff_spectrum_apply, m, sub_smul, one_smul]
    rw [hf]
    by_cases hp : ‖r • p‖ < 1
    · have hcont : Continuous fun x : Space => ‖r • x‖ := (continuous_id.const_smul r).norm
      have hh : (fun x : Space => m (r • x) • F x) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const hp] with x hx
        have hOne : ouFrequencyBump (r • x) = 1 := ouFrequencyBump.one_of_mem_closedBall
          (by change dist (r • x) 0 ≤ 1; rw [dist_zero_right]; exact hx.le)
        simp only [m, hOne, sub_self, zero_smul]
      have hZero := (hh.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds
      rw [hZero, iteratedFDeriv_fun_zero]
      simpa only [Pi.zero_apply, norm_zero, mul_zero] using mul_nonneg hB hr₀.le
    · have hP : 1 ≤ ‖p‖ := by
        rw [norm_smul, Real.norm_of_nonneg hr₀.le] at hp
        exact (le_of_not_gt hp).trans (mul_le_of_le_one_left (norm_nonneg _) hr₁)
      have hrp : ‖p‖⁻¹ ≤ r := by
        rw [norm_smul, Real.norm_of_nonneg hr₀.le] at hp
        exact (inv_le_iff_one_le_mul₀ (zero_lt_one.trans_le hP)).mpr (by simpa only [mul_comm] using le_of_not_gt hp)
      have hS : ContDiff ℝ ∞ (fun x : Space => m (r • x)) :=
        hm.1.comp (contDiff_id.const_smul r)
      have h := norm_iteratedFDeriv_smul_le hS (F.smooth ⊤) p
        (show (n : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
      refine (mul_le_mul_of_nonneg_left h (pow_nonneg (norm_nonneg _) _)).trans ?_
      unfold B
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      have hM := hDer r ⟨hr₀.le, hr₁⟩ i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) p
      have h1 : (1 + ‖p‖) ^ l ≤ 2 ^ l * ‖p‖ ^ l := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      have h2 := hM.trans ((mul_le_mul_of_nonneg_left h1 hC).trans_eq (mul_assoc _ _ _).symm)
      have hF := F.le_seminorm ℝ (k + l + 1) (n - i) p
      have hF' : ‖p‖ ^ k * ‖p‖ ^ l * ‖iteratedFDeriv ℝ (n - i) F p‖ ≤
          SchwartzMap.seminorm ℝ (k + l + 1) (n - i) F * r := by
        have hxp : 0 < ‖p‖ := zero_lt_one.trans_le hP
        have hF'' := mul_le_mul_of_nonneg_right hF (inv_nonneg.mpr hxp.le)
        have hcanc : ‖p‖ ^ (k + l + 1) * ‖iteratedFDeriv ℝ (n - i) F p‖ * ‖p‖⁻¹ =
            ‖p‖ ^ k * ‖p‖ ^ l * ‖iteratedFDeriv ℝ (n - i) F p‖ := by
          rw [pow_succ, pow_add]
          field_simp [hxp.ne']
        rw [hcanc] at hF''
        exact hF''.trans (mul_le_mul_of_nonneg_left hrp (apply_nonneg _ _))
      calc
        _ ≤ ‖p‖ ^ k * ((n.choose i : ℝ) * (C * 2 ^ l * ‖p‖ ^ l) *
              ‖iteratedFDeriv ℝ (n - i) F p‖) := by gcongr
        _ = (n.choose i : ℝ) * (C * 2 ^ l) *
            (‖p‖ ^ k * ‖p‖ ^ l * ‖iteratedFDeriv ℝ (n - i) F p‖) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hF' (by positivity)).trans_eq (by ring)
  refine hnorm.trans_lt ?_
  have h' := (lt_div_iff₀ (show 0 < B + 1 by positivity)).mp (hr.2.trans_le (min_le_right _ _))
  nlinarith only [h', hr₀.le]

end Phi44.Proofs
