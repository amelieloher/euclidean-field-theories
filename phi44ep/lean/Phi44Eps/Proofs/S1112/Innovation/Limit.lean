module

public import Phi44Eps.Proofs.S1112.Innovation.Step
import Phi44Eps.Proofs.S1112.Innovation.Transfer
import Phi44Eps.Proofs.S9.LatticeChain.Kernels
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The limit `R → ∞`

Paper `paper/phi44eps.tex`, lines 3922–3936. As `R → ∞` the noise `ζ_R` and the innovation `ζ̃_R` tend to zero in the mean, at every site. So the finite linear combinations of the values of the
innovation have the laws of those of the noise (`map_combinations`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsInnovation

open Phi44Eps.Proofs.LatticeChain

variable {ε lam : ℝ} {g : ℝ≥0∞} {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → Field} {H : ℝ → Ω → Field}

/-- The first moment of the noise is at most `D_R(0)^{1/2}`. -/
private theorem lintegral_noise_le (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) {R : ℝ} (hR : 0 < R) (x : Site) :
    ∫⁻ ω, ‖chainNoise ε φ H R ω x‖ₑ ∂P ≤ ENNReal.ofReal √(cutKernel ε R 0) := by
  have hP := ch.isProbabilityMeasure
  have hRm := mem_chainLengths_top.2 hR
  have h1 : MemLp (fun ω => chainNoise ε φ H R ω x) 2 P := (ch.noise.gaussian.hasGaussianLaw_eval ((⟨R, hRm⟩ : chainLengths ⊤), x)).memLp_two
  have h2 : ∫ ω, chainNoise ε φ H R ω x ^ 2 ∂P = cutKernel ε R 0 := by
    have h3 := ch.noise.covariance R hRm R hRm x x
    rw [covariance_self h1.aestronglyMeasurable.aemeasurable, variance_of_integral_eq_zero h1.aestronglyMeasurable.aemeasurable (ch.noise.mean_zero R hRm x), max_self, sub_self,
      windowKernel_top] at h3
    exact h3
  have h4 : (∫ ω, |chainNoise ε φ H R ω x| ∂P) ^ 2 ≤ cutKernel ε R 0 := by
    have h5 := variance_nonneg (fun ω => |chainNoise ε φ H R ω x|) P
    have h8 : MemLp (fun ω => |chainNoise ε φ H R ω x|) 2 P := h1.abs
    rw [variance_eq_sub h8] at h5
    have h6 : P[(fun ω => |chainNoise ε φ H R ω x|) ^ 2] = cutKernel ε R 0 := by
      rw [← h2]
      exact integral_congr_ae (.of_forall fun ω => sq_abs _)
    rw [h6] at h5
    linarith
  have h7 := ofReal_integral_norm_eq_lintegral_enorm (h1.integrable one_le_two)
  rw [← h7]
  exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le h4)

/-- The first moment of `D_R φ` is at most `d_R (1 + E[φ(0)²])`. -/
private theorem lintegral_smoothed_le (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) {R : ℝ} (hR : 0 < R) (x : Site) :
    ∫⁻ ω, ‖∑' y, cutKernel ε R (x - y) * φ ω y‖ₑ ∂P ≤ ENNReal.ofReal (cutMass ε R) * ENNReal.ofReal (1 + spinMass ε g lam) := by
  have hm (y : Site) : Measurable fun ω => φ ω y := (measurable_pi_apply y).comp ch.measurable_field
  refine (lintegral_mono fun ω => enorm_tsum_le_tsum_enorm).trans ?_
  rw [lintegral_tsum fun y => ((hm y).const_mul _).enorm.aemeasurable]
  simp only [enorm_mul]
  refine (ENNReal.tsum_le_tsum fun y => (lintegral_const_mul _ (hm y).enorm).trans_le (mul_le_mul_right (lintegral_field_le hε hgb ch y) _)).trans_eq ?_
  rw [ENNReal.tsum_mul_right]
  congr 1
  have h1 := hasSum_cutKernel hε hR x
  simp only [Real.enorm_of_nonneg (cutKernel_nonneg hε hR _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => cutKernel_nonneg hε hR _) h1.summable, h1.tsum_eq]

/-- A bound for the first moments of the noise and of the innovation at the length `R`. -/
private noncomputable def tailBound (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (cutMass ε R) * ENNReal.ofReal (1 + spinMass ε g lam) + ENNReal.ofReal √(cutKernel ε R 0) + ENNReal.ofReal (cutMass ε R) * ENNReal.ofReal (1 + spinMass ε g lam)

private theorem tendsto_tailBound (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (g : ℝ≥0∞) (lam : ℝ) : Tendsto (tailBound ε g lam) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R => ENNReal.ofReal (cutMass ε R) * ENNReal.ofReal (1 + spinMass ε g lam)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (1 + spinMass ε g lam)) (ENNReal.tendsto_ofReal (tendsto_cutMass hε)) (Or.inr ENNReal.ofReal_ne_top)
    rwa [ENNReal.ofReal_zero, zero_mul] at h
  have h2 : Tendsto (fun R => ENNReal.ofReal √(cutKernel ε R 0)) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp (tendsto_cutKernel hε (fun R x hR => cutKernel_nonneg hε hR x) 0))
    rwa [Real.sqrt_zero, ENNReal.ofReal_zero] at h
  have h3 := (h1.add h2).add h1
  rwa [add_zero, add_zero] at h3

/-- **The innovation tends to zero in the mean** (line 3925). -/
private theorem lintegral_innov_le (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) {R : ℝ}
    (hR : 0 < R) (x : Site) : ∫⁻ ω, ‖innov ε g lam H R ω x‖ₑ ∂P ≤ tailBound ε g lam R := by
  obtain ⟨E, hEm, hE, hEg⟩ := exists_goodEvent hε hgb ch
  have h1 := lintegral_drift_le hε hgb hlam ch hR hEm hE (fun ω hω => (hEg ω hω).2.1) x
  rw [lintegral_rate hε hR] at h1
  have m1 : Measurable fun ω => ∑' y, cutKernel ε R (x - y) * φ ω y := Measurable.tsum fun y => measurable_const.mul ((measurable_pi_apply y).comp ch.measurable_field)
  have m2 : Measurable fun ω => chainNoise ε φ H R ω x := (measurable_pi_apply x).comp (measurable_noise ch hR)
  have e (ω : Ω) : innov ε g lam H R ω x = (∑' y, cutKernel ε R (x - y) * φ ω y) + chainNoise ε φ H R ω x - ∫ u in Ioi R, driftAt ε g lam x (u, H u ω) := by
    rw [innov, chainNoise_eq]
    ring
  calc ∫⁻ ω, ‖innov ε g lam H R ω x‖ₑ ∂P
      ≤ ∫⁻ ω, ((‖∑' y, cutKernel ε R (x - y) * φ ω y‖ₑ + ‖chainNoise ε φ H R ω x‖ₑ) + ∫⁻ u in Ioi R, ‖driftAt ε g lam x (u, H u ω)‖ₑ) ∂P := lintegral_mono fun ω => by
        rw [e]
        exact enorm_sub_le.trans (add_le_add (enorm_add_le _ _) (enorm_integral_le_lintegral_enorm _))
    _ = (∫⁻ ω, ‖∑' y, cutKernel ε R (x - y) * φ ω y‖ₑ ∂P) + (∫⁻ ω, ‖chainNoise ε φ H R ω x‖ₑ ∂P) + ∫⁻ ω, (∫⁻ u in Ioi R, ‖driftAt ε g lam x (u, H u ω)‖ₑ) ∂P := by
        have m3 : Measurable fun ω => ‖∑' y, cutKernel ε R (x - y) * φ ω y‖ₑ + ‖chainNoise ε φ H R ω x‖ₑ := m1.enorm.add m2.enorm
        rw [lintegral_add_left m3, lintegral_add_left m1.enorm]
    _ ≤ tailBound ε g lam R := add_le_add (add_le_add (lintegral_smoothed_le hε hgb ch hR x) (lintegral_noise_le ch hR x)) h1

theorem aemeasurable_innov (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) {l : ℝ}
    (hl : 0 < l) (x : Site) : AEMeasurable (fun ω => innov ε g lam H l ω x) P := by
  obtain ⟨E, hEm, hE, hEg⟩ := exists_goodEvent hε hgb ch
  have h1 := (measurable_driftAt hε hgb hlam x).comp (measurable_lengthObs hl (fun ω hω => (hEg ω hω).2.1) (measurable_obsAt ch hl hEm))
  have h2 : Measurable fun ω => ∫ u in Ioi l, driftAt ε g lam x (max u l, obsAt H l E u ω) := (h1.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioi l))).measurable
  refine ⟨_, ((measurable_pi_apply x).comp (measurable_obs ch hl)).sub h2, hE.mono fun ω hω => ?_⟩
  refine congrArg (H l ω x - ·) (setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_)
  simp only [obsAt, indicator_of_mem hω, max_eq_left (le_of_lt (mem_Ioi.1 hu))]

/-- Linear combinations of variables that tend to zero in the mean. -/
private theorem tendsto_combination {ι : Type} [Fintype ι] {W : ι → ℕ → Ω → ℝ} {B : ℕ → ℝ≥0∞} (hW : ∀ i n, AEMeasurable (W i n) P)
    (h : ∀ᶠ n in atTop, ∀ i, ∫⁻ ω, ‖W i n ω‖ₑ ∂P ≤ B n) (hB : Tendsto B atTop (𝓝 0)) (c : ι → ℝ) :
    Tendsto (fun n => ∫⁻ ω, ‖∑ i, c i * W i n ω‖ₑ ∂P) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => (∑ i, ‖c i‖ₑ) * B n) atTop (𝓝 0) := by
    have h2 := ENNReal.Tendsto.const_mul (a := ∑ i, ‖c i‖ₑ) hB (Or.inr (ENNReal.sum_ne_top.2 fun i _ => enorm_ne_top))
    rwa [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (.of_forall fun _ => zero_le) (h.mono fun n hn => ?_)
  calc ∫⁻ ω, ‖∑ i, c i * W i n ω‖ₑ ∂P ≤ ∫⁻ ω, ∑ i, ‖c i‖ₑ * ‖W i n ω‖ₑ ∂P := lintegral_mono fun ω => by
        refine (enorm_sum_le _ _).trans_eq ?_
        simp only [enorm_mul]
    _ = ∑ i, ‖c i‖ₑ * ∫⁻ ω, ‖W i n ω‖ₑ ∂P := by
        rw [lintegral_finsetSum' _ fun i _ => (hW i n).enorm.const_mul _]
        exact Finset.sum_congr rfl fun i _ => lintegral_const_mul' _ _ enorm_ne_top
    _ ≤ (∑ i, ‖c i‖ₑ) * B n := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_right (hn i) _

/-- **The finite linear combinations of the innovation have the laws of those of the noise.** -/
theorem map_combinations (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (ch : IsLatticeChain ε g lam ⊤ 0 φ H P) {ι : Type}
    [Fintype ι] (l : ι → ℝ) (hl : ∀ i, 0 < l i) (x : ι → Site) (c : ι → ℝ) :
    P.map (fun ω => ∑ i, c i * innov ε g lam H (l i) ω (x i)) = P.map (fun ω => ∑ i, c i * chainNoise ε φ H (l i) ω (x i)) := by
  have hP := ch.isProbabilityMeasure
  obtain ⟨r, hr, hrl⟩ : ∃ r : ℝ, 0 < r ∧ ∀ i, r ≤ l i := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, fun i => h.elim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min l
      exact ⟨l i₀, hl i₀, hi₀⟩
  let ρ (n : ℕ) : ℝ := n + 1
  have hρ (n : ℕ) : 0 < ρ n := by positivity
  have hρt : Tendsto ρ atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have mZ {s : ℝ} (hs : 0 < s) (y : Site) : AEMeasurable (fun ω => chainNoise ε φ H s ω y) P := ((measurable_pi_apply y).comp (measurable_noise ch hs)).aemeasurable
  have mI {s : ℝ} (hs : 0 < s) (y : Site) : AEMeasurable (fun ω => innov ε g lam H s ω y) P := aemeasurable_innov hε hgb hlam ch hs y
  have hB := (tendsto_tailBound hε g lam).comp hρt
  refine map_eq_of_limit (U := fun n ω => ∑ i, c i * innov ε g lam H (ρ n) ω (x i)) (V := fun n ω => ∑ i, c i * chainNoise ε φ H (ρ n) ω (x i))
    (Finset.aemeasurable_fun_sum _ fun i _ => (mI (hl i) (x i)).const_mul _) (Finset.aemeasurable_fun_sum _ fun i _ => (mZ (hl i) (x i)).const_mul _)
    (fun n => Finset.aemeasurable_fun_sum _ fun i _ => (mI (hρ n) (x i)).const_mul _) (fun n => Finset.aemeasurable_fun_sum _ fun i _ => (mZ (hρ n) (x i)).const_mul _)
    (tendsto_combination (W := fun i n ω => innov ε g lam H (ρ n) ω (x i)) (fun i n => mI (hρ n) (x i)) (.of_forall fun n i => lintegral_innov_le hε hgb hlam ch (hρ n) (x i)) hB c)
    (tendsto_combination (W := fun i n ω => chainNoise ε φ H (ρ n) ω (x i)) (fun i n => mZ (hρ n) (x i))
      (.of_forall fun n i => (lintegral_noise_le ch (hρ n) (x i)).trans (le_add_self.trans le_self_add)) hB c) ?_
  filter_upwards [hρt.eventually_ge_atTop r, eventually_all.2 fun i => hρt.eventually_ge_atTop (l i)] with n h1 h2
  have key := map_increments hε hgb hlam ch hr h1 l (fun i => ⟨hrl i, h2 i⟩) x c
  simp only [mul_sub, Finset.sum_sub_distrib] at key
  exact key

end Phi44Eps.Proofs.ObsInnovation
