module

public import SigmaModel.Proofs.Tools.Jet.Composition
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Removal of scaled-coordinate cutoffs after differentiation
L2217, L2231–2236. The derivatives of a large smooth cutoff vanish at each
fixed sample, and the polynomial jet majorant permits dominated convergence.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open MeasureTheory Filter Set LiftFlatScore
open scoped Topology

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [HasContDiffBump W]

def unitBump : ContDiffBump (0 : W) := ⟨1,2,by norm_num,by norm_num⟩

/-- Unit bump in coordinates scaled by the cutoff radius. -/
def cutoff (k : ℕ) (w : W) : ℝ :=
  (unitBump : ContDiffBump (0 : W)) ((((k+1 : ℕ) : ℝ)⁻¹) • w)

theorem unit_bump_uniform_jet (r : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ w : W, JetAt r (↑(unitBump : ContDiffBump (0 : W)) : W → ℝ) w B := by
  let K := Metric.closedBall (0 : W) 2
  have hs : ContDiff ℝ r (↑(unitBump : ContDiffBump (0 : W)) : W → ℝ) := ContDiffBump.contDiff _
  obtain ⟨B,hB,hjet⟩ := JetAt.compact (isCompact_closedBall (0 : W) 2)
    (fun w _ => hs.contDiffAt)
  refine ⟨B,hB,fun w => ?_⟩
  by_cases hw : w ∈ K
  · exact hjet w hw
  · have hw' : 2 < ‖w‖ := by simpa [K,Metric.mem_closedBall,dist_zero_right,not_le] using hw
    have he : (↑(unitBump : ContDiffBump (0 : W)) : W → ℝ) =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [continuous_const.continuousAt.eventually_lt continuous_norm.continuousAt hw']
        with x hx
      apply ContDiffBump.zero_of_le_dist
      simpa [unitBump, dist_zero_right] using hx.le
    have hz : JetAt r (fun _ : W => (0:ℝ)) w 0 := by simpa using JetAt.const r (0:ℝ) w
    exact (hz.congr he).mono (zero_le_one.trans hB)

omit [FiniteDimensional ℝ W] in
theorem cutoff_eventually_one (u : ℝ → W) (hu : ContinuousAt u 0) :
    ∀ᶠ k : ℕ in atTop, (fun t => cutoff k (u t)) =ᶠ[𝓝 0] fun _ => 1 := by
  obtain ⟨k,hk⟩ := exists_nat_gt ‖u 0‖
  filter_upwards [eventually_ge_atTop k] with j hj
  have hk' : ‖u 0‖ < ((j+1 : ℕ) : ℝ) := by
    exact hk.trans_le (by exact_mod_cast (show k ≤ j+1 by omega))
  filter_upwards [hu.norm.eventually_lt_const hk'] with t ht
  unfold cutoff
  apply ContDiffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  change (((j+1 : ℕ) : ℝ)⁻¹) * ‖u t‖ ≤ 1
  exact (inv_mul_le_iff₀ (by positivity)).mpr (by simpa using ht.le)

/-- After the differentiation at zero, the compact cutoffs can be removed
under any law having a sufficiently high moment. -/
theorem cutoff_derivative_limit {E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) (r j p q : ℕ) (hj : j ≤ r)
    (u : ℝ → E → W) (F : ℝ → E → ℝ) {A B : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hu : ∀ z, JetAt r (u · z) 0 (A*(1+‖z‖)^p))
    (hF : ∀ z, JetAt r (F · z) 0 (B*(1+‖z‖)^q))
    (hm : ∀ k, AEStronglyMeasurable
      (fun z => iteratedDeriv j (fun t => cutoff k (u t z) * F t z) 0) μ)
    (hμ : Integrable (fun z : E => (1+‖z‖)^(p*r+q)) μ) :
    Tendsto (fun k : ℕ => ∫ z, iteratedDeriv j (fun t => cutoff k (u t z)*F t z) 0 ∂μ)
      atTop (𝓝 (∫ z, iteratedDeriv j (F · z) 0 ∂μ)) := by
  obtain ⟨D,hD,hjet⟩ := unit_bump_uniform_jet (W := W) r
  let M := 2^r * r.factorial * D * A^r * B
  have hM : 0 ≤ M := by positivity
  refine tendsto_integral_of_dominated_convergence (fun z => M*(1+‖z‖)^(p*r+q)) hm
    (hμ.const_mul M) (fun k => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · let a := (((k+1 : ℕ) : ℝ)⁻¹)
    have ha : ‖a‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      apply inv_le_one_of_one_le₀
      exact_mod_cast (show 1 ≤ k+1 by omega)
    have hu' := ((hu z).smul a).mono
      (mul_le_of_le_one_left (by positivity : 0 ≤ A*(1+‖z‖)^p) ha)
    have hbump := hu'.comp (hjet (a • u 0 z))
    have hmax : 1 ≤ A*(1+‖z‖)^p :=
      one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (by linarith [norm_nonneg z]))
    rw [max_eq_right hmax] at hbump
    have h := hbump.mul (hF z)
    have hh := h.norm_le j hj
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hh
    refine hh.trans_eq ?_
    rw [mul_pow, ← pow_mul, pow_add]
    unfold M
    ring
  · have hc := cutoff_eventually_one (u · z) (hu z).smooth.continuousAt
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hc] with k hk
    have he : (fun t => cutoff k (u t z)*F t z) =ᶠ[𝓝 0] (F · z) := by
      filter_upwards [hk] with t ht
      rw [ht,one_mul]
    exact he.iteratedDeriv_eq j |>.symm

omit [FiniteDimensional ℝ W] in
theorem cutoff_smooth (k : ℕ) {r : ℕ∞} : ContDiff ℝ r (cutoff k : W → ℝ) :=
  (ContDiffBump.contDiff (unitBump : ContDiffBump (0 : W))).comp
    (contDiff_id.const_smul _)

omit [FiniteDimensional ℝ W] in
theorem cutoff_zero (k : ℕ) (w : W) (h : 2 * ((k+1 : ℕ) : ℝ) ≤ ‖w‖) :
    cutoff k w = 0 := by
  unfold cutoff
  apply ContDiffBump.zero_of_le_dist
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  change 2 ≤ (((k+1 : ℕ) : ℝ)⁻¹) * ‖w‖
  exact (le_inv_mul_iff₀ (by positivity)).mpr (by rwa [mul_comm])

end

end SigmaModel.DriftFoldedJets

