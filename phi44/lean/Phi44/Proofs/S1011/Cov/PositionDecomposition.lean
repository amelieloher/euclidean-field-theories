module

public import Phi44.Proofs.S1011.Cov.PositionCutoff
public import Phi44.Proofs.S1011.Cov.LiftCutoff
public import Phi44.Proofs.S1011.Cov.MomentumGeometry
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The telescoping radial partition on the lifted Brillouin zone,
from paper lines 3219–3227. -/

namespace Phi44.Proofs

open Filter MeasureTheory Set Finset Complex
open scoped ContDiff Topology

private abbrev Momentum := Fin 4 → ℝ

/-- Fixed reference supports suffice for the base and shrinking annuli. -/
@[expose] public def covariance_referenceSupport (b : ℝ) (high : Bool) : Set (Fin 4 → ℝ) :=
  {p | b⁻¹ ≤ euclidNorm p ∧
    (high = true → euclidNorm p ≤ b) ∧ (high = false → ∀ i, |p i| ≤ Real.pi + 1 / 8)}

private theorem norm_continuous : Continuous (euclidNorm : Momentum → ℝ) := by
  unfold euclidNorm
  fun_prop

public theorem covariance_referenceSupport_compact (b : ℝ) (high : Bool) :
    IsCompact (covariance_referenceSupport b high) := by
  cases high
  · have he : covariance_referenceSupport b false =
        {p | b⁻¹ ≤ euclidNorm p} ∩ Set.pi Set.univ (fun _ => Icc (-(Real.pi + 1 / 8)) (Real.pi + 1 / 8)) := by
      ext p
      simp only [covariance_referenceSupport, mem_ofPred_eq, Bool.false_eq_true, false_implies,
        true_and, true_implies, mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, abs_le]
    rw [he]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_left
      (isClosed_le continuous_const norm_continuous)
  · have hc : IsClosed (covariance_referenceSupport b true) := by
      have he : covariance_referenceSupport b true =
          {p | b⁻¹ ≤ euclidNorm p} ∩ {p | euclidNorm p ≤ b} := by
        ext p
        simp [covariance_referenceSupport]
      rw [he]
      exact (isClosed_le continuous_const norm_continuous).inter (isClosed_le norm_continuous continuous_const)
    apply Metric.isCompact_of_isClosed_isBounded hc
    apply (Metric.isBounded_closedBall (x := (0 : Momentum)) (r := b)).subset
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonempty]
    intro i
    exact (covariance_coordinate_le_norm p i).trans (hp.2.1 rfl)

/-- The cutoff used at scale zero. -/
@[expose] public noncomputable def covariance_baseCutoff (b : ℝ) (lift θ : (Fin 4 → ℝ) → ℝ)
    (p : Fin 4 → ℝ) : ℝ := lift p * (1 - θ (b • p))

/-- The same reference cutoff is used at every positive scale. -/
@[expose] public noncomputable def covariance_fineCutoff (b : ℝ) (θ : (Fin 4 → ℝ) → ℝ)
    (p : Fin 4 → ℝ) : ℝ := θ p - θ (b • p)

public theorem covariance_reference_cutoffs {b : ℝ} (hb : 1 < b)
    {lift θ : (Fin 4 → ℝ) → ℝ} (hL : ContDiff ℝ ∞ lift) (hθ : ContDiff ℝ ∞ θ)
    (hLz : ∀ p, (∃ i, Real.pi + 1 / 8 ≤ |p i|) → lift p = 0)
    (hθ1 : ∀ p, euclidNorm p ≤ 1 → θ p = 1)
    (hθz : ∀ p, b ≤ euclidNorm p → θ p = 0) :
    ContDiff ℝ ∞ (covariance_baseCutoff b lift θ) ∧
      tsupport (covariance_baseCutoff b lift θ) ⊆ covariance_referenceSupport b false ∧
    ContDiff ℝ ∞ (covariance_fineCutoff b θ) ∧
      tsupport (covariance_fineCutoff b θ) ⊆ covariance_referenceSupport b true := by
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hθb : ContDiff ℝ ∞ (fun p : Momentum => θ (b • p)) := hθ.comp (show ContDiff ℝ ∞ (fun p : Momentum => b • p) by fun_prop)
  have hn (p : Momentum) := covariance_euclidNorm_smul b p
  simp only [abs_of_pos hb₀] at hn
  have hone (p : Momentum) (hp : euclidNorm p < b⁻¹) : θ (b • p) = 1 :=
    hθ1 _ (by rw [hn]; exact (mul_le_mul_of_nonneg_left hp.le hb₀.le).trans_eq (mul_inv_cancel₀ hb₀.ne'))
  refine ⟨hL.mul (contDiff_const.sub hθb), ?_, hθ.sub hθb, ?_⟩
  · apply closure_minimal _ (covariance_referenceSupport_compact b false).isClosed
    intro p hp
    refine ⟨?_, fun h => Bool.noConfusion h, fun _ i => ?_⟩
    · by_contra! h
      exact hp (by simp [covariance_baseCutoff, hone p h])
    · by_contra! h
      exact hp (by simp [covariance_baseCutoff, hLz p ⟨i, h.le⟩])
  · apply closure_minimal _ (covariance_referenceSupport_compact b true).isClosed
    intro p hp
    refine ⟨?_, fun _ => ?_, fun h => Bool.noConfusion h⟩
    · by_contra! h
      exact hp (by simp [covariance_fineCutoff, hone p h, hθ1 p (h.le.trans (inv_le_one_of_one_le₀ hb.le))])
    · by_contra! h
      have hh : b ≤ euclidNorm (b • p) := by
        rw [hn]
        exact le_mul_of_one_le_right hb₀.le ((hb.trans h).le)
      exact hp (by simp [covariance_fineCutoff, hθz p h.le, hθz _ hh])

/-- The lifted partition at each integer scale. -/
@[expose] public noncomputable def covariance_scaleCutoff (b : ℝ) (lift θ : (Fin 4 → ℝ) → ℝ)
    (i : ℕ) (p : Fin 4 → ℝ) : ℝ :=
  if i = 0 then covariance_baseCutoff b lift θ p else covariance_fineCutoff b θ (b ^ i • p)

private theorem fineCutoff_lift {b : ℝ} (hb : 1 < b) {lift θ : Momentum → ℝ}
    (hL1 : ∀ p, (∀ i, |p i| ≤ 1) → lift p = 1)
    (hθz : ∀ p, b ≤ euclidNorm p → θ p = 0)
    (i : ℕ) (hi : i ≠ 0) (p : Momentum) :
    covariance_fineCutoff b θ (b ^ i • p) =
      lift p * (θ (b ^ i • p) - θ (b ^ (i + 1) • p)) := by
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hpow : b ≤ b ^ i := by
    simpa only [pow_one] using pow_le_pow_right₀ hb.le (Nat.one_le_iff_ne_zero.mpr hi)
  have he : b • (b ^ i • p) = b ^ (i + 1) • p := by rw [smul_smul, pow_succ, mul_comm b]
  rw [covariance_fineCutoff, he]
  by_cases hp : euclidNorm p ≤ 1
  · rw [hL1 p (fun j => (covariance_coordinate_le_norm p j).trans hp), one_mul]
  · have hz (n : ℕ) (hn : 1 ≤ n) : θ (b ^ n • p) = 0 := by
      apply hθz
      rw [covariance_euclidNorm_smul, abs_of_pos (pow_pos hb₀ _)]
      refine (show b ≤ b ^ n by simpa only [pow_one] using pow_le_pow_right₀ hb.le hn).trans ?_
      exact le_mul_of_one_le_right (pow_nonneg hb₀.le _) (le_of_not_ge hp)
    rw [hz i (Nat.one_le_iff_ne_zero.mpr hi), hz (i + 1) (by omega), sub_self, mul_zero]

public theorem covariance_scaleCutoff_sum {b : ℝ} (hb : 1 < b) {lift θ : (Fin 4 → ℝ) → ℝ}
    (hL1 : ∀ p, (∀ i, |p i| ≤ 1) → lift p = 1)
    (hθz : ∀ p, b ≤ euclidNorm p → θ p = 0)
    (N : ℕ) (p : Fin 4 → ℝ) :
    ∑ i ∈ range (N + 1), covariance_scaleCutoff b lift θ i p =
      lift p * (1 - θ (b ^ (N + 1) • p)) := by
  induction N with
  | zero => simp [covariance_scaleCutoff, covariance_baseCutoff]
  | succ N ih =>
    rw [sum_range_succ, ih, covariance_scaleCutoff, ite_eq_right (by omega),
      fineCutoff_lift hb hL1 hθz _ (by omega)]
    ring

private theorem ae_norm_pos : ∀ᵐ p : Momentum, 0 < euclidNorm p := by
  have hn : ∀ᵐ p : Momentum, p ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, ofPred_eq_eq_singleton] using (measure_singleton (0 : Momentum))
  filter_upwards [hn] with p hp
  by_contra! h
  apply hp
  funext i
  exact abs_eq_zero.mp (le_antisymm ((covariance_coordinate_le_norm p i).trans h) (abs_nonneg _))

/-- The integrals of the compact partition converge by domination by the
integrable lifted Fourier amplitude. -/
public theorem covariance_scale_integrals_tendsto {b : ℝ} (hb : 1 < b)
    {lift θ : (Fin 4 → ℝ) → ℝ} (hθ : Continuous θ)
    (hθI : ∀ p, θ p ∈ Icc (0 : ℝ) 1)
    (hL1 : ∀ p, (∀ i, |p i| ≤ 1) → lift p = 1)
    (hθz : ∀ p, b ≤ euclidNorm p → θ p = 0)
    {F : (Fin 4 → ℝ) → ℂ} (hF : Integrable (fun p => (lift p : ℂ) * F p)) :
    Tendsto (fun N => ∫ p : Fin 4 → ℝ, (∑ i ∈ range (N + 1), (covariance_scaleCutoff b lift θ i p : ℂ)) * F p)
      atTop (𝓝 (∫ p : Fin 4 → ℝ, (lift p : ℂ) * F p)) := by
  let T (N : ℕ) (p : Momentum) : ℂ := ((1 - θ (b ^ (N + 1) • p) : ℝ) : ℂ) * ((lift p : ℂ) * F p)
  have he (N : ℕ) (p : Momentum) :
      (∑ i ∈ range (N + 1), (covariance_scaleCutoff b lift θ i p : ℂ)) * F p = T N p := by
    rw [← ofReal_sum, covariance_scaleCutoff_sum hb hL1 hθz, ofReal_mul]
    dsimp only [T]
    ring
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (fun p => ‖(lift p : ℂ) * F p‖) ?_ hF.norm ?_ ?_
  · intro N
    have hc : Continuous (fun p : Momentum => b ^ (N + 1) • p) := by fun_prop
    exact (continuous_ofReal.comp (continuous_const.sub (hθ.comp hc))).aestronglyMeasurable.mul
      hF.aestronglyMeasurable
  · intro N
    refine Eventually.of_forall fun p => ?_
    dsimp only [T]
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hθI _).2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hθI _).1)
  · filter_upwards [ae_norm_pos] with p hp
    have hh : ∀ᶠ N : ℕ in atTop, b / euclidNorm p ≤ b ^ (N + 1) :=
      (tendsto_pow_atTop_atTop_of_one_lt hb).eventually_ge_atTop _ |>.mono fun n hn =>
        hn.trans (pow_le_pow_right₀ hb.le (Nat.le_succ n))
    apply tendsto_const_nhds.congr'
    filter_upwards [hh] with N hN
    have hz : θ (b ^ (N + 1) • p) = 0 := by
      apply hθz
      rw [covariance_euclidNorm_smul, abs_of_pos (pow_pos (zero_lt_one.trans hb) _)]
      exact (div_le_iff₀ hp).mp hN
    simp [T, hz]

end Phi44.Proofs
