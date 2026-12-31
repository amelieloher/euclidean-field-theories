module

public import KPZ.Statements.Sec05.Basic
import KPZ.Proofs.Sec05.Trial.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Time integration of the trial-transfer estimates

The time envelopes are the logarithm and the integrable inverse square root
in Step 1 of the proof of Proposition 5.15.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology Interval

namespace KPZ.Trial

private theorem invSqrt_eq_rpow {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x)⁻¹ = x ^ (-(1 / 2) : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hx]

private theorem integrable_invSqrt (τ : ℝ) :
    IntegrableOn (fun r => (Real.sqrt (τ-r))⁻¹) (Ioo 0 τ) := by
  have h : IntervalIntegrable (fun r : ℝ => r ^ (-(1/2) : ℝ)) volume 0 τ :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have he : IntervalIntegrable (fun r : ℝ => (τ-r) ^ (-(1/2) : ℝ)) volume 0 τ := by
    simpa only [sub_self, sub_zero, Function.comp_def] using (h.comp_sub_left τ enorm_ne_top).symm
  refine he.1.mono_set Ioo_subset_Ioc_self |>.congr_fun ?_ measurableSet_Ioo
  intro r hr
  exact (invSqrt_eq_rpow (sub_nonneg.mpr hr.2.le)).symm

private theorem integral_invSqrt_Ioo {τ : ℝ} (hτ : 0 ≤ τ) :
    (∫ r in Ioo 0 τ, (Real.sqrt (τ-r))⁻¹) = 2 * Real.sqrt τ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ]
  calc
    _ = ∫ r in (0 : ℝ)..τ, (τ-r) ^ (-(1/2) : ℝ) := by
      apply intervalIntegral.integral_congr
      intro r hr
      have hh := (uIcc_of_le hτ ▸ hr : r ∈ Icc 0 τ)
      exact invSqrt_eq_rpow (sub_nonneg.mpr hh.2)
    _ = ∫ x in (0 : ℝ)..τ, x ^ (-(1/2) : ℝ) := by
      have h := intervalIntegral.integral_comp_sub_left
        (a := 0) (b := τ) (f := fun x : ℝ => x ^ (-(1/2) : ℝ)) τ
      simpa only [sub_self, sub_zero] using h
    _ = _ := by
      rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1/2) )), Real.sqrt_eq_rpow]
      norm_num [Real.zero_rpow]
      ring

private theorem cutoff_integral {τ a M : ℝ} (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (ha : 0 ≤ a)
    (hM : 0 ≤ M) :
    let D := Real.exp (-(a*M))
    IntegrableOn (fun r => (D^2 + τ-r)⁻¹) (Ioo 0 τ) ∧
      (∫ r in Ioo 0 τ, (D^2+τ-r)⁻¹) ≤ 1 + 2*a*M := by
  let D := Real.exp (-(a*M))
  have hD : 0 < D := Real.exp_pos _
  have hD₁ : D ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha hM))
  have hi : ContinuousOn (fun r : ℝ => (D^2+τ-r)⁻¹) (Icc 0 τ) :=
    ((continuous_const.sub continuous_id).continuousOn).inv₀ (fun r hr =>
      (by have hp : 0 < D^2 := by positivity
          linarith [hr.2] : 0 < D^2+τ-r).ne')
  refine ⟨(hi.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self, ?_⟩
  change (∫ r in Ioo 0 τ, (D^2+τ-r)⁻¹) ≤ _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ,
    intervalIntegral.integral_comp_sub_left, add_sub_cancel_right, sub_zero,
    integral_inv_of_pos (by positivity : 0 < D^2) (by positivity : 0 < D^2+τ),
    Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < D^2+τ)
  have hd₂ := pow_le_one₀ hD.le hD₁ (n := 2)
  norm_num only [Nat.cast_ofNat]
  linarith [hlog, hd₂]

public theorem duhamel_sup {X : Type*} {G : ℝ → X → ℝ}
    (hG : ∀ z, Measurable (fun r => G r z))
    {τ a M B : ℝ} (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hB : 0 ≤ B)
    (h : ∀ r ∈ Ioo 0 τ, ∀ z, |G r z| ≤ B * ((Real.exp (-(a*M)))^2+τ-r)⁻¹) (z : X) :
    |∫ r in (0 : ℝ)..τ, G r z| ≤ B * (1 + 2*a*M) := by
  obtain ⟨hi,he⟩ := cutoff_integral hτ hτ₁ ha hM
  rw [intervalIntegral.integral_of_le hτ, integral_Ioc_eq_integral_Ioo, ← Real.norm_eq_abs]
  have hm := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := 0) (b := τ))
  have hj : IntegrableOn (fun r => G r z) (Ioo 0 τ) :=
    (hi.const_mul B).mono' (hG z).aestronglyMeasurable
      (hm.mono fun r hr => by simpa only [Real.norm_eq_abs] using h r hr z)
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hj.norm (hi.const_mul B)
    (hm.mono fun r hr => by simpa only [Real.norm_eq_abs] using h r hr z)).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left he hB

/-- Smoothing through the time integral, with the integrable square-root envelope. -/
public theorem duhamel_spatial {n : ℕ} {l : ℝ≥0∞}
    {G : ℝ → (Fin n → Plane) → ℝ} (hG : ∀ z, Measurable (fun r => G r z))
    {τ B K : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hK : 0 ≤ K)
    (hB : ∀ r ∈ Ioo 0 τ, ∀ z, |G r z| ≤ B)
    (hc : ∀ r ∈ Ioo 0 τ, ContDiff ℝ 1 (G r))
    (hD : ∀ r ∈ Ioo 0 τ, ∀ z, ‖fderiv ℝ (G r) z‖ ≤
      K * (1 + (∑ i, torusNorm l (z i)) + (Real.sqrt (τ-r))⁻¹)) :
    ContDiff ℝ 1 (fun z => ∫ r in (0 : ℝ)..τ, G r z) ∧
      ∀ z, ‖fderiv ℝ (fun z => ∫ r in (0 : ℝ)..τ, G r z) z‖ ≤
        (3*K) * (1 + ∑ i, torusNorm l (z i)) := by
  let V := Fin n → Plane
  let μ : Measure ℝ := volume.restrict (Ioo 0 τ)
  let F (z : V) (r : ℝ) := G r z
  let F' (z : V) (r : ℝ) := fderiv ℝ (G r) z
  have hμ : IsFiniteMeasure μ := ⟨by simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioo,
    ENNReal.ofReal_lt_top]⟩
  have hr : ∀ᵐ r ∂μ, r ∈ Ioo 0 τ := ae_restrict_mem measurableSet_Ioo
  have hFin (z : V) : Integrable (F z) μ :=
    (integrable_const B).mono' (hG z).aestronglyMeasurable (hr.mono fun r hr =>
      (Real.norm_eq_abs _).symm ▸ hB r hr z)
  have hdif : ∀ᵐ r ∂μ, ∀ z, DifferentiableAt ℝ (G r) z :=
    hr.mono fun r hr z => (hc r hr).differentiable (by norm_num) z
  have hF' (z : V) : AEStronglyMeasurable (F' z) μ := aeStronglyMeasurable_fderiv_param hG hdif z
  have hDiff : ∀ᵐ r ∂μ, ∀ z, HasFDerivAt (F · r) (F' z r) z :=
    hdif.mono fun r h z => (h z).hasFDerivAt
  have hCont : ∀ᵐ r ∂μ, Continuous (fun z => F' z r) :=
    hr.mono fun r hr => (hc r hr).continuous_fderiv (by norm_num)
  have hInv : Integrable (fun r => (Real.sqrt (τ-r))⁻¹) μ := integrable_invSqrt τ
  have hBound (z : V) :
      ∃ U ∈ 𝓝 z, ∃ b : ℝ → ℝ, Integrable b μ ∧ ∀ᵐ r ∂μ, ∀ y ∈ U, ‖F' y r‖ ≤ b r := by
    refine ⟨ball z 1, ball_mem_nhds _ zero_lt_one,
      fun r => K * (1 + n*(1+‖z‖) + (Real.sqrt (τ-r))⁻¹),
      ((integrable_const _).add hInv).const_mul K, ?_⟩
    filter_upwards [hr] with r hr y hy
    have hy' : ‖y‖ ≤ 1+‖z‖ := by
      have htri := norm_add_le (y-z) z
      rw [sub_add_cancel] at htri
      rw [mem_ball, dist_eq_norm] at hy
      linarith
    have hsum : (∑ i, torusNorm l (y i)) ≤ n*(1+‖z‖) := by
      calc
        _ ≤ ∑ _i : Fin n, (1+‖z‖) := Finset.sum_le_sum fun i _ =>
          (show torusNorm l (y i) ≤ ‖y i‖ from by
            simpa only [torusNorm, dist_zero_right] using
              (infDist_le_dist_of_mem (x := y i) (WeightAux.zero_mem_lattice l))).trans
            ((norm_le_pi_norm y i).trans hy')
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (hD r hr y).trans (mul_le_mul_of_nonneg_left (by linarith) hK)
  obtain ⟨hcd,he⟩ := smooth_integral hFin hF' hDiff hCont hBound
  have hEq : (fun z => ∫ r in (0 : ℝ)..τ, G r z) = fun z => ∫ r, F z r ∂μ := by
    funext z
    rw [intervalIntegral.integral_of_le hτ.le, integral_Ioc_eq_integral_Ioo]
  rw [hEq]
  refine ⟨hcd, fun z => ?_⟩
  rw [he z]
  let Z := 1 + ∑ i, torusNorm l (z i)
  have hZ : 1 ≤ Z := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => infDist_nonneg)
  have hb : Integrable (fun r => K*(Z + (Real.sqrt (τ-r))⁻¹)) μ :=
    ((integrable_const _).add hInv).const_mul K
  have hi : Integrable (F' z) μ := hb.mono' (hF' z) (hr.mono fun r hr => hD r hr z)
  apply (norm_integral_le_integral_norm _).trans ((integral_mono_ae hi.norm hb
    (hr.mono fun r hr => hD r hr z)).trans ?_)
  rw [integral_const_mul, integral_add (integrable_const _) hInv]
  change K * ((∫ _ in Ioo 0 τ, Z) + ∫ r in Ioo 0 τ, (Real.sqrt (τ-r))⁻¹) ≤ _
  rw [integral_invSqrt_Ioo hτ.le, setIntegral_const, measureReal_def, Real.volume_Ioo,
    sub_zero, ENNReal.toReal_ofReal hτ.le, smul_eq_mul]
  have hs : Real.sqrt τ ≤ 1 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  have hf : τ * Z ≤ Z := mul_le_of_le_one_left (by linarith) hτ₁
  calc
    _ ≤ K * (3*Z) := mul_le_mul_of_nonneg_left (by linarith) hK
    _ = _ := by ring

/-- The block-gradient star norm is controlled by the full derivative bound. -/
public theorem starNorm_upper {l : ℝ≥0∞} {n : ℕ} {f : (Fin n → Plane) → ℝ} {B L : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hb : ∀ X, |f X| ≤ B)
    (hl : ∀ X, ‖fderiv ℝ f X‖ ≤ L * (1 + ∑ i, torusNorm l (X i))) :
    starNorm l f ≤ ENNReal.ofReal (B + n*L) := by
  unfold starNorm
  rw [ENNReal.ofReal_add hB (by positivity)]
  apply add_le_add
  · exact iSup_le fun X => by rw [← ofReal_norm, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (hb X)
  · apply iSup_le
    intro X
    let A := 1 + ∑ i, torusNorm l (X i)
    have hA : 0 < A := zero_lt_one.trans_le (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => infDist_nonneg))
    have hD (i : Fin n) : ‖(fderiv ℝ f X).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin n => Plane) i)‖ ≤ L*A :=
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right
        (norm_nonneg _) (ContinuousLinearMap.norm_single_le_one ℝ _ _))).trans (hl X)
    have hs : Real.sqrt (∑ i, ‖(fderiv ℝ f X).comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin n => Plane) i)‖^2) ≤ (n*L)*A := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      calc
        _ ≤ ∑ _i : Fin n, (L*A)^2 := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hD i) 2
        _ = (n:ℝ)*(L*A)^2 := by simp
        _ ≤ _ := by
          have hnn : (n : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
          calc
            _ ≤ (n:ℝ)^2*(L*A)^2 := mul_le_mul_of_nonneg_right hnn (sq_nonneg _)
            _ = _ := by ring
    change ENNReal.ofReal _ / ENNReal.ofReal A ≤ _
    rw [← ENNReal.ofReal_div_of_pos hA]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hA).mpr hs)

end KPZ.Trial
