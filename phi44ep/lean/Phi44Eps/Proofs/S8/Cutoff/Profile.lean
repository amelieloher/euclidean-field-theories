module

public import Phi44Eps.Statements.S8.GaussianCutoff
import Phi44Eps.Proofs.Foundations.Kernels.PowerIntegral
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The function `F` of the Gaussian field with cutoff

The target is `cutoffProfileEquation` (`paper/phi44eps.tex`, e.crit.F, line 2484, and e.crit.Fode, line 2595). With `β = α/2` the derivative is
`F'(s) = c_α ∫_0^1 e^{-ts} t^{-β} dt`, by differentiation under the integral. So `F` is smooth and increases, and an integration by parts gives the equation. The second formula follows from
`s^β = c_α ∫_0^∞ (1 - e^{-ts}) t^{-1-β} dt`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace Phi44Eps.Proofs

namespace Cutoff

/-- The bounds of `β = α/2`. -/
theorem half_alphaExp_bounds {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) : 3 / 4 ≤ alphaExp ε / 2 ∧ alphaExp ε / 2 ≤ 4 / 5 := by
  unfold alphaExp
  constructor <;> linarith

theorem subordConst_pos {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) : 0 < subordConst ε := by
  obtain ⟨h1, h2⟩ := half_alphaExp_bounds hε hε1
  exact div_pos (by linarith) (Real.Gamma_pos_of_pos (by linarith))

/-- `F(0) = 1/Γ(1-β)` and `c_α = β F(0)`. -/
theorem subordConst_eq (ε : ℝ) : subordConst ε = alphaExp ε / 2 * cutoffProfile ε 0 := by
  rw [cutoffProfile_zero, subordConst, div_eq_mul_inv]

theorem cutoffProfile_zero_pos {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) : 0 < cutoffProfile ε 0 := by
  obtain ⟨h1, h2⟩ := half_alphaExp_bounds hε hε1
  rw [cutoffProfile_zero]
  exact inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))

private theorem integrableOn_rpow {γ : ℝ} (hγ : -1 < γ) : IntegrableOn (fun t : ℝ => t ^ γ) (Ioc 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (intervalIntegral.intervalIntegrable_rpow' hγ)

private theorem exp_le {s t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : Real.exp (-t * s) ≤ Real.exp |s| := by
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_neg, abs_of_pos ht.1]
  exact mul_le_of_le_one_left (abs_nonneg s) ht.2

private theorem integrableOn_exp {γ : ℝ} (hγ : -1 < γ) (s : ℝ) : IntegrableOn (fun t : ℝ => Real.exp (-t * s) * t ^ γ) (Ioc 0 1) := by
  refine ((integrableOn_rpow hγ).const_mul (Real.exp |s|)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht => ?_))
  have hp : 0 ≤ t ^ γ := Real.rpow_nonneg ht.1.le _
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hp)]
  exact mul_le_mul_of_nonneg_right (exp_le ht) hp

private theorem abs_one_sub_exp_le {s t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : |1 - Real.exp (-t * s)| ≤ t * (|s| * Real.exp |s|) := by
  have h1 := Real.add_one_le_exp (-t * s)
  have h2 := Real.add_one_le_exp (t * s)
  have h3 : Real.exp (-t * s) * Real.exp (t * s) = 1 := by rw [← Real.exp_add]; simp
  have h4 := exp_le (s := s) ht
  have h5 : (1 : ℝ) ≤ Real.exp |s| := Real.one_le_exp (abs_nonneg s)
  have hts : |t * s| = t * |s| := by rw [abs_mul, abs_of_pos ht.1]
  have h6 : 0 ≤ t * |s| := mul_nonneg ht.1.le (abs_nonneg s)
  have h7 : Real.exp (-t * s) - 1 ≤ t * |s| * Real.exp (-t * s) := by
    have h8 : Real.exp (-t * s) * (t * s + 1) ≤ 1 := (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans_eq h3
    have h9 : -(t * s) ≤ t * |s| := hts ▸ neg_le_abs (t * s)
    linarith [mul_le_mul_of_nonneg_right h9 (Real.exp_pos (-t * s)).le]
  have h10 : t * s ≤ t * |s| := hts ▸ le_abs_self (t * s)
  rw [← mul_assoc, abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left h4 h6]
  · linarith [mul_le_mul_of_nonneg_left h5 h6]

private theorem rpow_neg_one_sub {β t : ℝ} (ht : 0 < t) : t * t ^ (-1 - β) = t ^ (-β) := by
  nth_rewrite 1 [← Real.rpow_one t]
  rw [← Real.rpow_add ht]
  congr 1
  ring

private theorem integrableOn_one_sub {β : ℝ} (hβ : β < 1) (s : ℝ) :
    IntegrableOn (fun t : ℝ => (1 - Real.exp (-t * s)) * t ^ (-1 - β)) (Ioc 0 1) := by
  refine ((integrableOn_rpow (γ := -β) (by linarith)).const_mul (|s| * Real.exp |s|)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht => ?_))
  have hp : 0 ≤ t ^ (-1 - β) := Real.rpow_nonneg ht.1.le _
  rw [norm_mul, Real.norm_of_nonneg hp, ← rpow_neg_one_sub ht.1, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (abs_one_sub_exp_le ht) hp).trans_eq (by ring)

/-- The integral `∫_0^1 e^{-ts} t^γ dt`. -/
private noncomputable def expInt (γ s : ℝ) : ℝ := ∫ t in Ioc (0 : ℝ) 1, Real.exp (-t * s) * t ^ γ

private theorem hasDerivAt_exp_neg (t s : ℝ) : HasDerivAt (fun s => Real.exp (-t * s)) (-(t * Real.exp (-t * s))) s := by
  have h : HasDerivAt (fun s : ℝ => -t * s) (-t * 1) s := (hasDerivAt_id s).const_mul (-t)
  exact h.exp.congr_deriv (by ring)

private theorem abs_le_of_mem_ball {s u : ℝ} (hu : u ∈ Metric.ball s 1) : |u| ≤ |s| + 1 := by
  rw [Metric.mem_ball, Real.dist_eq] at hu
  linarith [abs_sub_abs_le_abs_sub u s]

private theorem hasDerivAt_expInt {γ : ℝ} (hγ : -1 < γ) (s : ℝ) : HasDerivAt (expInt γ) (-expInt (γ + 1) s) s := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc (0 : ℝ) 1)) (x₀ := s) (s := Metric.ball s 1)
    (F := fun s t => Real.exp (-t * s) * t ^ γ) (F' := fun s t => -(Real.exp (-t * s) * t ^ (γ + 1)))
    (bound := fun t => Real.exp (|s| + 1) * t ^ (γ + 1)) (Metric.ball_mem_nhds s one_pos)
    (.of_forall fun u => (integrableOn_exp hγ u).aestronglyMeasurable) (integrableOn_exp hγ s)
    (integrableOn_exp (by linarith) s).neg.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht u hu => by
      have hp : 0 ≤ t ^ (γ + 1) := Real.rpow_nonneg ht.1.le _
      rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hp)]
      exact mul_le_mul_of_nonneg_right ((exp_le ht).trans (Real.exp_le_exp.mpr (abs_le_of_mem_ball hu))) hp))
    ((integrableOn_rpow (by linarith)).const_mul _)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht u _ => by
      refine ((hasDerivAt_exp_neg t u).mul_const (t ^ γ)).congr_deriv ?_
      rw [Real.rpow_add ht.1, Real.rpow_one]
      ring))
  refine h.2.congr_deriv ?_
  rw [integral_neg, expInt]

private theorem contDiff_expInt (n : ℕ) : ∀ {γ : ℝ}, -1 < γ → ContDiff ℝ n (expInt γ) := by
  induction n with
  | zero => exact fun hγ => contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_expInt hγ s).continuousAt)
  | succ n ih =>
    intro γ hγ
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun s => (hasDerivAt_expInt hγ s).differentiableAt, fun h => absurd h (by simp), ?_⟩
    rw [show deriv (expInt γ) = fun s => -expInt (γ + 1) s from funext fun s => (hasDerivAt_expInt hγ s).deriv]
    exact (ih (by linarith)).neg

/-- The derivative of `F`. -/
private theorem hasDerivAt_cutoffProfile {ε : ℝ} (hβ : alphaExp ε / 2 < 1) (s : ℝ) :
    HasDerivAt (cutoffProfile ε) (subordConst ε * expInt (-(alphaExp ε / 2)) s) s := by
  unfold cutoffProfile
  set β := alphaExp ε / 2
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc (0 : ℝ) 1)) (x₀ := s) (s := Metric.ball s 1)
    (F := fun s t => (1 - Real.exp (-t * s)) * t ^ (-1 - β)) (F' := fun s t => Real.exp (-t * s) * t ^ (-β))
    (bound := fun t => Real.exp (|s| + 1) * t ^ (-β)) (Metric.ball_mem_nhds s one_pos)
    (.of_forall fun u => (integrableOn_one_sub hβ u).aestronglyMeasurable) (integrableOn_one_sub hβ s)
    (integrableOn_exp (by linarith) s).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht u hu => by
      have hp : 0 ≤ t ^ (-β) := Real.rpow_nonneg ht.1.le _
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hp)]
      exact mul_le_mul_of_nonneg_right ((exp_le ht).trans (Real.exp_le_exp.mpr (abs_le_of_mem_ball hu))) hp))
    ((integrableOn_rpow (by linarith)).const_mul _)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht u _ => by
      refine (((hasDerivAt_exp_neg t u).const_sub 1).mul_const (t ^ (-1 - β))).congr_deriv ?_
      rw [← rpow_neg_one_sub ht.1]
      ring))
  exact (h.2.const_mul (subordConst ε)).const_add _

/-- The integration by parts for (e.crit.Fode): `s ∫_0^1 e^{-ts} t^{-β} dt - β ∫_0^1 (1 - e^{-ts}) t^{-1-β} dt = 1 - e^{-s}`. -/
private theorem parts {β : ℝ} (hβ : β < 1) (s : ℝ) :
    s * expInt (-β) s - β * ∫ t in Ioc (0 : ℝ) 1, (1 - Real.exp (-t * s)) * t ^ (-1 - β) = 1 - Real.exp (-s) := by
  have h1 := (integrableOn_exp (γ := -β) (by linarith) s).const_mul s
  have h2 := (integrableOn_one_sub hβ s).const_mul β
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt (fun t : ℝ => (1 - Real.exp (-t * s)) * t ^ (-β))
      (s * (Real.exp (-t * s) * t ^ (-β)) - β * ((1 - Real.exp (-t * s)) * t ^ (-1 - β))) t := by
    have he : HasDerivAt (fun t : ℝ => -t * s) (-1 * s) t := (hasDerivAt_neg t).mul_const s
    refine ((he.exp.const_sub 1).mul (Real.hasDerivAt_rpow_const (p := -β) (Or.inl ht.1.ne'))).congr_deriv ?_
    rw [show -β - 1 = -1 - β by ring]
    ring
  have h0 : Tendsto (fun t : ℝ => (1 - Real.exp (-t * s)) * t ^ (-β)) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ => |s| * Real.exp |s| * t ^ (1 - β)) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun t : ℝ => |s| * Real.exp |s| * t ^ (1 - β)) (𝓝 0) (𝓝 (|s| * Real.exp |s| * (0 : ℝ) ^ (1 - β))) :=
        ((Real.continuousAt_rpow_const 0 (1 - β) (Or.inr (by linarith))).tendsto).const_mul _
      rw [Real.zero_rpow (by linarith), mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have hp : 0 ≤ t ^ (-β) := Real.rpow_nonneg ht.1.le _
    rw [norm_mul, Real.norm_of_nonneg hp, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (abs_one_sub_exp_le ht) hp).trans_eq ?_
    rw [sub_eq_add_neg, Real.rpow_add ht.1, Real.rpow_one]
    ring
  have hone : Tendsto (fun t : ℝ => (1 - Real.exp (-t * s)) * t ^ (-β)) (𝓝[<] 1) (𝓝 (1 - Real.exp (-s))) := by
    have hc : ContinuousAt (fun t : ℝ => (1 - Real.exp (-t * s)) * t ^ (-β)) 1 :=
      ContinuousAt.mul (by fun_prop) (Real.continuousAt_rpow_const 1 (-β) (Or.inl one_ne_zero))
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa using h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto one_pos hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (h1.sub h2)) h0 hone
  rw [intervalIntegral.integral_of_le zero_le_one, integral_sub h1 h2, integral_const_mul, integral_const_mul, sub_zero] at h
  exact h

private theorem expInt_nonneg (γ s : ℝ) : 0 ≤ expInt γ s :=
  setIntegral_nonneg measurableSet_Ioc fun _ ht => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.1.le _)

private theorem expInt_le {β s : ℝ} (hβ : β < 1) (hs : 0 ≤ s) : expInt (-β) s ≤ (1 - β)⁻¹ := by
  have h : ∫ t in Ioc (0 : ℝ) 1, t ^ (-β) = (1 - β)⁻¹ := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by linarith)]
    rw [sub_zero, one_div, neg_add_eq_sub]
  rw [← h]
  refine setIntegral_mono_on (integrableOn_exp (by linarith) s) (integrableOn_rpow (by linarith)) measurableSet_Ioc fun t ht => ?_
  refine mul_le_of_le_one_left (Real.rpow_nonneg ht.1.le _) (Real.exp_le_one_iff.mpr ?_)
  rw [neg_mul]
  exact neg_nonpos.mpr (mul_nonneg ht.1.le hs)

theorem monotone_cutoffProfile {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) : Monotone (cutoffProfile ε) := by
  have hβ : alphaExp ε / 2 < 1 := by linarith [(half_alphaExp_bounds hε hε1).2]
  refine monotone_of_deriv_nonneg (fun s => (hasDerivAt_cutoffProfile hβ s).differentiableAt) fun s => ?_
  rw [(hasDerivAt_cutoffProfile hβ s).deriv]
  exact mul_nonneg (subordConst_pos hε hε1).le (expInt_nonneg _ _)

theorem continuous_cutoffProfile {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) : Continuous (cutoffProfile ε) :=
  continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_cutoffProfile (by linarith [(half_alphaExp_bounds hε hε1).2]) s).continuousAt

/-- `c_α ∫_1^∞ t^{-1-β} dt = F(0)`. -/
private theorem integral_tail {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) :
    subordConst ε * ∫ t in Ioi (1 : ℝ), t ^ (-1 - alphaExp ε / 2) = cutoffProfile ε 0 := by
  obtain ⟨h1, _⟩ := half_alphaExp_bounds hε hε1
  rw [integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow, subordConst_eq, show -1 - alphaExp ε / 2 + 1 = -(alphaExp ε / 2) by ring,
    neg_div_neg_eq]
  rw [mul_one_div, mul_div_cancel_left₀ _ (by linarith : alphaExp ε / 2 ≠ 0)]

private theorem div_mul_div_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (X : ℝ) : a / b * (b / a * X) = X := by field_simp

/-- The second formula in (e.crit.Fode). -/
theorem cutoffProfile_eq {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) {s : ℝ} (hs : 0 ≤ s) :
    cutoffProfile ε s = s ^ (alphaExp ε / 2) + subordConst ε * ∫ t in Ioi (1 : ℝ), Real.exp (-t * s) * t ^ (-1 - alphaExp ε / 2) := by
  have hc := subordConst_eq ε
  have htail := integral_tail hε hε1
  obtain ⟨h1, h2⟩ := half_alphaExp_bounds hε hε1
  have hG : 0 < Real.Gamma (1 - alphaExp ε / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hI := Kernels.integral_one_sub_exp (β := alphaExp ε / 2) (by linarith) (by linarith) hs
  have hint := Kernels.integrableOn_one_sub_exp (β := alphaExp ε / 2) (by linarith) (by linarith) hs
  have hpow : IntegrableOn (fun t : ℝ => t ^ (-1 - alphaExp ε / 2)) (Ioi 1) := integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  have hsplit := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hint.mono_set (fun t ht => ht.1))
    (hint.mono_set (Ioi_subset_Ioi (zero_le_one' ℝ)))
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one, hI] at hsplit
  have hsub : ∫ t in Ioi (1 : ℝ), (1 - Real.exp (-t * s)) * t ^ (-1 - alphaExp ε / 2) =
      (∫ t in Ioi (1 : ℝ), t ^ (-1 - alphaExp ε / 2)) - ∫ t in Ioi (1 : ℝ), Real.exp (-t * s) * t ^ (-1 - alphaExp ε / 2) := by
    have he : IntegrableOn (fun t : ℝ => Real.exp (-t * s) * t ^ (-1 - alphaExp ε / 2)) (Ioi 1) :=
      (hpow.sub (hint.mono_set (Ioi_subset_Ioi (zero_le_one' ℝ)))).congr (.of_forall fun t => by simp only [Pi.sub_apply]; ring)
    rw [← integral_sub hpow he]
    congr 1
    funext t
    ring
  rw [hsub] at hsplit
  have hs' : s ^ (alphaExp ε / 2) = subordConst ε * (Real.Gamma (1 - alphaExp ε / 2) / (alphaExp ε / 2) * s ^ (alphaExp ε / 2)) := by
    exact (div_mul_div_mul (by linarith) hG.ne' _).symm
  rw [cutoffProfile_zero] at htail
  rw [cutoffProfile, hs', hsplit, ← htail]
  ring

end Cutoff

open Cutoff

/-- **The equation of `F`** (`Phi44Eps.CutoffProfileEquation.Stmt`, line 2595). -/
theorem cutoffProfileEquation : Phi44Eps.CutoffProfileEquation.Stmt := by
  obtain ⟨m, hm, M, -, hΓ⟩ := KernelBounds.exists_Gamma_bounds
  refine ⟨4 / m, fun ε hε hε1 => ?_⟩
  obtain ⟨h1, h2⟩ := half_alphaExp_bounds hε hε1
  have hβ : alphaExp ε / 2 < 1 := by linarith
  have hd := hasDerivAt_cutoffProfile hβ
  have hderiv : deriv (cutoffProfile ε) = fun s => subordConst ε * expInt (-(alphaExp ε / 2)) s := funext fun s => (hd s).deriv
  have hc := subordConst_pos hε hε1
  refine ⟨?_, cutoffProfile_zero ε, cutoffProfile_zero_pos hε hε1, (monotone_cutoffProfile hε hε1).monotoneOn _, fun s hs => ?_, fun s => ?_,
    fun s hs => cutoffProfile_eq hε hε1 hs⟩
  · rw [contDiff_infty_iff_deriv, hderiv]
    exact ⟨fun s => (hd s).differentiableAt, contDiff_const.mul (contDiff_infty.mpr fun n => contDiff_expInt n (by linarith))⟩
  · rw [hderiv]
    dsimp only
    rw [abs_of_nonneg (mul_nonneg hc.le (expInt_nonneg _ _))]
    have hc1 : subordConst ε ≤ 4 / 5 / m := by
      unfold subordConst
      exact div_le_div₀ (by norm_num) h2 hm (hΓ _ ⟨by linarith, by linarith⟩).1
    have he : expInt (-(alphaExp ε / 2)) s ≤ 5 := (expInt_le hβ hs).trans (inv_le_of_inv_le₀ (by norm_num) (by linarith))
    calc _ ≤ 4 / 5 / m * 5 := mul_le_mul hc1 he (expInt_nonneg _ _) (by positivity)
      _ = 4 / m := by ring
  · have hp := parts hβ s
    have hF : cutoffProfile ε s = cutoffProfile ε 0 +
        subordConst ε * ∫ t in Ioc (0 : ℝ) 1, (1 - Real.exp (-t * s)) * t ^ (-1 - alphaExp ε / 2) := by
      rw [cutoffProfile_zero, cutoffProfile]
    rw [hderiv, hF]
    dsimp only
    linear_combination 2 * subordConst ε * hp + 2 * (1 - Real.exp (-s)) * subordConst_eq ε

end Phi44Eps.Proofs
