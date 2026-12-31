module

public import Phi44Eps.Proofs.S7.Norms.Family
public import Phi44Eps.Proofs.S8.Profile.Moments
public import Phi44Eps.Statements.S8.GaussianComparison
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S5.SourceLimit.Decay
import Phi44Eps.Proofs.S7.Bounds.ProfileSums
import Phi44Eps.Proofs.S7.Norms.Majorants
import Phi44Eps.Proofs.S8.Cutoff.ExpMoment
import Phi44Eps.Proofs.S8.Cutoff.Flow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Derivatives of sums over the lattice

Paper `paper/phi44eps.tex`, line 2539 (e.crit.duhamel). The weights of `P_R` and of `P_R⁰`, and their difference quotients in `R`, have a common summable bound with every polynomial weight. So a sum of these weights
against a function of polynomial growth may be differentiated term by term. For `P_R⁰` the bound comes from the equation of `G_R⁰`: `G_R⁰` increases with `R`, and `K_R` is bounded by one exponential.
-/

public section

open Set Filter
open scoped Topology ENNReal

namespace Phi44Eps.Proofs.Comparison

open NormFlow (LipFamily)

/-- Differentiation term by term. -/
theorem hasDerivAt_tsum_mul {R C : ℝ} {ω : Site → ℝ} {E : ℝ → Site → ℝ} {E' ψ : Site → ℝ} (h : LipFamily R ω E) (hd : ∀ x, HasDerivAt (fun r => E r x) (E' x) R)
    (hC : 0 ≤ C) (hψ : ∀ x, |ψ x| ≤ C * ω x) : HasDerivAt (fun r => ∑' x, ψ x * E r x) (∑' x, ψ x * E' x) R := by
  obtain ⟨M, hM, h⟩ := h
  have hterm {a b : ℝ} {x : Site} (hab : |a| * ω x ≤ b) : ‖ψ x * a‖ ≤ C * b := by
    rw [Real.norm_eq_abs, abs_mul]
    calc |ψ x| * |a| ≤ C * ω x * |a| := mul_le_mul_of_nonneg_right (hψ x) (abs_nonneg _)
      _ = C * (|a| * ω x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hab hC
  have hs : ∀ᶠ r in 𝓝 R, Summable fun x => ψ x * E r x := h.mono fun r hr => Summable.of_norm_bounded (hM.mul_left C) fun x => hterm (hr x).1
  have hsR := hs.self_of_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : Tendsto (fun r => ∑' x, ψ x * slope (fun r => E r x) R r) (𝓝[≠] R) (𝓝 (∑' x, ψ x * E' x)) := by
    refine tendsto_tsum_of_dominated_convergence (hM.mul_left C) (fun x => (hasDerivAt_iff_tendsto_slope.1 (hd x)).const_mul (ψ x)) ?_
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hne x
    have h0 : 0 < |r - R| := abs_pos.2 (sub_ne_zero.2 hne)
    refine hterm ?_
    rw [slope_def_field, abs_div, div_mul_eq_mul_div, div_le_iff₀ h0, mul_comm (M x)]
    exact (hr x).2
  refine h1.congr' ?_
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds] with r hr
  rw [slope_def_field, ← hr.tsum_sub hsR, ← tsum_div_const]
  refine tsum_congr fun x => ?_
  rw [slope_def_field]
  ring

/-! ### The Gaussian field -/

theorem NormLE.unit {t A : ℝ} {k : ℕ} {f : Site → ℝ} (ht : 1 ≤ t) (hf : NormLE t k f A) : NormLE 1 k f (t ^ k * A) := by
  have ht0 : 0 < t := one_pos.trans_le ht
  refine normLE_of_le one_pos (hf.summable.mul_left (t ^ k)) (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hf.le (by positivity)) fun x => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [wt, wt, ← mul_pow, div_one, mul_add, mul_one, mul_div_cancel₀ _ ht0.ne']
  exact pow_le_pow_left₀ (by linarith [Present.siteNorm_nonneg x]) (by linarith) k

/-- One exponential bounds the kernels `K_r`, `1 ≤ r ≤ S`. -/
private theorem exists_kernel_majorant {S : ℝ} (hS : 1 ≤ S) (m : ℕ) : ∃ (E : Site → ℝ) (A : ℝ), (∀ x, 0 ≤ E x) ∧ NormLE 1 m E A ∧ ∀ r ∈ Icc 1 S, ∀ x, smoothingKernel r x ≤ E x := by
  obtain ⟨C, hC⟩ := heatKernelBounds.1 0 1 one_pos
  have hS0 : 0 < S := one_pos.trans_le hS
  have h1 := (SourceLimit.summable_exp_mul_pow (inv_pos.2 hS0) m).mul_left |C|
  refine ⟨fun x => |C| * Real.exp (-(S⁻¹ * siteNorm x)), _, fun x => by positivity, normLE_of_le one_pos h1 le_rfl fun x => ?_, fun r hr x => ?_⟩
  · rw [abs_of_nonneg (by positivity), wt, div_one, mul_assoc]
  · have hr0 : 0 < r := one_pos.trans_le hr.1
    have h2 := hC (r ^ 2) (one_le_pow₀ hr.1) x [] rfl
    rw [Real.sqrt_sq hr0.le, one_mul] at h2
    refine (le_abs_self _).trans (h2.trans ?_)
    have h3 : (r ^ 2) ^ (-((3 + ((0 : ℕ) : ℝ)) / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ hr.1) (by norm_num)
    have h4 : C * (r ^ 2) ^ (-((3 + ((0 : ℕ) : ℝ)) / 2)) ≤ |C| :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans (mul_le_of_le_one_right (abs_nonneg _) h3)
    refine mul_le_mul h4 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
    have h5 : S⁻¹ * siteNorm x ≤ siteNorm x / r := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hr0 hr.2) (Present.siteNorm_nonneg x)
    linarith

theorem hasDerivAt_cutMass (ε : ℝ) {r : ℝ} (hr : 0 < r) : HasDerivAt (cutMass ε) (r⁻¹ * (-(alphaExp ε * cutMass ε r))) r := by
  have h := (Real.hasDerivAt_rpow_const (p := -alphaExp ε) (.inl hr.ne')).div_const (Real.Gamma (1 - alphaExp ε / 2))
  refine h.congr_deriv ?_
  rw [cutMass, Real.rpow_sub_one hr.ne']
  ring

private theorem siteConv_mono {f f' h h' : Site → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hh0 : ∀ x, 0 ≤ h x) (hf : ∀ x, f x ≤ f' x) (hh : ∀ x, h x ≤ h' x) (hs : Summable f') (hs' : Summable h') (x : Site) :
    siteConv f h x ≤ siteConv f' h' x := by
  have h1 (y : Site) : f y * h (x - y) ≤ f' y * h' (x - y) := mul_le_mul (hf y) (hh _) (hh0 _) ((hf0 y).trans (hf y))
  have h2 := summable_conv_term hs hs' x
  exact (Summable.of_nonneg_of_le (fun y => mul_nonneg (hf0 y) (hh0 _)) h1 h2).tsum_le_tsum h1 h2

section Free

variable {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5)
include hε hε1

theorem summable_green {r : ℝ} (hr : 0 < r) : Summable (gaussianCutKernel ε r) := ((gaussianCutoffKernel ε hε hε1).1 r hr).2.1.summable

theorem green_nonneg {r : ℝ} (hr : 0 < r) (x : Site) : 0 ≤ gaussianCutKernel ε r x := ((gaussianCutoffKernel ε hε hε1).1 r hr).1 x

/-- The equation of `G_R⁰` with iterated convolutions. -/
theorem hasDerivAt_green {r : ℝ} (hr : 0 < r) (x : Site) : HasDerivAt (fun r => gaussianCutKernel ε r x)
    (r⁻¹ * (alphaExp ε * cutMass ε r * siteConv (siteConv (gaussianCutKernel ε r) (smoothingKernel r)) (gaussianCutKernel ε r) x)) r := by
  have h := (((gaussianCutoffKernel ε hε hε1).1 r hr).2.2.2.2.2 x).2
  have hG := summable_green hε hε1 hr
  have hK : Summable (smoothingKernel r) := (Kernels.hasSum_heatKernel (sq_nonneg r)).summable
  rwa [← (siteConv_siteConv hG hK hG x).2.1] at h

private theorem green_mono (x : Site) : MonotoneOn (fun r => gaussianCutKernel ε r x) (Ioi 0) := by
  have hα : 0 ≤ alphaExp ε := by unfold alphaExp; linarith
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (fun r hr => (hasDerivAt_green hε hε1 hr x).continuousAt.continuousWithinAt)
    (fun r hr => (hasDerivAt_green hε hε1 (interior_subset hr) x).differentiableAt.differentiableWithinAt) fun r hr => ?_
  have hr0 : 0 < r := interior_subset hr
  have hG := green_nonneg hε hε1 hr0
  rw [(hasDerivAt_green hε hε1 hr0 x).deriv]
  have h1 := siteConv_nonneg (siteConv_nonneg hG (Kernels.heatKernel_nonneg (sq_nonneg r))) hG x
  have h2 := (Cutoff.cutMass_pos hε hε1 hr0).le
  change 0 ≤ siteConv (siteConv _ (smoothingKernel r)) _ x at h1
  positivity

/-- `G_r⁰` near the length `R > 1`, with a polynomial weight. -/
private theorem green_lipFamily {R : ℝ} (hR : 1 < R) (m : ℕ) : LipFamily R (wt 1 m) (gaussianCutKernel ε) := by
  have hS : 1 ≤ 2 * R := by linarith
  have hS0 : 0 < 2 * R := by linarith
  have hα : 0 ≤ alphaExp ε := by unfold alphaExp; linarith
  obtain ⟨E, A, hE0, hE, hKE⟩ := exists_kernel_majorant hS m
  set H := gaussianCutKernel ε (2 * R) with hH
  have hH0 : ∀ x, 0 ≤ H x := green_nonneg hε hε1 hS0
  have hd2 := Cutoff.cutMass_pos hε hε1 hS0
  obtain ⟨B, hB⟩ : ∃ B, NormLE 1 m H B := by
    obtain ⟨C, -, h⟩ := exists_free_norm m
    have h1 := ((h ε hε hε1 (2 * R) hS).unit hS).const_mul (cutMass ε (2 * R))⁻¹
    simp only [freeWeight, inv_mul_cancel_left₀ hd2.ne'] at h1
    exact ⟨_, h1⟩
  set D : Site → ℝ := siteConv (siteConv H E) H with hD
  have hDn := (hB.conv one_pos hE).conv one_pos hB
  have hD0 : ∀ x, 0 ≤ D x := siteConv_nonneg (siteConv_nonneg hH0 hE0) hH0
  have hd1 := Cutoff.cutMass_pos hε hε1 one_pos
  set c : ℝ := alphaExp ε * cutMass ε 1 with hc
  have hc0 : 0 ≤ c := by positivity
  have hle {r : ℝ} (hr : r ∈ Ioo 1 (2 * R)) (x : Site) : gaussianCutKernel ε r x ≤ H x :=
    green_mono hε hε1 x (one_pos.trans hr.1) hS0 hr.2.le
  have hder {r : ℝ} (hr : r ∈ Ioo 1 (2 * R)) (x : Site) :
      ‖r⁻¹ * (alphaExp ε * cutMass ε r * siteConv (siteConv (gaussianCutKernel ε r) (smoothingKernel r)) (gaussianCutKernel ε r) x)‖ ≤ c * D x := by
    have hr0 : 0 < r := one_pos.trans hr.1
    have hG0 := green_nonneg hε hε1 hr0
    have hK0 : ∀ x, 0 ≤ smoothingKernel r x := Kernels.heatKernel_nonneg (sq_nonneg r)
    have hdr := (Cutoff.cutMass_pos hε hε1 hr0).le
    have hHs := hB.summable' one_pos
    have hEs := hE.summable' one_pos
    have h1 := siteConv_mono (siteConv_nonneg hG0 hK0) hG0 (fun y => siteConv_mono hG0 hK0 (hle hr) (hKE r ⟨hr.1.le, hr.2.le⟩) hHs hEs y) (hle hr) (summable_siteConv hHs hEs) hHs x
    have h0 : 0 ≤ siteConv (siteConv (gaussianCutKernel ε r) (smoothingKernel r)) (gaussianCutKernel ε r) x := siteConv_nonneg (siteConv_nonneg hG0 hK0) hG0 x
    have h2 : cutMass ε r ≤ cutMass ε 1 := by
      have hΓ : 0 < Real.Gamma (1 - alphaExp ε / 2) := Real.Gamma_pos_of_pos (by unfold alphaExp; linarith)
      rw [cutMass, cutMass, Real.one_rpow]
      exact div_le_div_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos hr.1.le (by linarith)) hΓ.le
    rw [Real.norm_of_nonneg (by positivity)]
    calc _ ≤ 1 * (alphaExp ε * cutMass ε r * siteConv (siteConv (gaussianCutKernel ε r) (smoothingKernel r)) (gaussianCutKernel ε r) x) :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hr.1.le) (by positivity)
      _ ≤ _ := by
          rw [one_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h2 hα) h1 h0 hc0
  refine ⟨fun x => |H x| * wt 1 m x + c * (|D x| * wt 1 m x), hB.summable.add (hDn.summable.mul_left c), ?_⟩
  have hRm : R ∈ Ioo 1 (2 * R) := ⟨hR, by linarith⟩
  filter_upwards [Ioo_mem_nhds hRm.1 hRm.2] with r hr x
  have hw := (wt_pos one_pos m x).le
  have h1 : 0 ≤ |H x| * wt 1 m x := by positivity
  have h2 : 0 ≤ c * (|D x| * wt 1 m x) := by positivity
  constructor
  · rw [abs_of_nonneg (green_nonneg hε hε1 (one_pos.trans hr.1) x), abs_of_nonneg (hH0 x)] at *
    linarith [mul_le_mul_of_nonneg_right (hle hr x) hw]
  · have h3 := (convex_Ioo 1 (2 * R)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hasDerivAt_green hε hε1 (one_pos.trans hs.1) x).hasDerivWithinAt) (fun s hs => hder hs x) hRm hr
    simp only [Real.norm_eq_abs] at h3
    calc _ ≤ c * D x * |r - R| * wt 1 m x := mul_le_mul_of_nonneg_right h3 hw
      _ = |r - R| * (c * (|D x| * wt 1 m x)) := by rw [abs_of_nonneg (hD0 x)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

end Free

variable {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

/-- `v_r` near the length `R > 1`, with a polynomial weight. -/
theorem difference_lipFamily (hp : IsFlowParam ε g lam) {R : ℝ} (hR : 1 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (m : ℕ) :
    LipFamily R (wt 1 m) (profileDifference ε g lam) := by
  have hR0 : 0 < R := one_pos.trans hR
  have hw (x : Site) : 0 ≤ wt 1 m x := (wt_pos one_pos m x).le
  obtain ⟨c, hc, h1⟩ := NormFlow.profile_lipFamily hp hR0 hχ
  have h2 : LipFamily R (wt 1 m) fun r x => profileWeight ε g lam r x := by
    refine h1.weight (C := m.factorial * Real.exp c / c ^ m) (by positivity) fun x => ?_
    have h3 := Present.siteNorm_nonneg x
    have h4 := Real.pow_div_factorial_le_exp (c * (1 + siteNorm x)) (by positivity) m
    rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at h4
    rw [wt, div_one, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have h3 := (green_lipFamily hp.1 (hp.2.1.trans (by norm_num)) hR m).smul hw (hasDerivAt_cutMass ε hR0).differentiableAt.neg
  have h4 := h2.add h3 hw
  have he : (fun r x => profileWeight ε g lam r x + (-cutMass ε) r * gaussianCutKernel ε r x) = profileDifference ε g lam := by
    funext r x
    rw [profileDifference, Pi.neg_apply, neg_mul, sub_eq_add_neg]
  rwa [he] at h4

end Phi44Eps.Proofs.Comparison
