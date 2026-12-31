module

public import Phi44Eps.Defs.S7.WeakRegion
public import Phi44Eps.Statements.S7.FlowStatements
public import Phi44Eps.Proofs.S9.ZeroSource.Weighted
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S7.Bounds.Pairing
import Phi44Eps.Proofs.S7.Bounds.Profile
import Phi44Eps.Proofs.S7.Loops.Proof
import Phi44Eps.Proofs.S7.Norms.Majorants
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Scaled.Flow
import Phi44Eps.Proofs.S7.Scaled.Reindex
import Phi44Eps.Proofs.S7.Series.Decay
import Phi44Eps.Proofs.S7.Start.Proof
import Phi44Eps.Proofs.S7.Weak.Exit

/-!
# Exponential moments of `P_R`

Paper `paper/phi44eps.tex`, lines 2754–2768, Step 1 of the proof of Proposition 9.1. In units of `R` the sums `∑ₓ P_R(x) cosh_N(b x_k/R)` stay below `21/20` along the flow, for small `b` and for all `N`.
-/

public section

open Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ZeroSource

/-- The facts of Theorem 7.8(iv) on the lengths `[r₁, R₁]`. -/
structure Run (r₁ ε : ℝ) (g : ℝ≥0∞) (lam R₁ : ℝ) : Prop where
  param : IsFlowParam ε g lam
  strip : InStrip (1 / 10) ε g lam (Set.Icc r₁ R₁)
  coupling_le : ∀ R ∈ Set.Icc r₁ R₁, runningCoupling ε g lam R ≤ 1
  loop_le : ∀ R ∈ Set.Icc r₁ R₁, massLoop ε g lam R ≤ 1 / 100

variable {ε : ℝ} {g : ℝ≥0∞} {lam R r₁ R₁ : ℝ}

theorem Run.at (h1 : 1 ≤ r₁) (hh : Run r₁ ε g lam R₁) (hR : R ∈ Set.Icc r₁ R₁) :
    1 ≤ R ∧ cutSusceptibility ε g lam R < ⊤ ∧ ShapeSeriesConverge ε g lam R ∧ 0 ≤ massLoop ε g lam R ∧ massLoop ε g lam R ≤ 1 / 100 ∧
      0 ≤ alphaExp ε * runningMass ε g lam R ∧ alphaExp ε * runningMass ε g lam R ≤ 1.705 := by
  have hR1 := h1.trans hR.1
  obtain ⟨hχ, hy⟩ := hh.strip R hR
  obtain ⟨hs, h0, -⟩ := runningEquations ε g lam R hh.param (one_pos.trans_le hR1) hχ
  have hα := Present.alphaExp_bounds hh.param
  have hy' := abs_le.1 hy
  refine ⟨hR1, hχ, hs, h0, hh.loop_le R hR, ?_, ?_⟩
  · exact mul_nonneg (by linarith) (by linarith)
  · nlinarith [hy'.1, hy'.2, hα.1, hα.2]

theorem profile_neg (hp : IsFlowParam ε g lam) (hR : 0 < R) (x : Site) : profileWeight ε g lam R (-x) = profileWeight ε g lam R x := by
  rw [profileWeight, profileWeight, Scaled.twoPoint_neg hp hR]

/-- The exponential moment at the fixed length `r₁`, from Lemma 7.5. -/
private theorem exists_profile_start (h1 : 1 ≤ r₁) : ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}, IsFlowParam ε g lam → cutSusceptibility ε g lam r₁ < ⊤ →
    |runningMass ε g lam r₁ - 1| ≤ 1 / 10 → ∑' x, ENNReal.ofReal (profileWeight ε g lam r₁ x * Real.exp (c * siteNorm x)) ≤ ENNReal.ofReal K := by
  obtain ⟨c, hc, C, hC⟩ := fixedLengthBounds r₁ h1 1 le_rfl
  obtain ⟨m, hm, M, hM, hstrip⟩ := Present.exists_strip_bounds
  have hr0 : 0 < r₁ := one_pos.trans_le h1
  refine ⟨c, hc, m⁻¹ * |C|, by positivity, fun {ε g lam} hp hχ hy => ?_⟩
  have h := (hC ε g lam hp hχ hy).2.2.1
  simp only [Nat.sub_self, pow_zero, mul_one] at h
  have hχm : m ≤ cutChi ε g lam r₁ := by
    refine (hstrip ε g lam r₁ hp hy).1.trans ?_
    refine mul_le_of_le_one_left ENNReal.toReal_nonneg (Real.rpow_le_one_of_one_le_of_nonpos h1 ?_)
    linarith [(Present.alphaExp_bounds hp).1]
  have hG0 (x : Site) := FlowRunning.twoPoint_nonneg hp hr0 x
  have hV (x : Site) : signedCumulant (cutLaw ε g lam r₁ 0) (FlowSeries.pinnedPair x).1 = twoPoint (cutLaw ε g lam r₁ 0) x := by
    have h' := (FlowRunning.cumulant_pair hp hr0 (FlowSeries.pinnedPair x).1).trans
      (FlowRunning.pairMoment_cut hp hr0 ((FlowSeries.pinnedPair x).1 0) ((FlowSeries.pinnedPair x).1 1))
    change _ = twoPoint _ (x - 0) at h'
    rwa [sub_zero] at h'
  have hterm (x : Site) : ENNReal.ofReal (profileWeight ε g lam r₁ x * Real.exp (c * siteNorm x)) ≤
      ENNReal.ofReal m⁻¹ * ENNReal.ofReal (signedCumulant (cutLaw ε g lam r₁ 0) (FlowSeries.pinnedPair x).1 * Real.exp (c * familyNorm (FlowSeries.pinnedPair x).1)) := by
    rw [hV, FlowSeries.familyNorm_pinnedPair, ← ENNReal.ofReal_mul (inv_nonneg.2 hm.le), ← mul_assoc]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    rw [profileWeight, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hm hχm) (hG0 x)
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (inv_nonneg.2 hm.le)]
  refine mul_le_mul' le_rfl ?_
  refine (ENNReal.tsum_comp_le_tsum_of_injective FlowSeries.pinnedPair_injective fun x : PinnedFamily Site (2 * 1) =>
    ENNReal.ofReal (signedCumulant (cutLaw ε g lam r₁ 0) x.1 * Real.exp (c * familyNorm x.1))).trans ?_
  exact h.trans (ENNReal.ofReal_le_ofReal (le_abs_self C))

theorem abs_coord_le (x : Site) (k : Fin 3) : |(x k : ℝ)| ≤ siteNorm x := by
  have h := PiLp.norm_apply_le (siteToSpace x) k
  rwa [Real.norm_eq_abs] at h

/-- The sum `∑ₓ P_R(x) cosh_N(b x_k/R)`. -/
private noncomputable def M (ε : ℝ) (g : ℝ≥0∞) (lam b : ℝ) (N : ℕ) (k : Fin 3) (R : ℝ) : ℝ := ∑' x : Site, profileWeight ε g lam R x * coshN N (b * (x k : ℝ) / R)

/-- The differential inequality (line 2765) in terms of `M = 1 + u`. -/
private theorem hasDerivAt_M (h1 : 1 ≤ r₁) (hh : Run r₁ ε g lam R₁) (hR : R ∈ Set.Icc r₁ R₁) {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1 / 2) (N : ℕ) (k : Fin 3) :
    (Summable fun x : Site => profileWeight ε g lam R x * coshN N (b * (x k : ℝ) / R)) ∧ ∃ d, HasDerivAt (M ε g lam b N k) d R ∧
      d ≤ R⁻¹ * (alphaExp ε * runningMass ε g lam R * ((1 + 4 * b ^ 2) * M ε g lam b N k R ^ 2 - M ε g lam b N k R) + (massLoop ε g lam R - 2) * (M ε g lam b N k R - 1)) := by
  obtain ⟨hR1, hχ, hs, hρ0, -, ha0, -⟩ := hh.at h1 hR
  have hp := hh.param
  have hR0 : 0 < R := one_pos.trans_le hR1
  obtain ⟨c, hc, hlip⟩ := NormFlow.profile_lipFamily hp hR0 hχ
  have hd := (scaledFlow ε g lam R hp hR0 hχ).2.1
  have hη0 := (loopMasses ε g lam R hp hR0 hχ).2.2.2.1
  obtain ⟨hsP, hsD, hder⟩ := hasDerivAt_weighted hR0.ne' hlip hd (s := fun x : Site => b * (x k : ℝ)) (A := fun j => j.factorial / c ^ j) (fun j => by positivity)
    (fun j x => by
      refine (pow_le_pow_left₀ (abs_nonneg _) ?_ j).trans (Present.pow_le_exp hc (Present.siteNorm_nonneg x) j)
      rw [abs_mul, abs_of_nonneg hb]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb1.trans (by norm_num))).trans (abs_coord_le x k)) N
  refine ⟨hsP, _, hder, ?_⟩
  set P := profileWeight ε g lam R with hPdef
  set F : Site → ℝ := fun x => coshN N (b * (x k : ℝ) / R) with hF
  set m := M ε g lam b N k R with hm
  have hmF : m = ∑' x, P x * F x := rfl
  have hF1 (x : Site) : 1 ≤ F x := one_le_coshN _ _
  have hF0 (x : Site) : 0 ≤ F x := zero_le_one.trans (hF1 x)
  have hP0 : ∀ x, 0 ≤ P x := hs.profile.1
  have hK0 : ∀ x, 0 ≤ smoothingKernel R x := FlowRunning.smoothingKernel_nonneg R
  have hm0 : 0 ≤ m := tsum_nonneg fun x => mul_nonneg (hP0 x) (hF0 x)
  have hFt (x : Site) : F x = coshN N (b / R * (x k : ℝ)) := congrArg (coshN N) (by ring)
  have htilt (p : Site → ℝ) (hp0 : ∀ x, 0 ≤ p x) : tilt N (b / R) k p = ∑' x, ENNReal.ofReal (p x * F x) :=
    tsum_congr fun x => by rw [ENNReal.ofReal_mul (hp0 x), hFt]
  have hPt : tilt N (b / R) k P = ENNReal.ofReal m := by rw [htilt P hP0, hmF, ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (hP0 x) (hF0 x)) hsP]
  have hJ0 : ∀ x, 0 ≤ jumpWeight ε g lam R x := Present.siteConv_nonneg hP0 hK0
  have hW0 : ∀ x, 0 ≤ siteConv (jumpWeight ε g lam R) P x := Present.siteConv_nonneg hJ0 hP0
  have hκ0 : 0 ≤ 1 + 4 * b ^ 2 := by positivity
  have hWt : ∑' x, ENNReal.ofReal (siteConv (jumpWeight ε g lam R) P x * F x) ≤ ENNReal.ofReal ((1 + 4 * b ^ 2) * m ^ 2) := by
    rw [← htilt _ hW0]
    refine (tilt_conv_le hJ0 hP0 (profile_neg hp hR0)).trans ?_
    refine (mul_le_mul' (tilt_conv_le hP0 hK0 (FlowRunning.smoothingKernel_neg R)) le_rfl).trans ?_
    refine (mul_le_mul' (mul_le_mul' le_rfl (tilt_kernel_le hR1 hb hb1)) le_rfl).trans_eq ?_
    rw [hPt, ← ENNReal.ofReal_mul hm0, ← ENNReal.ofReal_mul (mul_nonneg hm0 hκ0)]
    congr 1
    ring
  obtain ⟨hsW, hWle⟩ := Present.summable_of_ofReal (fun x => mul_nonneg (hW0 x) (hF0 x)) ENNReal.ofReal_ne_top hWt
  rw [ENNReal.toReal_ofReal (by positivity)] at hWle
  have hη (x : Site) : profileDefect ε g lam R x ≤ massLoop ε g lam R * P x := by
    have hc0 : 0 ≤ contactShape R (shapeWeight ε g lam R) (![0, x] : Fin 2 → Site) := by
      refine tsum_nonneg fun p => mul_nonneg (mul_nonneg (by positivity) (hK0 _)) ?_
      exact mul_nonneg (div_nonneg (Real.rpow_nonneg hR0.le _) (pow_nonneg hs.chi_pos.le _)) (FlowRunning.cumulant_nonneg hp hR0 _ (by decide) (by decide) _)
    have h2 : 0 ≤ alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R ^ 2 / 2 := by positivity
    exact sub_le_self _ (mul_nonneg h2 hc0)
  set a := alphaExp ε * runningMass ε g lam R with ha
  set ρ := massLoop ε g lam R with hρ
  have hsum := ((((hsW.hasSum.mul_left a).add (hsP.hasSum.mul_left (ρ - a - 2))).add hη0).add (hs.profile.2.mul_left (2 - ρ))).mul_left R⁻¹
  refine (hasSum_le (fun x => ?_) hsD.hasSum hsum).trans ?_
  · have h3 := mul_le_mul_of_nonneg_right (hη x) (sub_nonneg.2 (hF1 x))
    have h4 := mul_le_mul_of_nonneg_left (two_mul_sub_one_le_eulerN N (b * (x k : ℝ) / R)) (hP0 x)
    change _ ≤ P x * _ at h4
    rw [mul_assoc, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hR0.le)
    change (a * (siteConv (jumpWeight ε g lam R) P x - P x) + profileDefect ε g lam R x) * F x - P x * eulerN N (b * (x k : ℝ) / R) ≤ _
    change P x * (2 * (F x - 1)) ≤ _ at h4
    linarith
  · refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hR0.le)
    have h3 := mul_le_mul_of_nonneg_left hWle ha0
    rw [← hmF]
    linarith

/-- **The exponential moments of `P_R`** (Step 1), for the truncated weights. -/
theorem exists_profile_tilt (h1 : 1 ≤ r₁) : ∃ b₀ : ℝ, 0 < b₀ ∧ b₀ ≤ 1 / 16 ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ → ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, Run r₁ ε g lam R₁ → ∀ R ∈ Set.Icc r₁ R₁,
    ∀ (N : ℕ) (k : Fin 3), tilt N (b / R) k (profileWeight ε g lam R) ≤ ENNReal.ofReal (21 / 20) := by
  obtain ⟨c, hc, K, hK, hstart⟩ := exists_profile_start h1
  set C := K / c ^ 2 + 40 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨min (min (1 / 16) c) (min 1 (1 / (20 * C))), by positivity, (min_le_left _ _).trans (min_le_left _ _), fun b hb hbb {ε g lam R₁} hh R hR N k => ?_⟩
  have hb16 : b ≤ 1 / 16 := hbb.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hbc : b ≤ c := hbb.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hb1 : b ≤ 1 := hbb.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbC : b ≤ 1 / (20 * C) := hbb.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hb2 : b ≤ 1 / 2 := hb16.trans (by norm_num)
  have hCb : C * b ^ 2 ≤ 1 / 20 := by
    rw [le_div_iff₀ (by positivity)] at hbC
    have h2 : b ^ 2 ≤ b := by rw [sq]; exact mul_le_of_le_one_left hb.le hb1
    have := mul_le_mul_of_nonneg_left h2 hC0.le
    linarith
  have hr0 : 0 < r₁ := one_pos.trans_le h1
  have hmem : r₁ ∈ Set.Icc r₁ R₁ := ⟨le_rfl, hR.1.trans hR.2⟩
  have hinit : M ε g lam b N k r₁ ≤ 1 + C * b ^ 2 := by
    have hs := (hh.at h1 hmem).2.2.1
    have h2 := (hasDerivAt_M h1 hh hmem hb.le hb2 N k).1
    obtain ⟨h3, h4⟩ := Present.summable_of_ofReal (fun x => mul_nonneg (hs.profile.1 x) (Real.exp_pos _).le) ENNReal.ofReal_ne_top (hstart hh.param (hh.strip r₁ hmem).1 (hh.strip r₁ hmem).2)
    rw [ENNReal.toReal_ofReal hK] at h4
    have h5 := hasSum_le (fun x => ?_) h2.hasSum (hs.profile.2.add (h3.hasSum.mul_left ((b / c) ^ 2)))
    · refine h5.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left h4 (sq_nonneg _)).trans ?_))
      rw [div_pow, hC, add_mul]
      have : b ^ 2 / c ^ 2 * K = K / c ^ 2 * b ^ 2 := by ring
      rw [this]
      exact le_add_of_nonneg_right (by positivity)
    · have h6 := coshN_sub_one_le N hb.le hc hbc ((x k : ℝ) / r₁)
      have h7 : |(x k : ℝ) / r₁| ≤ siteNorm x := by
        rw [abs_div, abs_of_pos hr0]
        exact (div_le_self (abs_nonneg _) h1).trans (abs_coord_le x k)
      have h8 := h6.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h7 hc.le)) (sq_nonneg _))
      rw [← mul_div_assoc] at h8
      have h9 := mul_le_mul_of_nonneg_left h8 (hs.profile.1 x)
      linarith
  have hbar := WeakRegion.le_of_first_exit (f := M ε g lam b N k) (a := r₁) (b := R₁) (k := 1 + C * b ^ 2)
    (fun t ht => by obtain ⟨-, d, h, -⟩ := hasDerivAt_M h1 hh ht hb.le hb2 N k; exact h.continuousAt.continuousWithinAt) hinit
    (fun t ht _ heq => by
      have ht' : t ∈ Set.Icc r₁ R₁ := ⟨ht.1, ht.2.le⟩
      obtain ⟨hR1, -, -, hρ0, hρ, ha0, ha⟩ := hh.at h1 ht'
      obtain ⟨-, d, hd, hle⟩ := hasDerivAt_M h1 hh ht' hb.le hb2 N k
      refine ⟨d, hle.trans_lt (mul_neg_of_pos_of_neg (inv_pos.2 (one_pos.trans_le hR1)) ?_), hd⟩
      rw [heq]
      have hbsq : 0 < b ^ 2 := by positivity
      have hm40 : 40 * b ^ 2 ≤ C * b ^ 2 := mul_le_mul_of_nonneg_right (by rw [hC]; exact le_add_of_nonneg_left (by positivity)) hbsq.le
      set u := C * b ^ 2 with hu
      have hu0 : 0 ≤ u := by positivity
      have hu2 : u ^ 2 ≤ u / 20 := by rw [sq]; have := mul_le_mul_of_nonneg_left hCb hu0; linarith
      have h3 : (1 + 4 * b ^ 2) * (1 + u) ^ 2 - (1 + u) ≤ 21 / 20 * u + 4 * b ^ 2 * 1.1025 := by
        have h4 : (1 + u) ^ 2 ≤ 1.1025 := by nlinarith
        have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 4 * b ^ 2 by positivity)
        linarith [show (1 + 4 * b ^ 2) * (1 + u) ^ 2 - (1 + u) = u + u ^ 2 + 4 * b ^ 2 * (1 + u) ^ 2 by ring]
      have h6 := mul_le_mul_of_nonneg_left h3 ha0
      have h7 := mul_le_mul_of_nonneg_right ha (show 0 ≤ 21 / 20 * u + 4 * b ^ 2 * 1.1025 by positivity)
      have h8 := mul_le_mul_of_nonneg_right hρ hu0
      rw [add_sub_cancel_left]
      linarith) R hR
  have hs := (hh.at h1 hR).2.2.1
  have h2 := (hasDerivAt_M h1 hh hR hb.le hb2 N k).1
  have h3 : tilt N (b / R) k (profileWeight ε g lam R) = ENNReal.ofReal (M ε g lam b N k R) := by
    rw [M, ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (hs.profile.1 x) (coshN_nonneg _ _)) h2]
    refine tsum_congr fun x => ?_
    rw [ENNReal.ofReal_mul (hs.profile.1 x)]
    congr 3
    ring
  rw [h3]
  exact ENNReal.ofReal_le_ofReal (hbar.trans (by linarith))

end Phi44Eps.Proofs.ZeroSource
