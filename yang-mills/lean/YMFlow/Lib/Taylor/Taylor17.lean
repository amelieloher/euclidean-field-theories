module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import YMFlow.M3.Statements.Frames
public import YMFlow.Lib.Laplace.Laplace03
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.LatticeSym.LatticeSym04
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.Misc.Misc26
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.Taylor.Taylor14

/-!
# YMFlow.Lib.Taylor.Taylor17

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Extension.Core`
- `YMFlow.M3.Proofs.Spin.Dop`
- `YMFlow.M3.Proofs.Ward.Log`
- `YMFlow.M3.Proofs.Spin.Hess`
- `YMFlow.M3.Proofs.Ward.Curve`
- `YMFlow.M3.Proofs.Compositions.Cut`
- `YMFlow.M3.Proofs.Scaling.DMat`
- `YMFlow.M3.Proofs.Spin.Cov`
- `YMFlow.M3.Proofs.Ward.Term`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open MeasureTheory Set Real Filter Topology
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma low_pointwise {χ : ℝ → ℝ} (hχ : IsCutoff χ) {a : ℤ} {C L : ℝ} {B : ℕ → ℝ}
    {f : (Dir → ℝ) → E} (hf : IsSym a C L B f) (hL : 0 ≤ L) (hC : 0 ≤ C) {cl : ℝ} (hcl : 0 < cl)
    (hlog : ∀ M u : ℝ, 1 ≤ M → 1 ≤ u → (M + Real.log u) ^ C ≤ cl * M ^ C * u ^ (1 / 2 : ℝ))
    {x : Dir → ℝ} (hx : 1 / 2 ≤ ‖x‖) {k : Dir → ℝ} (hk0 : k ≠ 0) :
    ‖phi ‖x‖ k • (br χ a k x • f k)‖ ≤
      (cB (nT a) * 2 ^ nT a * |B 0| * cl * 2 ^ (1 / 2 : ℝ)) * Mlog L ‖x‖ ^ C *
        ‖x‖ ^ ((nT a : ℝ) - 1 / 2) * ann 0 (2 / ‖x‖) ((a : ℝ) - nT a + 1 / 2) k := by
  set r := ‖x‖ with hr
  set e := nT a
  have hr0 : 0 < r := by linarith
  have hk : 0 < ‖k‖ := norm_pos_iff.2 hk0
  have hM1 : 1 ≤ Mlog L r := one_le_Mlog hL hr0.le
  have hR : 0 ≤ (cB e * 2 ^ e * |B 0| * cl * 2 ^ (1 / 2 : ℝ)) * Mlog L r ^ C *
      r ^ ((e : ℝ) - 1 / 2) * ann 0 (2 / r) ((a : ℝ) - e + 1 / 2) k := by
    have := one_le_cB e; have := ann_nonneg 0 (2 / r) ((a : ℝ) - e + 1 / 2) k
    have : 0 ≤ Mlog L r ^ C := Real.rpow_nonneg (by linarith) _
    positivity
  by_cases hφ : phi r k = 0
  · rw [hφ, zero_smul, norm_zero]; exact hR
  have hkr : ‖k‖ < 2 / r := by
    by_contra h; exact hφ (phi_eq_zero hr0 (not_lt.1 h))
  rcases le_or_gt 1 ‖k‖ with hk1 | hk1
  · rw [hf.2.1 k hk1, smul_zero, smul_zero, norm_zero]; exact hR
  rw [ann_of_mem hk hkr.le, norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (phi_nonneg r k)]
  have hu : 1 ≤ 2 / (r * ‖k‖) := by
    rw [le_div_iff₀ (by positivity)]; rw [lt_div_iff₀ hr0] at hkr; linarith
  have h1 : ‖br χ a k x‖ ≤ cB e * (2 * r * ‖k‖) ^ e := by
    refine (norm_br_le hχ a k x).trans ?_
    have : max 1 ‖x‖ ≤ 2 * r := max_le (by linarith) (by linarith)
    have := one_le_cB e
    calc cB e * (‖k‖ * max 1 ‖x‖) ^ e ≤ cB e * (‖k‖ * (2 * r)) ^ e := by gcongr
      _ = _ := by ring
  have hl0 : 0 ≤ lam L k := by linarith [one_le_lam hL k]
  have h2 : ‖f k‖ ≤ |B 0| * ‖k‖ ^ (-(a : ℝ)) *
      (cl * Mlog L r ^ C * (2 / (r * ‖k‖)) ^ (1 / 2 : ℝ)) := by
    have := hf.2.2 0 k hk0 hk1.le
    rw [norm_iteratedFDeriv_zero] at this
    simp only [CharP.cast_eq_zero, sub_zero] at this
    refine this.trans ?_
    have h3 : lam L k ^ C ≤ cl * Mlog L r ^ C * (2 / (r * ‖k‖)) ^ (1 / 2 : ℝ) :=
      (Real.rpow_le_rpow hl0 (low_lam_le hr0 hk hk1.le) hC).trans (hlog _ _ hM1 hu)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) h3
      (Real.rpow_nonneg hl0 _) (by positivity)
  have hφ1 := phi_le_one r k
  have := one_le_cB e
  calc phi r k * (‖br χ a k x‖ * ‖f k‖)
      ≤ 1 * ((cB e * (2 * r * ‖k‖) ^ e) * (|B 0| * ‖k‖ ^ (-(a : ℝ)) *
          (cl * Mlog L r ^ C * (2 / (r * ‖k‖)) ^ (1 / 2 : ℝ)))) := by
        gcongr
    _ = (cB e * |B 0| * cl) * Mlog L r ^ C * ((2 * r * ‖k‖) ^ e * ‖k‖ ^ (-(a : ℝ)) *
          (2 / (r * ‖k‖)) ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by rw [low_rpow_eq hr0 hk]; ring

/-- The low part: `‖∫ φ br f‖ ≤ K M^C r^{a-4}`. -/
lemma low_part [CompleteSpace E] {χ : ℝ → ℝ} (hχ : IsCutoff χ) {a : ℤ} {C : ℝ} (hC : 0 ≤ C)
    (B : ℕ → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 0 ≤ L → ∀ f : (Dir → ℝ) → E, IsSym a C L B f →
      ∀ x : Dir → ℝ, 1 / 2 ≤ ‖x‖ →
        ‖∫ k, phi ‖x‖ k • (br χ a k x • f k)‖ ≤ K * Mlog L ‖x‖ ^ C * ‖x‖ ^ ((a : ℝ) - 4) := by
  obtain ⟨cl, hcl, hlog⟩ := logpow_le hC
  set e := nT a
  set s : ℝ := (a : ℝ) - e + 1 / 2
  have hs : s < 4 := by have := exponent_nT a; simp only [s]; linarith
  set K1 := cB e * 2 ^ e * |B 0| * cl * 2 ^ (1 / 2 : ℝ)
  have hK1 : 0 ≤ K1 := by have := one_le_cB e; positivity
  have hc4 := c4_nonneg
  have h4s : 0 < 4 - s := by linarith
  refine ⟨K1 * (c4 / (4 - s) * 2 ^ (4 - s)), by positivity, fun L hL f hf x hx => ?_⟩
  set r := ‖x‖ with hr
  have hr0 : 0 < r := by linarith
  have hM : 0 ≤ Mlog L r ^ C := Real.rpow_nonneg (by linarith [one_le_Mlog hL hr0.le]) _
  have hann := ann_integrable (ρ₁ := 0) (ρ₂ := 2 / r) (s := s) (Or.inr hs)
  have h1 := norm_integral_le_of_norm_le (hann.const_mul (K1 * Mlog L r ^ C * r ^ ((e : ℝ) - 1 / 2)))
    (by
      filter_upwards [ae_ne_zero] with k hk0
      exact low_pointwise hχ hf hL hC hcl hlog hx hk0)
  rw [integral_const_mul, ann_integral_ball (by positivity) hs] at h1
  refine h1.trans (le_of_eq ?_)
  have hp : (2 / r) ^ (4 - s) = 2 ^ (4 - s) * r ^ (s - 4) := by
    rw [Real.div_rpow (by norm_num) hr0.le, div_eq_mul_inv, ← Real.rpow_neg hr0.le]; ring_nf
  have hq : r ^ ((e : ℝ) - 1 / 2) * r ^ (s - 4) = r ^ ((a : ℝ) - 4) := by
    rw [← Real.rpow_add hr0]; congr 1; simp only [s]; ring
  rw [hp, ← hq]
  ring

/-- **The bound without derivative**: `‖ext χ a f x‖ ≤ K ‖x‖^{a-4} M^{C+1}` for `‖x‖ ≥ 1/2`,
uniformly in `L` and in the symbols with the constants `B`. -/
theorem core_bound [CompleteSpace E] {χ : ℝ → ℝ} (hχ : IsCutoff χ) {a : ℤ} (ha : a ≤ 5) {C : ℝ}
    (hC : 0 ≤ C) (B : ℕ → ℝ) :
    ∃ K : ℝ, ∀ L : ℝ, 0 ≤ L → ∀ f : (Dir → ℝ) → E, IsSym a C L B f →
      ∀ x : Dir → ℝ, 1 / 2 ≤ ‖x‖ →
        ‖ext χ a f x‖ ≤ K * ‖x‖ ^ ((a : ℝ) - 4) * Mlog L ‖x‖ ^ (C + 1) := by
  obtain ⟨K0, hK0, h0⟩ := low_part (E := E) (a := a) hχ hC B
  obtain ⟨K1, hK1, h1⟩ := H1_part (E := E) ha hC B
  obtain ⟨K2, hK2, h2⟩ := H2_part (E := E) (a := a) hχ hC B
  refine ⟨K0 + K1 + K2, fun L hL f hf x hx => ?_⟩
  set r := ‖x‖ with hr
  have hr0 : 0 < r := by linarith
  have hM1 : 1 ≤ Mlog L r := one_le_Mlog hL hr0.le
  have hMC : Mlog L r ^ C ≤ Mlog L r ^ (C + 1) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  set g := gpsi r f
  set A : (Dir → ℝ) → E := fun k => phi r k • (br χ a k x • f k)
  set H : (Dir → ℝ) → E := fun k => Complex.exp (Complex.I * (M3.Extension.kdot k x : ℂ)) • g k
  set T : (Dir → ℝ) → E := fun k =>
    ((χ (4 * esq k) : ℂ) * texp (nT a) (Complex.I * (M3.Extension.kdot k x : ℂ))) • g k
  have hsplit : (fun k => br χ a k x • f k) = fun k => A k + (H k - T k) := by
    ext k
    simp only [A, H, T, g, gpsi]
    rw [← sub_smul, show Complex.exp (Complex.I * (M3.Extension.kdot k x : ℂ)) -
      (χ (4 * esq k) : ℂ) * texp (nT a) (Complex.I * (M3.Extension.kdot k x : ℂ)) =
      br χ a k x from rfl, smul_comm (br χ a k x) (YMFlow.Lib.Taylor.psi_Extension r k) (f k), ← add_smul, YMFlow.Lib.Taylor.psi_Extension,
      add_sub_cancel, one_smul]
  have hgc : Continuous g := (contDiff_gpsi hf hr0).continuous
  have hgs : HasCompactSupport g := hasCompactSupport_gpsi hf r
  have hA : Integrable A := by
    refine (integrable_integrand hχ hf hC hL x).norm.mono'
      (((contDiff_phi r).continuous.aestronglyMeasurable).smul
        (aesm_integrand hχ.1.continuous a f hf.1.continuousOn x)) ?_
    filter_upwards with k
    simp only [A, norm_smul, Real.norm_eq_abs, abs_of_nonneg (phi_nonneg r k)]
    exact mul_le_of_le_one_left (by positivity) (phi_le_one r k)
  have hH : Integrable H := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (hgs.smul_left)
    refine Continuous.smul ?_ hgc
    unfold M3.Extension.kdot; fun_prop
  have hT : Integrable T := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (hgs.smul_left)
    refine Continuous.smul ?_ hgc
    have := hχ.1.continuous
    unfold texp M3.Extension.kdot esq; fun_prop
  have he : ext χ a f x = (∫ k, A k) + ((∫ k, H k) - ∫ k, T k) := by
    rw [ext, hsplit, integral_add (f := A) (g := fun k => H k - T k) hA (hH.sub hT),
      integral_sub hH hT]
  rw [he]
  have hb0 := h0 L hL f hf x hx
  have hb1 := h1 L hL f hf x hx
  have hb2 := h2 L hL f hf x hx
  have hra : 0 ≤ r ^ ((a : ℝ) - 4) := by positivity
  calc ‖(∫ k, A k) + ((∫ k, H k) - ∫ k, T k)‖
      ≤ ‖∫ k, A k‖ + (‖∫ k, H k‖ + ‖∫ k, T k‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ ≤ K0 * Mlog L r ^ C * r ^ ((a : ℝ) - 4) + (K1 * Mlog L r ^ C * r ^ ((a : ℝ) - 4) +
        K2 * Mlog L r ^ (C + 1) * r ^ ((a : ℝ) - 4)) := add_le_add hb0 (add_le_add hb1 hb2)
    _ ≤ K0 * Mlog L r ^ (C + 1) * r ^ ((a : ℝ) - 4) + (K1 * Mlog L r ^ (C + 1) *
        r ^ ((a : ℝ) - 4) + K2 * Mlog L r ^ (C + 1) * r ^ ((a : ℝ) - 4)) := by gcongr
    _ = _ := by ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem logSeries_eq_sum (Y : YMFlow.Lib.SUChart.Mat N) : logSeries (1 + Y) = (YMFlow.Lib.Misc.logPS N).sum Y := by
  unfold logSeries
  rw [add_sub_cancel_left]
  have h := FormalMultilinearSeries.ofScalars_sum_eq (E := YMFlow.Lib.SUChart.Mat N) YMFlow.Lib.SUChart.logCoeff Y
  unfold FormalMultilinearSeries.ofScalarsSum at h
  unfold YMFlow.Lib.Misc.logPS
  rw [h]
  have hsupp : Function.support (fun m : ℕ => YMFlow.Lib.SUChart.logCoeff m • Y ^ m) ⊆ Set.range Nat.succ := by
    intro m hm
    rcases m with _ | m
    · exact absurd (by simp [YMFlow.Lib.SUChart.logCoeff]) hm
    · exact ⟨m, rfl⟩
  rw [← Nat.succ_injective.tsum_eq hsupp]
  refine tsum_congr fun k => ?_
  simp only [YMFlow.Lib.SUChart.logCoeff, Nat.succ_ne_zero, if_false, Nat.succ_sub_one, Nat.cast_succ]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- `logSeries` is `C^∞` near `1` (analytic on the ball of radius `1/2`). -/
theorem eventually_contDiffAt_logSeries :
    ∀ᶠ M in 𝓝 (1 : YMFlow.Lib.SUChart.Mat N), ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) logSeries M := by
  have hrad : (0 : ENNReal) < (YMFlow.Lib.Misc.logPS N).radius := lt_of_lt_of_le (by simp) le_radius_logPS
  have hps := (YMFlow.Lib.Misc.logPS N).hasFPowerSeriesOnBall hrad
  have hball : Metric.ball (1 : YMFlow.Lib.SUChart.Mat N) 2⁻¹ ∈ 𝓝 (1 : YMFlow.Lib.SUChart.Mat N) := Metric.ball_mem_nhds _ (by norm_num)
  filter_upwards [hball] with M hM
  have hmem : M - 1 ∈ Metric.eball (0 : YMFlow.Lib.SUChart.Mat N) (YMFlow.Lib.Misc.logPS N).radius := by
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_lt_of_le ?_ le_radius_logPS
    have h1 : ‖M - 1‖ < 2⁻¹ := by simpa [dist_eq_norm] using hM
    have h2 : ‖M - 1‖₊ < (2⁻¹ : NNReal) := by
      rw [← NNReal.coe_lt_coe]; simpa using h1
    exact_mod_cast h2
  have h1 : ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (YMFlow.Lib.Misc.logPS N).sum (M - 1) :=
    (hps.analyticAt_of_mem hmem).contDiffAt
  have h2 := ContDiffAt.comp (g := (YMFlow.Lib.Misc.logPS N).sum) (f := fun V : YMFlow.Lib.SUChart.Mat N => V - 1) M
    (h1.restrict_scalars ℝ) (contDiffAt_id.sub contDiffAt_const)
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun V => ?_)
  simp only [Function.comp_apply]
  rw [← logSeries_eq_sum, add_sub_cancel]

theorem eventually_contDiffAt_logM :
    ∀ᶠ M in 𝓝 (1 : YMFlow.Lib.SUChart.Mat N), ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (logM N) M := by
  filter_upwards [eventually_contDiffAt_logSeries] with M hM
  exact (YMFlow.Lib.SUChart.skewL N).contDiff.contDiffAt.comp M hM

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- `D log(1) = id`. -/
theorem hasFDerivAt_logSeries :
    HasFDerivAt (𝕜 := ℝ) (logSeries : YMFlow.Lib.SUChart.Mat N → YMFlow.Lib.SUChart.Mat N) ((ContinuousLinearMap.id ℂ (YMFlow.Lib.SUChart.Mat N)).restrictScalars ℝ) 1 := by
  have hp : HasFPowerSeriesAt (YMFlow.Lib.Misc.logPS N).sum (YMFlow.Lib.Misc.logPS N) 0 :=
    ((YMFlow.Lib.Misc.logPS N).hasFPowerSeriesOnBall YMFlow.Lib.Laplace.radius_logPS_pos).hasFPowerSeriesAt
  have hd := hp.hasFDerivAt
  have hid : continuousMultilinearCurryFin1 ℂ (YMFlow.Lib.SUChart.Mat N) (YMFlow.Lib.SUChart.Mat N) (YMFlow.Lib.Misc.logPS N 1) = ContinuousLinearMap.id ℂ (YMFlow.Lib.SUChart.Mat N) := by
    ext Y : 1
    simp [YMFlow.Lib.Misc.logPS, YMFlow.Lib.SUChart.logCoeff, FormalMultilinearSeries.ofScalars]
  rw [hid] at hd
  have h1 := hd.restrictScalars ℝ
  have h0 : (0 : YMFlow.Lib.SUChart.Mat N) = 1 - 1 := (sub_self 1).symm
  rw [h0] at h1
  have hs : HasFDerivAt (fun V : YMFlow.Lib.SUChart.Mat N => V - 1) (ContinuousLinearMap.id ℝ (YMFlow.Lib.SUChart.Mat N)) 1 :=
    (hasFDerivAt_id 1).sub_const 1
  have h2 := HasFDerivAt.comp (g := (YMFlow.Lib.Misc.logPS N).sum) (f := fun V : YMFlow.Lib.SUChart.Mat N => V - 1) (1 : YMFlow.Lib.SUChart.Mat N) h1 hs
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun V => ?_))
  show logSeries V = (YMFlow.Lib.Misc.logPS N).sum (V - 1)
  rw [← logSeries_eq_sum, add_sub_cancel]

/-- `d/ds log(exp(-sa) exp(sb)) = b - a` at `s = 0`. -/
theorem hasDerivAt_logSU_curve (a b : Lie N) :
    HasDerivAt (fun s : ℝ => logSU (expSU ((-s) • a) * expSU (s • b))) (b - a) 0 := by
  have e1 : (fun s : ℝ => logSU (expSU ((-s) • a) * expSU (s • b))) =
      fun s => YMFlow.Lib.SUChart.skewL N (logSeries (NormedSpace.exp (s • -a.mat) * NormedSpace.exp (s • b.mat))) := by
    funext s
    show skewPart _ = skewPart _
    congr 2
    show NormedSpace.exp ((-s) • a.mat) * NormedSpace.exp (s • b.mat) = _
    rw [neg_smul, smul_neg]
  rw [e1]
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-a.mat) (0 : ℝ)
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) b.mat (0 : ℝ)
  have h3 := h1.mul h2
  have hc0 : NormedSpace.exp ((0 : ℝ) • -a.mat) * NormedSpace.exp ((0 : ℝ) • b.mat) = (1 : YMFlow.Lib.SUChart.Mat N) := by
    simp [NormedSpace.exp_zero]
  have hl := hasFDerivAt_logSeries (N := N)
  rw [← hc0] at hl
  have h4 := (YMFlow.Lib.SUChart.skewL N).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hl.comp_hasDerivAt (0 : ℝ) h3)
  refine h4.congr_deriv ?_
  simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one]
  rw [← YMFlow.Lib.SUChart.skewL_matL (b - a)]
  congr 1
  show -a.mat + b.mat = (b - a).mat
  rw [YMFlow.Lib.SUChart.lie_mat_sub]; abel

theorem expMul_zero (V : Field ℤ (SU N)) : expMul (0 : Field ℤ (Lie N)) V = V := by
  funext f
  show expSU 0 * V f = V f
  rw [YMFlow.Lib.SUChart.expSU_zero', one_mul]

theorem gaugeDerivD_zero (V : Field ℤ (SU N)) (φ : Pt ℤ → Lie N) (e : Link ℤ) :
    gaugeDerivD V 0 φ e = adSU (V e) (φ e.tgt) - φ e.1 := by
  unfold gaugeDerivD
  have e1 : (fun s : ℝ => logSU (gaugeAct (fun x => expSU ((-s) • φ x)) (expMul 0 V) e * (V e)⁻¹)) =
      fun s => logSU (expSU ((-s) • φ e.1) * expSU (s • adSU (V e) (φ e.tgt))) := by
    funext s
    congr 1
    rw [expMul_zero]
    simp only [gaugeAct]
    have h1 : (expSU ((-s) • φ e.tgt))⁻¹ = expSU (s • φ e.tgt) := by
      rw [← YMFlow.Lib.SUChart.expSU_neg, neg_smul, neg_neg]
    rw [h1, mul_assoc (expSU ((-s) • φ e.1)), YMFlow.Lib.SUChart.mul_expSU, ← YMFlow.Lib.SUChart.adSU_smul]
    group
  rw [e1]
  exact (hasDerivAt_logSU_curve _ _).deriv

theorem midpt_zero (f : Link ℤ) : midpt f 0 = (f.1 0 : ℝ) + if f.2 = 0 then 1 / 2 else 0 := by
  simp only [midpt, ptR, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp_all

theorem midpt_one (f : Link ℤ) : midpt f 1 = (f.1 1 : ℝ) + if f.2 = 1 then 1 / 2 else 0 := by
  simp only [midpt, ptR, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp_all

theorem matAct_zero_field (M : Link ℤ → LieEnd N) :
    (fun e' : Link ℤ => matAct (M e') ((0 : Field ℤ (Lie N)) e')) = 0 := by
  funext e'
  exact YMFlow.Lib.Misc.matAct_zero _

theorem inner_basis_matAct_sub (M : LieEnd N) (α : LieIdx N) (Y Z : Lie N) :
    inner ℝ (lieBasis N α) (matAct M (Y - Z)) = inner ℝ (lieBasis N α) (matAct M Y) -
      inner ℝ (lieBasis N α) (matAct M Z) := by
  rw [sub_eq_add_neg, YMFlow.Lib.SUChart.matAct_add, YMFlow.Lib.SUChart.matAct_neg, inner_add_right, inner_neg_right, ← sub_eq_add_neg]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open scoped ENNReal NNReal
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem tsum_C2 {ι : Type*} {f : ι → ℝ → ℝ} {u : ι → ℝ} (hf : ∀ i, ContDiff ℝ 2 (f i)) (hu : Summable u)
    (hb : ∀ i k x, k ≤ 2 → |iteratedDeriv k (f i) x| ≤ u i) :
    ContDiff ℝ 2 (fun x => ∑' i, f i x) ∧
      ∀ k, k ≤ 2 → ∀ x, iteratedDeriv k (fun x => ∑' i, f i x) x = ∑' i, iteratedDeriv k (f i) x := by
  have hf' : ∀ i, ContDiff ℝ ((2 : ℕ∞) : WithTop ℕ∞) (f i) := fun i => hf i
  have hv : ∀ k : ℕ, (k : ℕ∞) ≤ 2 → Summable fun i => u i := fun _ _ => hu
  have hb' : ∀ (k : ℕ) (i : ι) (x : ℝ), (k : ℕ∞) ≤ 2 → ‖iteratedFDeriv ℝ k (f i) x‖ ≤ u i := by
    intro k i x hk
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact hb i k x (by exact_mod_cast hk)
  refine ⟨contDiff_tsum hf' hv hb', fun k hk x => ?_⟩
  have hk' : (k : ℕ∞) ≤ 2 := by exact_mod_cast hk
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_tsum_apply hf' hv hb' hk' x]
  have hs : Summable fun i => iteratedFDeriv ℝ k (f i) x :=
    Summable.of_norm_bounded hu fun i => hb' k i x hk'
  rw [ContinuousMultilinearMap.tsum_eval hs]
  rfl

theorem tc_tsum {ι : Type*} {f : ι → ℝ → ℝ} {u : ι → ℝ} (hf : ∀ i, ContDiff ℝ 2 (f i)) (hu : Summable u)
    (hb : ∀ i k x, k ≤ 2 → |iteratedDeriv k (f i) x| ≤ u i) {j : ℕ} (hj : j ≤ 2) :
    taylorCoeff j (fun x => ∑' i, f i x) = ∑' i, taylorCoeff j (f i) := by
  unfold taylorCoeff
  rw [(tsum_C2 hf hu hb).2 j hj 0, tsum_div_const]

/-- `∂_{s₀}∂_{s₁} h(exp(s₀v + s₁w)V)` at `s = 0`. -/
def hess2 (h : Field ℤ (SU N) → ℝ) (V : Field ℤ (SU N)) (v w : Field ℤ (Lie N)) : ℝ :=
  iteratedFDeriv ℝ 2 (fun s : Fin 2 → ℝ => h (expMul (s 0 • v + s 1 • w) V)) 0 (fun i => Pi.single i 1)

/-- The coordinates on the links of `T`. -/
abbrev TT0 (T : Finset (Link ℤ)) : Type := T → Lie N

/-- The restriction to the links of `T`. -/
def rT (T : Finset (Link ℤ)) : Field ℤ (Lie N) →ₗ[ℝ] (T → Lie N) where
  toFun v := fun f => v f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `s ↦ s₀ v|_T + s₁ w|_T`. -/
def sL (T : Finset (Link ℤ)) (v w : Field ℤ (Lie N)) : (Fin 2 → ℝ) →L[ℝ] (T → Lie N) :=
  (ContinuousLinearMap.proj 0).smulRight (rT T v) + (ContinuousLinearMap.proj 1).smulRight (rT T w)

theorem hess2_eq {h : Field ℤ (SU N) → ℝ} {T : Finset (Link ℤ)} (hdep : DependsOn h (T : Set (Link ℤ)))
    (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) h T) (V : Field ℤ (SU N)) (v w : Field ℤ (Lie N)) :
    hess2 h V v w = fderiv ℝ (fderiv ℝ (chart h T V)) 0 (rT T v) (rT T w) := by
  have e1 : (fun s : Fin 2 → ℝ => h (expMul (s 0 • v + s 1 • w) V)) =
      fun s => chart h T V (0 + sL T v w s) := by
    funext s
    apply hdep
    intro f hf
    have hf' : f ∈ T := hf
    simp [expMul, extendZero, hf', sL, rT]
  have h2 : ContDiffAt ℝ (2 : ℕ) (chart h T V) 0 := (hsm V).of_le (YMFlow.Lib.Taylor.le_smooth 2)
  have hs0 : sL T v w (Pi.single 0 1) = rT T v := by funext f; simp [sL, rT]
  have hs1 : sL T v w (Pi.single 1 1) = rT T w := by funext f; simp [sL, rT]
  unfold hess2
  rw [e1, iteratedFDeriv_slice h2 (sL T v w) le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_two_apply]
  simp only [hs0, hs1]

theorem bilin_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι κ : Type*} (s : Finset ι)
    (s' : Finset κ) (B : E →L[ℝ] E →L[ℝ] ℝ) (a : ι → ℝ) (x : ι → E) (b : κ → ℝ) (y : κ → E) :
    B (∑ i ∈ s, a i • x i) (∑ j ∈ s', b j • y j) = ∑ i ∈ s, ∑ j ∈ s', a i * b j * B (x i) (y j) := by
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem atLink_sum (e : Link ℤ) {ι : Type*} (s : Finset ι) (a : ι → ℝ) (Y : ι → Lie N) :
    atLink e (∑ i ∈ s, a i • Y i : Lie N) = ∑ i ∈ s, a i • (atLink e (Y i) : Field ℤ (Lie N)) := by
  funext f
  simp only [atLink, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  split_ifs <;> simp

theorem hess2_sum {h : Field ℤ (SU N) → ℝ} {T : Finset (Link ℤ)} (hdep : DependsOn h (T : Set (Link ℤ)))
    (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) h T) (V : Field ℤ (SU N)) (e e' : Link ℤ) {ι κ : Type*}
    (s : Finset ι) (s' : Finset κ) (a : ι → ℝ) (Y : ι → Lie N) (b : κ → ℝ) (Y' : κ → Lie N) :
    hess2 h V (atLink e (∑ i ∈ s, a i • Y i)) (atLink e' (∑ j ∈ s', b j • Y' j)) =
      ∑ i ∈ s, ∑ j ∈ s', a i * b j * hess2 h V (atLink e (Y i)) (atLink e' (Y' j)) := by
  have hx : ∀ i, rT T (a i • atLink e (Y i)) = a i • rT T (atLink e (Y i)) := fun i => map_smul _ _ _
  have hy : ∀ j, rT T (b j • atLink e' (Y' j)) = b j • rT T (atLink e' (Y' j)) := fun j => map_smul _ _ _
  simp only [hess2_eq hdep hsm]
  rw [atLink_sum, atLink_sum, map_sum (rT T), map_sum (rT T)]
  simp only [hx, hy]
  exact bilin_sum (E := TT0 T) s s' _ a _ b _

theorem hess2_eq_zero_left {h : Field ℤ (SU N) → ℝ} {T : Finset (Link ℤ)}
    (hdep : DependsOn h (T : Set (Link ℤ))) (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) h T) (V : Field ℤ (SU N))
    {e : Link ℤ} (he : e ∉ T) (Y : Lie N) (w : Field ℤ (Lie N)) : hess2 h V (atLink e Y) w = 0 := by
  rw [hess2_eq hdep hsm]
  have : rT T (atLink e Y) = 0 := by
    funext f
    have hf : (f : Link ℤ) ≠ e := fun h' => he (h' ▸ f.2)
    simp [rT, atLink, hf]
  rw [this, map_zero]; rfl

theorem hess2_eq_zero_right {h : Field ℤ (SU N) → ℝ} {T : Finset (Link ℤ)}
    (hdep : DependsOn h (T : Set (Link ℤ))) (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) h T) (V : Field ℤ (SU N))
    {e : Link ℤ} (he : e ∉ T) (Y : Lie N) (v : Field ℤ (Lie N)) : hess2 h V v (atLink e Y) = 0 := by
  rw [hess2_eq hdep hsm]
  have : rT T (atLink e Y) = 0 := by
    funext f
    have hf : (f : Link ℤ) ≠ e := fun h' => he (h' ▸ f.2)
    simp [rT, atLink, hf]
  rw [this, map_zero]

/-- `Θ_f = Υ(x_f, m_f)`. -/
def Th (X : Lie N) (t : ℝ) (f : Link ℤ) : LieEnd N := Upsilon X t (ptR f.1) (midpt f)

theorem matAct_atLink (M : Link ℤ → LieEnd N) (e : Link ℤ) (Y : Lie N) (f : Link ℤ) :
    matAct (M f) (atLink e Y f) = atLink e (matAct (M e) Y) f := by
  by_cases h : f = e
  · subst h; simp [atLink]
  · simp [atLink, h, YMFlow.Lib.Misc.matAct_zero]

theorem transField_two (X : Lie N) (t : ℝ) (e e' : Link ℤ) (Y Y' : Lie N) (s : Fin 2 → ℝ) :
    transField X t (0 + ∑ i, s i • atLink (![e, e'] i) (![Y, Y'] i)) =
      expMul (s 0 • atLink e (matAct (Th X t e) Y) + s 1 • atLink e' (matAct (Th X t e') Y'))
        (magField X t) := by
  funext f
  have h : matAct (Th X t f) ((0 + ∑ i, s i • atLink (![e, e'] i) (![Y, Y'] i)) f) =
      (s 0 • atLink e (matAct (Th X t e) Y) + s 1 • atLink e' (matAct (Th X t e') Y')) f := by
    rw [zero_add, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, YMFlow.Lib.SUChart.matAct_add,
      YMFlow.Lib.SUChart.matAct_smul]
    rw [matAct_atLink (Th X t) e Y f, matAct_atLink (Th X t) e' Y' f]
  show expSU (matAct (Th X t f) ((0 + ∑ i, s i • atLink (![e, e'] i) (![Y, Y'] i)) f)) * magField X t f = _
  rw [h]
  rfl

/-- One term of `transK` is a left-chart Hessian of `h_p` at `U^{(t)}`. -/
theorem term_eq (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (e e' : Link ℤ) (Y Y' : Lie N)
    (p : Pt ℤ × Finset (Link ℤ)) :
    dirDeriv (fun A => W.a p.2 (translate p.1 (transField X t A))) 0 ![e, e'] ![Y, Y'] =
      hess2 (YMFlow.Lib.Series.fT W p) (magField X t) (atLink e (matAct (Th X t e) Y)) (atLink e' (matAct (Th X t e') Y')) := by
  unfold dirDeriv hess2
  congr 2
  funext s
  simp only [YMFlow.Lib.Series.fT]
  rw [transField_two]

/-- `H_p(t)_{γδ} = hess2 h_p (U^{(t)}) (b_γ@e) (b_δ@e')`. -/
def Hp (W : LocalTerms N c Cj) (X : Lie N) (e e' : Link ℤ) (p : Pt ℤ × Finset (Link ℤ)) (t : ℝ) : LieEnd N :=
  fun γ δ => hess2 (YMFlow.Lib.Series.fT W p) (magField X t) (atLink e (lieBasis N γ)) (atLink e' (lieBasis N δ))

theorem magField_eq (X : Lie N) (t : ℝ) : magField X t = expMul (t • magA1 X) 1 := by
  funext f
  simp only [magField, expMul, magA1, Pi.smul_apply, Pi.one_apply, mul_one]
  split_ifs
  · rw [smul_smul]
  · rw [smul_zero, YMFlow.Lib.SUChart.expSU_zero']

/-- The joint function of the term `p`. -/
def jF (W : LocalTerms N c Cj) (X : Lie N) (e e' : Link ℤ) (p : Pt ℤ × Finset (Link ℤ)) (γ δ : LieIdx N) :
    E3 → ℝ :=
  jointF (YMFlow.Lib.Series.fT W p) 1 (magA1 X) (atLink e (lieBasis N γ)) (atLink e' (lieBasis N δ))

theorem Hp_eq (W : LocalTerms N c Cj) (X : Lie N) (e e' : Link ℤ) (p : Pt ℤ × Finset (Link ℤ))
    (γ δ : LieIdx N) (t : ℝ) : Hp W X e e' p t γ δ = sliceH (jF W X e e' p γ δ) t := by
  simp only [Hp, hess2, sliceH, jF, jointF]
  rw [magField_eq]

/-- The radius `2 + |x_e| + 2d(S)`. -/
def rad (e : Link ℤ) (p : Pt ℤ × Finset (Link ℤ)) : ℝ := 2 + (pdist e.1 0 : ℝ) + 2 * (dOrigin p.2 : ℝ)

theorem one_le_rad (e : Link ℤ) (p : Pt ℤ × Finset (Link ℤ)) : 1 ≤ rad e p := by
  unfold rad
  have h1 : (0 : ℝ) ≤ pdist e.1 0 := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ dOrigin p.2 := Nat.cast_nonneg _
  linarith

theorem norm_atLink_basis_le (e f : Link ℤ) (γ : LieIdx N) : ‖atLink e (lieBasis N γ) f‖ ≤ 1 := by
  by_cases h : f = e
  · subst h; simp [atLink]
  · simp [atLink, h]

theorem norm_magA1_le (X : Lie N) (hX : ‖X‖ ≤ 1) (f : Link ℤ) : ‖magA1 X f‖ ≤ (pdist f.1 0 : ℝ) := by
  unfold magA1
  split_ifs
  · rw [norm_smul, Real.norm_eq_abs]
    have h1 := YMFlow.Lib.LatticeSym.abs_le_pdist f.1 0
    calc |((f.1 0 : ℤ) : ℝ)| * ‖X‖ ≤ |((f.1 0 : ℤ) : ℝ)| * 1 :=
          mul_le_mul_of_nonneg_left hX (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact h1
  · simp

/-- The bound of the derivatives of order `≤ 2` in `t` of `H_p`. -/
def bnd (W : LocalTerms N c Cj) (e : Link ℤ) (p : Pt ℤ × Finset (Link ℤ)) : ℝ :=
  if e ∈ YMFlow.Lib.Misc.supp p then 24 * (cNorm (W.a p.2) p.2 4).toReal * (gamC N * rad e p) ^ 4 else 0

theorem bnd_nonneg (W : LocalTerms N c Cj) (e : Link ℤ) (p : Pt ℤ × Finset (Link ℤ)) : 0 ≤ bnd W e p := by
  unfold bnd
  split_ifs
  · have h1 := one_le_rad e p
    have h2 := one_le_gamC (N := N)
    exact mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) (pow_nonneg (by nlinarith) 4)
  · exact le_rfl

theorem rad_le (e : Link ℤ) (p : Pt ℤ × Finset (Link ℤ)) :
    rad e p ≤ 2 * (2 + (pdist e.1 0 : ℝ)) * (1 + (dOrigin p.2 : ℝ)) := by
  unfold rad
  have h1 : (0 : ℝ) ≤ pdist e.1 0 := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ dOrigin p.2 := Nat.cast_nonneg _
  nlinarith

/-- `H(t)_{γδ} = Σ_p H_p(t)_{γδ}`. -/
def HH (W : LocalTerms N c Cj) (X : Lie N) (e e' : Link ℤ) (t : ℝ) : LieEnd N :=
  fun γ δ => ∑' p, Hp W X e e' p t γ δ

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}

theorem matAct_matAct (M M' : LieEnd N) (Y : Lie N) : matAct M (matAct M' Y) = matAct (M * M') Y := by
  refine YMFlow.Lib.SUChart.lie_ext_basis fun α => ?_
  simp only [YMFlow.Lib.Misc.inner_matAct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- The transport of a link from its midpoint to its start, and back. -/
theorem matAct_Upsilon_cancel (X : Lie N) (t : ℝ) (e : Link ℤ) (Y : Lie N) :
    matAct (Upsilon X t (midpt e) (ptR e.1)) (matAct (Upsilon X t (ptR e.1) (midpt e)) Y) = Y := by
  rw [matAct_matAct, YMFlow.Lib.SUChart.Upsilon_inv, YMFlow.Lib.SUChart.matAct_one]

theorem matAct_Upsilon_cancel' (X : Lie N) (t : ℝ) (e : Link ℤ) (Y : Lie N) :
    matAct (Upsilon X t (ptR e.1) (midpt e)) (matAct (Upsilon X t (midpt e) (ptR e.1)) Y) = Y := by
  rw [matAct_matAct, YMFlow.Lib.SUChart.Upsilon_inv, YMFlow.Lib.SUChart.matAct_one]

/-- `e^{-sφ}` for `φ = Z 1_x`. -/
def gS (x : Pt ℤ) (Z : Lie N) (s : ℝ) : Gauge ℤ N := fun y => expSU ((-s) • (Pi.single x Z : Pt ℤ → Lie N) y)

theorem gS_off {x y : Pt ℤ} (Z : Lie N) (s : ℝ) (h : y ≠ x) : gS x Z s y = 1 := by
  simp [gS, Pi.single_eq_of_ne h, YMFlow.Lib.SUChart.expSU_zero']

theorem gS_zero (x : Pt ℤ) (Z : Lie N) : gS x Z 0 = 1 := by
  funext y
  simp [gS, YMFlow.Lib.SUChart.expSU_zero']

theorem gaugeAct_one (V : Field ℤ (SU N)) : gaugeAct (1 : Gauge ℤ N) V = V := by
  funext e
  simp [gaugeAct]

/-- The transported field `A'_e = Υ(x_e,m_e)A_e`, so that `transField X t A = expMul A' U^{(t)}`. -/
def trA (X : Lie N) (t : ℝ) (A : Field ℤ (Lie N)) : Field ℤ (Lie N) :=
  fun e => matAct (Upsilon X t (ptR e.1) (midpt e)) (A e)

theorem transField_eq (X : Lie N) (t : ℝ) (A : Field ℤ (Lie N)) :
    transField X t A = expMul (trA X t A) (magField X t) := rfl

/-- The matrix whose logarithm is the gauge transformed coordinate at `e`. -/
def Mk (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (A : Field ℤ (Lie N)) (s : ℝ) (e : Link ℤ) : SU N :=
  gaugeAct (fun y => expSU ((-s) • (Pi.single x Z : Pt ℤ → Lie N) y)) (expMul (trA X t A) (magField X t)) e *
    (magField X t e)⁻¹

theorem transDA_eq (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (A : Field ℤ (Lie N)) (e : Link ℤ) :
    transDA X t A (Pi.single x Z) e =
      matAct (Upsilon X t (midpt e) (ptR e.1)) (deriv (fun s => logSU (Mk X t x Z A s e)) 0) := rfl

theorem Mk_val (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (A : Field ℤ (Lie N)) (s : ℝ) (e : Link ℤ) :
    ((Mk X t x Z A s e : SU N) : YMFlow.Lib.SUChart.Mat N) =
      NormedSpace.exp (s • -((Pi.single x Z : Pt ℤ → Lie N) e.1).mat) *
        ((expSU (trA X t A e) * magField X t e : SU N) : YMFlow.Lib.SUChart.Mat N) *
        NormedSpace.exp (s • ((Pi.single x Z : Pt ℤ → Lie N) e.tgt).mat) * star ((magField X t e : SU N) : YMFlow.Lib.SUChart.Mat N) := by
  have e1 : (expSU ((-s) • (Pi.single x Z : Pt ℤ → Lie N) e.tgt))⁻¹ =
      expSU (s • (Pi.single x Z : Pt ℤ → Lie N) e.tgt) := by
    rw [YMFlow.Lib.SUChart.expSU_inv, neg_neg]
  simp only [Mk, gaugeAct, expMul, e1]
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, YMFlow.Lib.SUChart.coe_inv_SU, YMFlow.Lib.SUChart.expSU_coe, YMFlow.Lib.SUChart.expSU_coe, YMFlow.Lib.SUChart.mat_smul,
    YMFlow.Lib.SUChart.mat_smul, neg_smul, smul_neg]

theorem contDiff_Mk_val (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (A : Field ℤ (Lie N)) (e : Link ℤ) :
    ContDiff ℝ ⊤ (fun s : ℝ => ((Mk X t x Z A s e : SU N) : YMFlow.Lib.SUChart.Mat N)) := by
  simp only [Mk_val]
  have h1 : ∀ B : YMFlow.Lib.SUChart.Mat N, ContDiff ℝ ⊤ (fun s : ℝ => NormedSpace.exp (s • B)) := fun B =>
    YMFlow.Lib.SUChart.contDiff_exp_mat.comp (contDiff_id.smul contDiff_const)
  exact (((h1 _).mul contDiff_const).mul (h1 _)).mul contDiff_const

theorem Mk_zero (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (A : Field ℤ (Lie N)) (e : Link ℤ) :
    Mk X t x Z A 0 e = expSU (trA X t A e) := by
  unfold Mk
  rw [show (fun y => expSU ((-(0 : ℝ)) • (Pi.single x Z : Pt ℤ → Lie N) y)) = (1 : Gauge ℤ N) from
    gS_zero x Z, gaugeAct_one]
  simp [expMul]

/-- An open neighbourhood of `1` on which `logSeries` is smooth and `expSU ∘ logSU = id`. -/
theorem exists_good_nhd : ∃ O : Set (YMFlow.Lib.SUChart.Mat N), IsOpen O ∧ (1 : YMFlow.Lib.SUChart.Mat N) ∈ O ∧
    ∀ M ∈ O, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) logSeries M ∧
      ∀ h : M ∈ Matrix.specialUnitaryGroup (Fin N) ℂ, expSU (logSU ⟨M, h⟩) = ⟨M, h⟩ := by
  have := eventually_contDiffAt_logSeries (N := N) |>.and (eventually_expSU_logSU (N := N))
  rcases mem_nhds_iff.1 this with ⟨O, hO, hOo, h1⟩
  exact ⟨O, hOo, h1, fun M hM => hO hM⟩

/-- The small elements of the Lie algebra: `logSU (expSU Y) = Y` and `exp Y ∈ O`. -/
theorem eventually_small_lie {O : Set (YMFlow.Lib.SUChart.Mat N)} (hOo : IsOpen O) (h1 : (1 : YMFlow.Lib.SUChart.Mat N) ∈ O) :
    ∀ᶠ Y in 𝓝 (0 : Lie N), logSU (expSU Y) = Y ∧ ((expSU Y : SU N) : YMFlow.Lib.SUChart.Mat N) ∈ O := by
  refine YMFlow.Lib.SUChart.eventually_logSU_expSU.and ?_
  have hc : Continuous fun Y : Lie N => ((expSU Y : SU N) : YMFlow.Lib.SUChart.Mat N) :=
    (YMFlow.Lib.SUChart.contDiff_exp_mat (n := 0)).continuous.comp (YMFlow.Lib.SUChart.iota N).continuous
  have : ((expSU (0 : Lie N) : SU N) : YMFlow.Lib.SUChart.Mat N) = 1 := by rw [YMFlow.Lib.SUChart.expSU_zero']; rfl
  exact hc.continuousAt.preimage_mem_nhds (by rw [this]; exact hOo.mem_nhds h1)

/-- The value of the curve at the link `e`. -/
def curveV (X : Lie N) (t : ℝ) (x : Pt ℤ) (Z : Lie N) (A : Field ℤ (Lie N)) (s : ℝ) (e : Link ℤ) :
    Lie N :=
  matAct (Upsilon X t (midpt e) (ptR e.1)) (logSU (Mk X t x Z A s e))

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

/-- `θ_e = ψ_e / 2`. -/
def theta (f : Link ℤ) : ℝ := YMFlow.Lib.Laplace.th1 f / 2

theorem Upsilon_x_m (X : Lie N) (t : ℝ) (f : Link ℤ) :
    Upsilon X t (ptR f.1) (midpt f) = YMFlow.Lib.SUChart.Ex X (theta f * t) := by
  rw [YMFlow.Lib.SUChart.Upsilon_eq_Ex, midpt_zero, midpt_one]
  congr 1
  unfold theta YMFlow.Lib.Laplace.th1 ptR
  have e10 : ((1 : Dir) = 0) ↔ False := by decide
  have e01 : ((0 : Dir) = 1) ↔ False := by decide
  by_cases h : f.2 = 1
  · rw [h]; simp only [e10, if_true, if_false]; ring
  · by_cases h0 : f.2 = 0
    · rw [h0]; simp only [e01, if_true, if_false]; ring
    · simp only [h, h0, if_false]; ring

theorem Upsilon_m_x (X : Lie N) (t : ℝ) (f : Link ℤ) :
    Upsilon X t (midpt f) (ptR f.1) = YMFlow.Lib.SUChart.Ex X (-(theta f * t)) := by
  rw [← YMFlow.Lib.Misc.Upsilon_transpose, Upsilon_x_m, YMFlow.Lib.SUChart.Ex_transpose]

/-- The matrix `𝒟(t)(e,x)`. -/
def Dm (X : Lie N) (t : ℝ) (e : Link ℤ) (x : Pt ℤ) : LieEnd N :=
  (if x = e.tgt then YMFlow.Lib.SUChart.Ex X (theta e * t) else 0) - (if x = e.1 then YMFlow.Lib.SUChart.Ex X (-(theta e * t)) else 0)

theorem Dm_entry (X : Lie N) (t : ℝ) (e : Link ℤ) (x : Pt ℤ) (α β : LieIdx N) :
    inner ℝ (lieBasis N α) (transDA X t 0 (Pi.single x (lieBasis N β)) e) = Dm X t e x α β := by
  unfold transDA
  rw [matAct_zero_field, gaugeDerivD_zero, YMFlow.Lib.Misc.magField_th1, YMFlow.Lib.SUChart.adSU_expSU_eq, Upsilon_m_x,
    inner_basis_matAct_sub, ← YMFlow.Lib.SUChart.matAct_mul, ← YMFlow.Lib.SUChart.Ex_add]
  have hne : e.tgt ≠ e.1 := by
    intro h
    have := congrFun h e.2
    simp [Link.tgt, unit] at this
  have hth : -(theta e * t) + t * YMFlow.Lib.Laplace.th1 e = theta e * t := by unfold theta; ring
  have hc1 : (e.tgt = x) ↔ (x = e.tgt) := eq_comm
  have hc2 : (e.1 = x) ↔ (x = e.1) := eq_comm
  simp only [Pi.single_apply, hc1, hc2]
  unfold Dm
  by_cases h1 : x = e.tgt
  · have h2 : ¬ x = e.1 := fun h => hne (h1 ▸ h)
    simp only [h1, hne, if_true, if_false, YMFlow.Lib.Misc.matAct_zero, inner_zero_right, sub_zero,
      YMFlow.Lib.SUChart.inner_basis_matAct_basis, hth]
  · by_cases h2 : x = e.1
    · subst h2
      have hne' : ¬ e.1 = e.tgt := fun h => hne h.symm
      simp only [hne', if_true, if_false, YMFlow.Lib.Misc.matAct_zero, inner_zero_right, zero_sub, YMFlow.Lib.SUChart.inner_basis_matAct_basis]
      simp
    · simp only [h1, h2, if_false, YMFlow.Lib.Misc.matAct_zero, inner_zero_right, sub_zero]
      simp

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ContDiff
open YMFlow

theorem enorm4_neg (k : Dir → ℝ) : enorm4 (-k) = enorm4 k := by
  simp [enorm4, esq]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Matrix
open YMFlow
variable {N : ℕ}

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem gaugeAct_expMul (g : Gauge ℤ N) (B : Field ℤ (Lie N)) (V : Field ℤ (SU N)) :
    gaugeAct g (expMul B V) = expMul (fun f => adSU (g f.1) (B f)) (gaugeAct g V) := by
  funext f
  simp only [gaugeAct, expMul]
  rw [← mul_assoc (g f.1), YMFlow.Lib.SUChart.mul_expSU]
  simp only [mul_assoc]

theorem hess2_gauge {h : Field ℤ (SU N) → ℝ} (hg : GaugeInv h) (g : Gauge ℤ N) (V : Field ℤ (SU N))
    (v w : Field ℤ (Lie N)) :
    hess2 h (gaugeAct g V) v w =
      hess2 h V (fun f => adSU (g f.1)⁻¹ (v f)) (fun f => adSU (g f.1)⁻¹ (w f)) := by
  unfold hess2
  congr 2
  funext s
  rw [← hg g (expMul _ V), gaugeAct_expMul]
  congr 2
  funext f
  simp only [Pi.add_apply, Pi.smul_apply, YMFlow.Lib.SUChart.adSU_add, YMFlow.Lib.SUChart.adSU_smul, YMFlow.Lib.SUChart.adSU_adSU_inv]

theorem adSU_atLink (g : Gauge ℤ N) (e : Link ℤ) (Y : Lie N) :
    (fun f : Link ℤ => adSU (g f.1)⁻¹ (atLink e Y f)) = atLink e (adSU (g e.1)⁻¹ Y) := by
  funext f
  by_cases h : f = e
  · subst h; simp [atLink]
  · simp [atLink, h, YMFlow.Lib.SUChart.adSU_zero]

theorem adSU_atLink_const (G : SU N) (e : Link ℤ) (Y : Lie N) :
    (fun f : Link ℤ => adSU G⁻¹ (atLink e Y f)) = atLink e (adSU G⁻¹ Y) :=
  adSU_atLink (fun _ => G) e Y

theorem translate_atLink (u : Pt ℤ) (e : Link ℤ) (Y : Lie N) :
    translate u (atLink (YMFlow.Lib.Misc.tl u e) Y) = atLink e Y := by
  funext f
  by_cases h : f = e
  · subst h; simp [translate, atLink, YMFlow.Lib.Misc.tl]
  · have h' : ((f.1 + u, f.2) : Link ℤ) ≠ YMFlow.Lib.Misc.tl u e := by
      intro h''
      simp only [YMFlow.Lib.Misc.tl, Prod.mk.injEq, add_left_inj] at h''
      exact h (Prod.ext h''.1 h''.2)
    simp [translate, atLink, h, h']

theorem hess2_translate (h : Field ℤ (SU N) → ℝ) (u : Pt ℤ) (V : Field ℤ (SU N)) (e e' : Link ℤ)
    (Y Y' : Lie N) :
    hess2 (fun U => h (translate u U)) V (atLink (YMFlow.Lib.Misc.tl u e) Y) (atLink (YMFlow.Lib.Misc.tl u e') Y') =
      hess2 h (translate u V) (atLink e Y) (atLink e' Y') := by
  unfold hess2
  congr 2
  funext s
  rw [← translate_atLink u e Y, ← translate_atLink u e' Y']
  rfl

theorem hT_shift (W : LocalTerms N c Cj) (p : Pt ℤ × Finset (Link ℤ)) (u : Pt ℤ) :
    YMFlow.Lib.Series.fT W (p.1 + u, p.2) = fun U => YMFlow.Lib.Series.fT W p (translate u U) := by
  funext U
  simp only [YMFlow.Lib.Series.fT]
  congr 1
  funext f
  simp only [translate, add_assoc]

theorem hT_gauge (W : LocalTerms N c Cj) (p : Pt ℤ × Finset (Link ℤ)) : GaugeInv (YMFlow.Lib.Series.fT W p) := by
  intro g U
  simp only [YMFlow.Lib.Series.fT]
  have e1 : translate p.1 (gaugeAct g U) = gaugeAct (fun x => g (x + p.1)) (translate p.1 U) := by
    funext f
    simp only [translate, gaugeAct, Link.tgt]
    congr 3
    abel
  rw [e1]
  exact W.gauge p.2 _ _

/-- The gauge transformation `g(x) = exp(-t u₀ x₁ X)`. -/
def gmag (X : Lie N) (t : ℝ) (u : Pt ℤ) : Gauge ℤ N := fun x => expSU ((-(t * (u 0 : ℝ) * (x 1 : ℝ))) • X)

theorem unit_apply_one (i : Dir) : ((unit i : Pt ℤ) 1 : ℝ) = if i = 1 then 1 else 0 := by
  by_cases h : i = 1
  · subst h; simp [unit]
  · simp [unit, Ne.symm h, h]

theorem translate_magField (X : Lie N) (t : ℝ) (u : Pt ℤ) :
    translate u (magField X t) = gaugeAct (gmag X t u) (magField X t) := by
  funext f
  simp only [translate, gaugeAct, magField, gmag, Link.tgt]
  have h1 : (((f.1 + unit f.2 : Pt ℤ) 1 : ℤ) : ℝ) = (f.1 1 : ℝ) + if f.2 = 1 then 1 else 0 := by
    rw [Pi.add_apply, Int.cast_add, unit_apply_one]
  rw [h1, YMFlow.Lib.SUChart.expSU_inv]
  split_ifs with h
  · rw [YMFlow.Lib.SUChart.expSU_mul_smul, YMFlow.Lib.SUChart.expSU_mul_smul]
    congr 2
    push_cast [Pi.add_apply]
    ring
  · rw [mul_one, YMFlow.Lib.SUChart.expSU_mul_smul]
    have : -(t * (u 0 : ℝ) * (f.1 1 : ℝ)) + -(-(t * (u 0 : ℝ) * ((f.1 1 : ℝ) + 0))) = 0 := by ring
    rw [this, zero_smul, YMFlow.Lib.SUChart.expSU_zero']

theorem gauge_const_magField (X : Lie N) (t r : ℝ) :
    gaugeAct (fun _ => expSU (r • X)) (magField X t) = magField X t := by
  funext f
  simp only [gaugeAct, magField]
  rw [YMFlow.Lib.SUChart.expSU_inv]
  split_ifs
  · rw [YMFlow.Lib.SUChart.expSU_mul_smul, YMFlow.Lib.SUChart.expSU_mul_smul]
    congr 2; ring
  · rw [mul_one, YMFlow.Lib.SUChart.expSU_mul_smul, add_neg_cancel, zero_smul, YMFlow.Lib.SUChart.expSU_zero']

/-- The matrix of `hess2 h V` at the links `e`, `e'` in `lieBasis`. -/
def hmat (h : Field ℤ (SU N) → ℝ) (V : Field ℤ (SU N)) (e e' : Link ℤ) : LieEnd N :=
  fun γ δ => hess2 h V (atLink e (lieBasis N γ)) (atLink e' (lieBasis N δ))

theorem hess2_mat {h : Field ℤ (SU N) → ℝ} {T : Finset (Link ℤ)} (hdep : DependsOn h (T : Set (Link ℤ)))
    (hsm : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) h T) (V : Field ℤ (SU N)) (e e' : Link ℤ) (M M' : LieEnd N)
    (α β : LieIdx N) :
    hess2 h V (atLink e (matAct M (lieBasis N α))) (atLink e' (matAct M' (lieBasis N β))) =
      (M.transpose * hmat h V e e' * M') α β := by
  rw [YMFlow.Lib.SUChart.matAct_basis, YMFlow.Lib.SUChart.matAct_basis, hess2_sum hdep hsm]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, hmat]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
  ring

theorem Hp_eq_hmat (W : LocalTerms N c Cj) (X : Lie N) (e e' : Link ℤ) (p : Pt ℤ × Finset (Link ℤ)) (t : ℝ) :
    Hp W X e e' p t = hmat (YMFlow.Lib.Series.fT W p) (magField X t) e e' := rfl

theorem gmag_inv (X : Lie N) (t : ℝ) (u x : Pt ℤ) :
    (gmag X t u x)⁻¹ = expSU ((t * (u 0 : ℝ) * (x 1 : ℝ)) • X) := by
  rw [gmag, YMFlow.Lib.SUChart.expSU_inv, neg_neg]

/-- The entrywise sum of a family of matrices. -/
def tsumM {ι : Type*} (H : ι → LieEnd N) : LieEnd N := fun a b => ∑' p, H p a b

theorem tsum_sandwich {ι : Type*} (H : ι → LieEnd N) (hs : ∀ a b, Summable fun p => H p a b)
    (M M' : LieEnd N) :
    tsumM (fun p => M.transpose * H p * M') = M.transpose * tsumM H * M' := by
  ext α β
  have hkey : ∀ H' : LieEnd N, (M.transpose * H' * M') α β = ∑ δ, ∑ γ, M γ α * M' δ β * H' γ δ := by
    intro H'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun γ _ => by ring
  simp only [tsumM, hkey]
  rw [Summable.tsum_finsetSum (fun δ _ => summable_sum fun γ _ => (hs γ δ).mul_left _)]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Summable.tsum_finsetSum (fun γ _ => (hs γ δ).mul_left _)]
  exact Finset.sum_congr rfl fun γ _ => tsum_mul_left

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The term `a_X ∘ θ_x` at the transported field. -/
def tTerm (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ))
    (A : Field ℤ (Lie N)) : ℝ :=
  W.a p.2 (translate p.1 (transField X t A))

theorem tTerm_gauge (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ) (p : Pt ℤ × Finset (Link ℤ))
    {A A' : Field ℤ (Lie N)} (g : Gauge ℤ N) (h : transField X t A' = gaugeAct g (transField X t A)) :
    tTerm W X t p A' = tTerm W X t p A := by
  unfold tTerm
  rw [h, YMFlow.Lib.Misc.translate_gaugeAct_Remainder, W.gauge]

/-- The transported coordinates on the links of `Y`. -/
def restr (X : Lie N) (t : ℝ) (Y : Finset (Link ℤ)) (A : Field ℤ (Lie N)) : Y → Lie N :=
  fun e => trA X t A e.1

theorem restr_add (X : Lie N) (t : ℝ) (Y : Finset (Link ℤ)) (A A' : Field ℤ (Lie N)) :
    restr X t Y (A + A') = restr X t Y A + restr X t Y A' := by
  funext e
  simp [restr, trA, YMFlow.Lib.SUChart.matAct_add]

theorem restr_smul (X : Lie N) (t : ℝ) (Y : Finset (Link ℤ)) (r : ℝ) (A : Field ℤ (Lie N)) :
    restr X t Y (r • A) = r • restr X t Y A := by
  funext e
  simp [restr, trA, YMFlow.Lib.SUChart.matAct_smul]

theorem restr_sum (X : Lie N) (t : ℝ) (Y : Finset (Link ℤ)) {k : ℕ} (y : Fin k → ℝ)
    (F : Fin k → Field ℤ (Lie N)) : restr X t Y (∑ i, y i • F i) = ∑ i, y i • restr X t Y (F i) := by
  funext e
  simp [restr, trA, Finset.sum_apply, ← YMFlow.Lib.SUChart.matActL_apply, map_sum, map_smul]

theorem restr_zero (X : Lie N) (t : ℝ) (Y : Finset (Link ℤ)) : restr X t Y 0 = 0 := by
  funext e
  simp [restr, trA, YMFlow.Lib.Misc.matAct_zero]

/-- `restr` of `extK` is a continuous linear map of the variables. -/
def restrExtL (X : Lie N) (t : ℝ) (Y K : Finset (Link ℤ)) : (K → Lie N) →L[ℝ] (Y → Lie N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun b => restr X t Y (extK K b)
      map_add' := fun b b' => by rw [extK_add, restr_add]
      map_smul' := fun r b => by rw [extK_smul, restr_smul]; rfl }

end YMFlow.Lib.Taylor
