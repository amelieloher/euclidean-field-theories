module

public import SigmaModel.Proofs.Bg.Lattice.Poisson.Aliases
public import SigmaModel.Proofs.Bg.Lattice.Poisson.CoefficientBounds
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fourier decay for an order-two symbol

`PoissonOrderTwo.Stmt` at L3136. Split the integral at the reciprocal frequency.
Bound the inner term by volume and integrate the sixth derivative of the outer term.
-/

public section

namespace SigmaModel.Bg

open Filter MeasureTheory Set PoissonBounds
open scoped Topology

private def orderTwoBump : ContDiffBump (0 : Momentum) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def innerCutoff (a : ℝ) (p : Momentum) : ℝ :=
  orderTwoBump (a⁻¹ • p)

private noncomputable def outerCutoff (a : ℝ) (p : Momentum) : ℝ :=
  1 - innerCutoff a p

private theorem innerCutoff_smooth (a : ℝ) : ContDiff ℝ 6 (innerCutoff a) :=
  orderTwoBump.contDiff.comp (contDiff_id.const_smul _)

private theorem innerCutoff_one {a : ℝ} (ha : 0 < a) {p : Momentum} (hp : ‖p‖ ≤ a) :
    innerCutoff a p = 1 := by
  refine orderTwoBump.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
  change a⁻¹ * ‖p‖ ≤ 1
  exact (inv_mul_le_iff₀ ha).mpr (by simpa using hp)

private theorem innerCutoff_zero {a : ℝ} (ha : 0 < a) {p : Momentum} (hp : 2 * a ≤ ‖p‖) :
    innerCutoff a p = 0 := by
  refine orderTwoBump.zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
  change 2 ≤ a⁻¹ * ‖p‖
  exact (le_inv_mul_iff₀ ha).mpr (by simpa [mul_comm] using hp)

private theorem outerCutoff_smooth (a : ℝ) : ContDiff ℝ 6 (outerCutoff a) :=
  contDiff_const.sub (innerCutoff_smooth a)

private theorem outerCutoff_eventually_one {a : ℝ} (ha : 0 < a) {p : Momentum}
    (hp : 2 * a < ‖p‖) : outerCutoff a =ᶠ[𝓝 p] (fun _ => 1) := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hp] with q hq
  exact sub_eq_self.mpr (innerCutoff_zero ha hq.le)

private theorem outerCutoff_derivatives :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ a > 0, ∀ i ≤ 6, ∀ p : Momentum,
      ‖iteratedFDeriv ℝ i (outerCutoff a) p‖ ≤ M * (a⁻¹) ^ i := by
  classical
  have hb (i : Fin 7) :
      ∃ M : ℝ, ∀ p ∈ cube 2, ‖iteratedFDeriv ℝ (i : ℕ) (outerCutoff 1) p‖ ≤ M := by
    have hc := (outerCutoff_smooth 1).continuous_iteratedFDeriv
      (m := (i : ℕ)) (by exact_mod_cast show (i : ℕ) ≤ 6 by omega)
    obtain ⟨M, hM⟩ := (isCompact_cube 2).bddAbove_image hc.norm.continuousOn
    exact ⟨M, fun p hp => hM ⟨p, hp, rfl⟩⟩
  choose K hK using hb
  let M : ℝ := 1 + ∑ i, max 0 (K i)
  have hM : 1 ≤ M := by
    dsimp only [M]
    have hs : 0 ≤ ∑ i, max 0 (K i) := by positivity
    linarith
  have hbase (i : ℕ) (hi : i ≤ 6) (p : Momentum) :
      ‖iteratedFDeriv ℝ i (outerCutoff 1) p‖ ≤ M := by
    by_cases hp : p ∈ cube 2
    · let j : Fin 7 := ⟨i, by omega⟩
      calc
        _ ≤ K j := hK j p hp
        _ ≤ max 0 (K j) := le_max_right _ _
        _ ≤ ∑ l, max 0 (K l) := Finset.single_le_sum (fun _ _ => le_max_left _ _) (by simp)
        _ ≤ M := by dsimp only [M]; linarith
    · have hp' : 2 * (1 : ℝ) < ‖p‖ := lt_of_not_ge fun h =>
        hp (mem_cube_of_norm_le (by simpa using h))
      rw [((outerCutoff_eventually_one one_pos hp').iteratedFDeriv ℝ i).eq_of_nhds]
      by_cases hi₀ : i = 0
      · subst i
        simpa only [norm_iteratedFDeriv_zero, norm_one] using hM
      · rw [iteratedFDeriv_const_of_ne hi₀, Pi.zero_apply, norm_zero]
        linarith
  refine ⟨M, hM, ?_⟩
  intro a ha i hi p
  let L : Momentum →L[ℝ] Momentum := a⁻¹ • ContinuousLinearMap.id ℝ Momentum
  have hL : ‖L‖ ≤ a⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    simp [L, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
  have hcomp : outerCutoff a = outerCutoff 1 ∘ L := by
    funext x
    simp [outerCutoff, innerCutoff, L]
  rw [hcomp, L.iteratedFDeriv_comp_right (outerCutoff_smooth 1) p (by exact_mod_cast hi)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    mul_le_mul (hbase i hi (L p)) (pow_le_pow_left₀ (norm_nonneg L) hL i)
      (by positivity) (by linarith)

private def puncturedCube : Set Momentum := Metric.ball 0 (2 * Real.pi) \ {0}

private theorem isOpen_puncturedCube : IsOpen puncturedCube :=
  Metric.isOpen_ball.sdiff isClosed_singleton

private theorem mem_puncturedCube {p : Momentum} (hp : p ∈ cube Real.pi) (h₀ : p ≠ 0) :
    p ∈ puncturedCube := by
  refine ⟨?_, h₀⟩
  rw [Metric.mem_ball, dist_zero_right]
  linarith [norm_le_of_mem_cube Real.pi_pos.le hp, Real.pi_pos]

private theorem orderTwo_smoothOn {f : Momentum → ℂ}
    (hf : ContDiffOn ℝ 6 f {p | ∃ i, ∀ k : ℤ, p i ≠ 2 * Real.pi * (k : ℝ)}) :
    ContDiffOn ℝ 6 f puncturedCube := by
  refine hf.mono fun p hp => ?_
  have hp₀ : p ≠ 0 := hp.2
  have hp' : ‖p‖ < 2 * Real.pi := by simpa [dist_zero_right] using hp.1
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra! H
    exact hp₀ (funext H)
  refine ⟨i, fun k hk => ?_⟩
  rcases eq_or_ne k 0 with rfl | hk₀
  · exact hi (by simpa using hk)
  have hk' : (1 : ℝ) ≤ |(k : ℝ)| := by
    exact_mod_cast (Int.one_le_abs hk₀)
  have hpi : |p i| < 2 * Real.pi := (norm_le_pi_norm p i).trans_lt hp'
  rw [hk, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hpi
  nlinarith [mul_le_mul_of_nonneg_left hk' (show 0 ≤ 2 * Real.pi by positivity)]

private theorem outerSymbol_smooth {f : Momentum → ℂ}
    (hf : ContDiffOn ℝ 6 f puncturedCube) {a : ℝ} (ha : 0 < a)
    (p : Momentum) (hp : p ∈ cube Real.pi) :
    ContDiffAt ℝ 6 (fun q => outerCutoff a q • f q) p := by
  by_cases hp₀ : p = 0
  · subst p
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    have hball : Metric.ball (0 : Momentum) a ∈ 𝓝 0 := Metric.ball_mem_nhds _ ha
    filter_upwards [hball] with q hq
    have hn : ‖q‖ ≤ a := by
      exact (by simpa [dist_zero_right] using hq : ‖q‖ < a).le
    simp [outerCutoff, innerCutoff_one ha hn]
  · exact (outerCutoff_smooth a).contDiffAt.smul
      (hf.contDiffAt (isOpen_puncturedCube.mem_nhds (mem_puncturedCube hp hp₀)))

private theorem outerSymbol_facePeriodic {f : Momentum → ℂ} (hf : FacePeriodic f)
    {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    FacePeriodic (fun q => outerCutoff a q • f q) := by
  unfold FacePeriodic at hf ⊢
  intro i p hp hi
  let v : Momentum := Pi.single i (2 * Real.pi)
  have h₁ : 2 * a < ‖p‖ := by
    have h := norm_le_pi_norm p i
    rw [Real.norm_eq_abs, hi, abs_neg, abs_of_pos Real.pi_pos] at h
    linarith [Real.pi_gt_three]
  have hshift : (p + v) i = Real.pi := by
    simp only [v, Pi.add_apply, Pi.single_eq_same, hi]
    ring
  have h₂ : 2 * a < ‖p + v‖ := by
    have h := norm_le_pi_norm (p + v) i
    rw [Real.norm_eq_abs, hshift, abs_of_pos Real.pi_pos] at h
    linarith [Real.pi_gt_three]
  have he := (outerCutoff_eventually_one ha h₂).comp_tendsto
    ((continuous_id.add continuous_const).continuousAt (x := p))
  filter_upwards [hf i p hp hi, outerCutoff_eventually_one ha h₁, he] with q hq hleft hright
  change outerCutoff a (q + v) = 1 at hright
  change f (q + v) = f q at hq
  change outerCutoff a (q + v) • f (q + v) = outerCutoff a q • f q
  rw [hright, hleft, hq]


private theorem orderTwo_value_bound {B : ℝ} {f : Momentum → ℂ} (h₀ : f 0 = 0)
    (hb : ∀ j ≤ 6, ∀ p : Momentum, p ≠ 0 → p ∈ cube Real.pi →
      ‖iteratedFDeriv ℝ j f p‖ ≤ B * ‖p‖ ^ ((2 : ℤ) - (j : ℤ)))
    {p : Momentum} (hp : p ∈ cube Real.pi) :
    ‖f p‖ ≤ B * ‖p‖ ^ 2 := by
  by_cases hz : p = 0
  · simp [hz, h₀]
  · simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero,
      show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast] using hb 0 (by decide) p hz hp

private theorem cutoffTerm_bound {M B a r : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (ha : 0 < a) (har : a ≤ r) (hra : r ≤ 2 * a) {i : ℕ} (hi : i ≤ 6) :
    (M * (a⁻¹) ^ i) * (B * r ^ ((2 : ℤ) - ((6 - i : ℕ) : ℤ))) ≤
      1024 * M * B / (a + r) ^ 4 := by
  have hr : 0 < r := ha.trans_le har
  have he : (2 : ℤ) - ((6 - i : ℕ) : ℤ) = (i : ℤ) - 4 := by omega
  rw [he, zpow_sub₀ hr.ne', zpow_natCast, show r ^ (4 : ℤ) = r ^ (4 : ℕ) by norm_cast]
  have hr₂ : r / a ≤ 2 := (div_le_iff₀ ha).mpr hra
  have hp : (r / a) ^ i ≤ (64 : ℝ) := by
    calc
      _ ≤ (2 : ℝ) ^ i := pow_le_pow_left₀ (by positivity) hr₂ i
      _ ≤ (2 : ℝ) ^ 6 := pow_le_pow_right₀ (by norm_num) hi
      _ = _ := by norm_num
  have hd : (a + r) ^ 4 ≤ 16 * r ^ 4 := by
    calc
      _ ≤ (2 * r) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by ring
  calc
    _ = M * B * (r / a) ^ i / r ^ 4 := by simp only [div_eq_mul_inv, inv_pow]; ring
    _ ≤ M * B * 64 / r ^ 4 := by gcongr
    _ ≤ 1024 * M * B / (a + r) ^ 4 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ M * B * 64 by positivity)
      linarith only [hh]

private theorem orderTwo_outer_derivative {M B a : ℝ} (hM : 1 ≤ M)
    (hB : 0 ≤ B) (ha : 0 < a) {f : Momentum → ℂ} (hf : ContDiffOn ℝ 6 f puncturedCube)
    (hχ : ∀ i ≤ 6, ∀ p : Momentum,
      ‖iteratedFDeriv ℝ i (outerCutoff a) p‖ ≤ M * (a⁻¹) ^ i)
    (hb : ∀ j ≤ 6, ∀ p : Momentum, p ≠ 0 → p ∈ cube Real.pi →
      ‖iteratedFDeriv ℝ j f p‖ ≤ B * ‖p‖ ^ ((2 : ℤ) - (j : ℤ)))
    {p : Momentum} (hp : p ∈ cube Real.pi) :
    ‖iteratedFDeriv ℝ 6 (fun q => outerCutoff a q • f q) p‖ ≤
      65536 * M * B / (a + ‖p‖) ^ 4 := by
  by_cases hsmall : ‖p‖ < a
  · have he : (fun q => outerCutoff a q • f q) =ᶠ[𝓝 p] (0 : Momentum → ℂ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hsmall] with q hq
      simp [outerCutoff, innerCutoff_one ha hq.le]
    rw [(he.iteratedFDeriv ℝ 6).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    positivity
  have har : a ≤ ‖p‖ := le_of_not_gt hsmall
  have hr : 0 < ‖p‖ := ha.trans_le har
  have hp₀ : p ≠ 0 := norm_pos_iff.mp hr
  by_cases hlarge : 2 * a < ‖p‖
  · have he : (fun q => outerCutoff a q • f q) =ᶠ[𝓝 p] f := by
      filter_upwards [outerCutoff_eventually_one ha hlarge] with q hq
      simp [hq]
    rw [(he.iteratedFDeriv ℝ 6).eq_of_nhds]
    have h := hb 6 le_rfl p hp₀ hp
    norm_num [zpow_neg] at h
    refine h.trans ?_
    have hden : (a + ‖p‖) ^ 4 ≤ 16 * ‖p‖ ^ 4 := by
      calc
        _ ≤ (2 * ‖p‖) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = _ := by ring
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ B * (16 * ‖p‖ ^ 4) := by gcongr
      _ ≤ _ := by
        have hm : 0 ≤ 65536 * M - 16 := by linarith
        have hb' : 0 ≤ B * ‖p‖ ^ 4 := by positivity
        nlinarith [mul_nonneg hb' hm]
  have hmem := mem_puncturedCube hp hp₀
  have hmul := norm_iteratedFDerivWithin_smul_le
    (outerCutoff_smooth a).contDiffOn hf isOpen_puncturedCube.uniqueDiffOn hmem
    (n := 6) (by norm_num)
  simp_rw [iteratedFDerivWithin_of_isOpen _ isOpen_puncturedCube hmem] at hmul
  refine hmul.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (6 + 1),
        ((6 : ℕ).choose i : ℝ) * (1024 * M * B / (a + ‖p‖) ^ 4) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ 6 := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact (mul_le_mul (hχ i hi' p) (hb (6 - i) (Nat.sub_le ..) p hp₀ hp)
        (norm_nonneg _) (by positivity)).trans
          (cutoffTerm_bound (by linarith) hB ha har (le_of_not_gt hlarge) hi')
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      norm_num
      ring

private theorem orderTwo_inner_integral {B a : ℝ} (hB : 0 ≤ B) (ha : 0 < a)
    (ha₁ : a ≤ 1) {f : Momentum → ℂ}
    (hb : ∀ p ∈ cube Real.pi, ‖f p‖ ≤ B * ‖p‖ ^ 2) :
    (∫ p in cube Real.pi, ‖innerCutoff a p • f p‖) ≤ 64 * B * a ^ 4 := by
  have hzero (p : Momentum) (hp : p ∉ cube (2 * a)) :
      ‖innerCutoff a p • f p‖ = 0 := by
    have h := lt_of_not_ge fun hh : ‖p‖ ≤ 2 * a => hp (mem_cube_of_norm_le hh)
    simp [innerCutoff_zero ha h.le]
  have hsub : cube (2 * a) ⊆ cube Real.pi := fun p hp =>
    mem_cube.mpr fun i => (mem_cube.mp hp i).trans (by linarith [Real.pi_gt_three])
  have he : (∫ p in cube Real.pi, ‖innerCutoff a p • f p‖) =
      ∫ p in cube (2 * a), ‖innerCutoff a p • f p‖ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := volume.restrict (cube Real.pi)) hzero,
      Measure.restrict_restrict (isCompact_cube (2 * a)).measurableSet,
      inter_eq_left.mpr hsub]
  rw [he]
  calc
    _ ≤ (B * (2 * a) ^ 2) * volume.real (cube (2 * a)) := by
      have h := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure Momentum))
        (C := B * (2 * a) ^ 2) (isCompact_cube (2 * a)).measure_lt_top
        (f := fun p => ‖innerCutoff a p • f p‖) (fun p hp => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          have hχ₀ : 0 ≤ innerCutoff a p := orderTwoBump.nonneg
          have hχ₁ : innerCutoff a p ≤ 1 := orderTwoBump.le_one
          rw [norm_smul, Real.norm_of_nonneg hχ₀]
          refine (mul_le_of_le_one_left (norm_nonneg _) hχ₁).trans ((hb p (hsub hp)).trans ?_)
          gcongr
          exact norm_le_of_mem_cube (by positivity) hp)
      rwa [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h
    _ = _ := by rw [volume_cube (show 0 ≤ 2 * a by positivity)]; ring


private noncomputable def reciprocalMass : ℝ :=
  ∫ p : Momentum, ((1 + ‖p‖) ^ 4)⁻¹

private theorem reciprocalMass_nonneg : 0 ≤ reciprocalMass :=
  integral_nonneg fun _ => by positivity

private theorem reciprocal_integrable :
    Integrable (fun p : Momentum => ((1 + ‖p‖) ^ 4)⁻¹) := by
  have h := integrable_one_add_norm (μ := (volume : Measure Momentum)) (r := 4) (by
    simp only [Module.finrank_pi, Fintype.card_fin, Nat.cast_ofNat]
    norm_num)
  convert h using 1
  funext p
  rw [Real.rpow_neg (by positivity), show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]

private theorem reciprocal_scale {a : ℝ} (ha : 0 < a) :
    Integrable (fun p : Momentum => ((a + ‖p‖) ^ 4)⁻¹) ∧
      (∫ p : Momentum, ((a + ‖p‖) ^ 4)⁻¹) = reciprocalMass / a ^ 2 := by
  let J (p : Momentum) := ((1 + ‖p‖) ^ 4)⁻¹
  have he (p : Momentum) : ((a + ‖p‖) ^ 4)⁻¹ = (a ^ 4)⁻¹ * J (a⁻¹ • p) := by
    have hh : a * (1 + a⁻¹ * ‖p‖) = a + ‖p‖ := by
      field_simp
    simp only [J, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    rw [← hh, mul_pow]
    simp [mul_comm]
  simp_rw [he]
  constructor
  · exact (reciprocal_integrable.comp_smul (inv_ne_zero ha.ne')).const_mul _
  · rw [integral_const_mul, Measure.integral_comp_smul volume J a⁻¹]
    simp only [Module.finrank_pi, Fintype.card_fin, inv_pow, inv_inv,
      abs_of_nonneg (show 0 ≤ a ^ 2 by positivity), smul_eq_mul]
    change (a ^ 4)⁻¹ * (a ^ 2 * reciprocalMass) = _
    field_simp

private theorem orderTwo_outer_integral {M B a : ℝ} (hM : 1 ≤ M)
    (hB : 0 ≤ B) (ha : 0 < a) {g : Momentum → ℂ}
    (hg : ∀ p ∈ cube Real.pi, ContDiffAt ℝ 6 g p)
    (hb : ∀ p ∈ cube Real.pi,
      ‖iteratedFDeriv ℝ 6 g p‖ ≤ 65536 * M * B / (a + ‖p‖) ^ 4) :
    (∫ p in cube Real.pi, ‖iteratedFDeriv ℝ 6 g p‖) ≤
      (65536 * M * B * reciprocalMass) / a ^ 2 := by
  let H (p : Momentum) := (65536 * M * B) * ((a + ‖p‖) ^ 4)⁻¹
  have hH : Integrable H := (reciprocal_scale ha).1.const_mul _
  have hH₀ (p : Momentum) : 0 ≤ H p := by dsimp only [H]; positivity
  have hcont : ContinuousOn (iteratedFDeriv ℝ 6 g) (cube Real.pi) := fun p hp =>
    ((hg p hp).continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
  calc
    _ ≤ ∫ p in cube Real.pi, H p :=
      setIntegral_mono_on (hcont.norm.integrableOn_compact (isCompact_cube _))
        hH.integrableOn (isCompact_cube _).measurableSet (fun p hp => by
          simpa only [H, div_eq_mul_inv] using hb p hp)
    _ ≤ ∫ p, H p := setIntegral_le_integral hH (Eventually.of_forall hH₀)
    _ = _ := by
      simp only [H, integral_const_mul, (reciprocal_scale ha).2]
      ring

private theorem orderTwo_raw_bound :
    ∃ K : ℝ, 0 < K ∧
      ∀ B > 0, ∀ (f : Momentum → ℂ), Continuous f → f 0 = 0 → FacePeriodic f →
        ContDiffOn ℝ 6 f puncturedCube →
        (∀ j ≤ 6, ∀ p : Momentum, p ≠ 0 → p ∈ cube Real.pi →
          ‖iteratedFDeriv ℝ j f p‖ ≤ B * ‖p‖ ^ ((2 : ℤ) - (j : ℤ))) →
        ∀ z, ‖rawCoeff f z‖ ≤ K * B / (1 + latticeRadius z) ^ 4 := by
  obtain ⟨M, hM, hχ⟩ := outerCutoff_derivatives
  let K₀ := 65536 * M * reciprocalMass
  have hK₀ : 0 ≤ K₀ := by positivity [reciprocalMass_nonneg]
  let K : ℝ := 16 * Real.pi ^ 2 * (2 * Real.pi) ^ 2 + 64 + 4 ^ 6 * K₀
  refine ⟨K, by positivity, ?_⟩
  intro B hB f hf hf₀ hp hdiff hb z
  let R := latticeRadius z
  have hR : 0 ≤ R := radius_nonneg z
  have hv (p : Momentum) (hp : p ∈ cube Real.pi) := orderTwo_value_bound hf₀ hb hp
  by_cases hlow : R ≤ 1
  · have hraw : ‖rawCoeff f z‖ ≤ B * Real.pi ^ 2 * (2 * Real.pi) ^ 2 := by
      refine (rawCoeff_norm_le _ _).trans ?_
      have h := norm_setIntegral_le_of_norm_le_const
        (f := fun p => ‖f p‖) (μ := (volume : Measure Momentum))
        (C := B * Real.pi ^ 2) (isCompact_cube Real.pi).measure_lt_top
        (fun p hp => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          refine (hv p hp).trans ?_
          gcongr
          exact norm_le_of_mem_cube Real.pi_pos.le hp)
      rwa [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
        volume_cube Real.pi_pos.le] at h
    apply (le_div_iff₀ (by positivity : 0 < (1 + R) ^ 4)).mpr
    calc
      _ ≤ (B * Real.pi ^ 2 * (2 * Real.pi) ^ 2) * 16 := by
        gcongr
        exact (pow_le_pow_left₀ (by positivity) (show 1 + R ≤ 2 by linarith) 4).trans_eq
          (by norm_num)
      _ ≤ K * B := by
        dsimp only [K]
        nlinarith [mul_nonneg hK₀ hB.le]
  let a := (1 + R)⁻¹
  have ha : 0 < a := by positivity
  have ha₁ : a ≤ 1 := by
    dsimp only [a]
    exact (inv_le_one₀ (by positivity)).mpr (by linarith)
  let v (p : Momentum) := innerCutoff a p • f p
  let g (p : Momentum) := outerCutoff a p • f p
  have hsplit : f = fun p => v p + g p := by
    funext p
    dsimp only [v, g, outerCutoff]
    rw [← add_smul]
    simp
  have hvcont : Continuous v := (innerCutoff_smooth a).continuous.smul hf
  have hg (p : Momentum) (hx : p ∈ cube Real.pi) := outerSymbol_smooth hdiff ha p hx
  have hgcont : ContinuousOn g (cube Real.pi) := fun p hp =>
    (hg p hp).continuousAt.continuousWithinAt
  have hin : ‖rawCoeff v z‖ ≤ 64 * B * a ^ 4 :=
    (rawCoeff_norm_le v z).trans (orderTwo_inner_integral hB.le ha ha₁ hv)
  obtain ⟨i, hi⟩ := exists_large_coordinate z
  have hout : |(z i : ℝ)| ^ 6 * ‖rawCoeff g z‖ ≤ K₀ * B / a ^ 2 := by
    refine (rawCoeff_moment_bound hg (outerSymbol_facePeriodic hp ha ha₁) z i).trans ?_
    refine (orderTwo_outer_integral hM hB.le ha hg (fun _ hx =>
      orderTwo_outer_derivative hM hB.le ha hdiff (hχ a ha) hb hx)).trans_eq ?_
    dsimp only [K₀]
    ring
  have hfreq : 1 / 4 ≤ a * |(z i : ℝ)| := by
    apply (le_inv_mul_iff₀ (show 0 < 1 + R by positivity)).mpr
    change R ≤ 2 * |(z i : ℝ)| at hi
    linarith
  have hgain : ‖rawCoeff g z‖ ≤ 4 ^ 6 * K₀ * B * a ^ 4 := by
    have h₁ := pow_le_pow_left₀ (show 0 ≤ (1 / 4 : ℝ) by norm_num) hfreq 6
    have h₂ := mul_le_mul_of_nonneg_left hout (show 0 ≤ a ^ 6 by positivity)
    have h₃ : (1 / 4 : ℝ) ^ 6 * ‖rawCoeff g z‖ ≤ K₀ * B * a ^ 4 := by
      calc
        _ ≤ (a * |(z i : ℝ)|) ^ 6 * ‖rawCoeff g z‖ :=
          mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
        _ ≤ a ^ 6 * (K₀ * B / a ^ 2) := by simpa only [mul_pow, mul_assoc] using h₂
        _ = _ := by field_simp
    norm_num at h₃ ⊢
    linarith only [h₃]
  calc
    ‖rawCoeff f z‖ = ‖rawCoeff v z + rawCoeff g z‖ := by
      rw [hsplit, rawCoeff_add hvcont.continuousOn hgcont]
    _ ≤ ‖rawCoeff v z‖ + ‖rawCoeff g z‖ := norm_add_le _ _
    _ ≤ 64 * B * a ^ 4 + 4 ^ 6 * K₀ * B * a ^ 4 := add_le_add hin hgain
    _ ≤ K * B / (1 + R) ^ 4 := by
      rw [div_eq_mul_inv, ← inv_pow]
      change _ ≤ K * B * a ^ 4
      dsimp only [K]
      nlinarith [show 0 ≤ 16 * Real.pi ^ 2 * (2 * Real.pi) ^ 2 * B * a ^ 4 by positivity]

theorem PoissonOrderTwo.proof : PoissonOrderTwo.Stmt := by
  intro B r hB hr
  obtain ⟨K, hK, hraw⟩ := orderTwo_raw_bound
  let D := ((2 * Real.pi) ^ 2)⁻¹ * K * B
  let E := D * ((min r 1 / 2) ^ 4)⁻¹ * (∑' z : Lattice, (‖z‖ ^ 4)⁻¹)
  have hD : 0 < D := by positivity
  have hE : 0 ≤ E := by
    dsimp only [E]
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  refine ⟨D + E, by linarith, ?_⟩
  intro f hf hf₀ hp hdiff hb
  have hd (z : Lattice) : ‖planeCoeff f z‖ ≤ D / (1 + latticeRadius z) ^ 4 := by
    rw [planeCoeff_eq_raw, norm_smul, Real.norm_of_nonneg (by positivity)]
    have he := hraw B hB f hf hf₀ (facePeriodic_of_update hp) (orderTwo_smoothOn hdiff)
      (fun j hj p h₀ hp => hb j hj p h₀ (mem_cube.mp hp)) z
    calc
      _ ≤ ((2 * Real.pi) ^ 2)⁻¹ * (K * B / (1 + latticeRadius z) ^ 4) := by gcongr
      _ = _ := by dsimp only [D]; ring
  have hs : Summable (fun z => ‖planeCoeff f z‖) :=
    ((summable_shifted_radius_pow 4 (by decide) one_pos).mul_left D).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun z => by simpa only [one_mul, div_eq_mul_inv] using hd z
  refine ⟨fun z => (hd z).trans ?_, hs, ?_⟩
  · gcongr
    linarith
  · intro t w _ _ hw
    refine (alias_error_bound hr hD.le hf hp hd hs t w hw).trans ?_
    gcongr
    linarith

end SigmaModel.Bg
