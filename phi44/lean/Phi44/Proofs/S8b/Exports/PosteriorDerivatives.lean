module

public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Phi44.Proofs.S8b.Exports.Posterior
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Differentiation of the one-site posterior moments used in paper lines 2656 and 2668. -/

namespace Phi44.Proofs

open Filter MeasureTheory
open scoped ContDiff Topology

private noncomputable def siteExponent (a g u s : ℝ) : ℝ :=
  64 * u * s - a * s ^ 2 - g / 4 * s ^ 4

private noncomputable def rawSiteMoment (a g : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  ∫ s : ℝ, s ^ k * Real.exp (siteExponent a g u s)

private theorem siteExponent_bound {a g u U : ℝ} (ha : 2 ≤ a) (hg : 0 ≤ g)
    (hu : |u| ≤ U) (s : ℝ) :
    siteExponent a g u s ≤ (32 * U) ^ 2 - s ^ 2 := by
  have hlin : 64 * u * s ≤ 64 * U * |s| := by
    calc
      _ ≤ |64 * u * s| := le_abs_self _
      _ = 64 * |u| * |s| := by rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 64)]
      _ ≤ _ := by gcongr
  unfold siteExponent
  nlinarith only [hlin, sq_nonneg (|s| - 32 * U), sq_abs s,
    mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg s), mul_nonneg hg (pow_nonneg (sq_nonneg s) 2)]

private theorem siteGaussian_integrable (k : ℕ) :
    Integrable (fun s : ℝ => s ^ k * Real.exp (-s ^ 2)) := by
  simpa only [Real.rpow_natCast, neg_one_mul] using
    integrable_rpow_mul_exp_neg_mul_sq (b := 1) (s := (k : ℝ)) (by norm_num)
      (by linarith only [Nat.cast_nonneg (α := ℝ) k])

private theorem rawSite_integrable {a g : ℝ} (ha : 2 ≤ a) (hg : 0 ≤ g) (k : ℕ) (u : ℝ) :
    Integrable (fun s : ℝ => s ^ k * Real.exp (siteExponent a g u s)) := by
  apply ((siteGaussian_integrable k).norm.const_mul (Real.exp ((32 * |u|) ^ 2))).mono'
    (by unfold siteExponent; fun_prop)
  filter_upwards [] with s
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.norm_of_nonneg (Real.exp_nonneg _), mul_left_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simpa only [sub_eq_add_neg] using siteExponent_bound ha hg le_rfl s))
    (norm_nonneg _)

private theorem rawSite_hasDerivAt {a g : ℝ} (ha : 2 ≤ a) (hg : 0 ≤ g) (k : ℕ) (u : ℝ) :
    HasDerivAt (rawSiteMoment a g k) (64 * rawSiteMoment a g (k + 1) u) u := by
  let F (v s : ℝ) := s ^ k * Real.exp (siteExponent a g v s)
  let F' (v s : ℝ) := 64 * (s ^ (k + 1) * Real.exp (siteExponent a g v s))
  let U := |u| + 1
  let B (s : ℝ) := (64 * Real.exp ((32 * U) ^ 2)) * ‖s ^ (k + 1) * Real.exp (-s ^ 2)‖
  have hB : Integrable B := (siteGaussian_integrable (k + 1)).norm.const_mul _
  have hmeas (v : ℝ) : AEStronglyMeasurable (F v) := by unfold F siteExponent; fun_prop
  have hmeas' : AEStronglyMeasurable (F' u) := by unfold F' siteExponent; fun_prop
  have hInt : Integrable (F u) := rawSite_integrable ha hg k u
  have hBound : ∀ s : ℝ, ∀ v ∈ Metric.ball u 1, ‖F' v s‖ ≤ B s := by
    intro s v hv
    have hdist : |v - u| < 1 := by rwa [Metric.mem_ball, Real.dist_eq] at hv
    have hvU : |v| ≤ U := by
      calc
        |v| = |(v - u) + u| := by rw [sub_add_cancel]
        _ ≤ |v - u| + |u| := abs_add_le _ _
        _ ≤ U := by dsimp [U]; linarith only [hdist]
    dsimp only [F', B]
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (64 : ℝ)),
      Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _), mul_assoc,
      mul_left_comm (Real.exp _) ‖s ^ (k + 1)‖, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simpa only [sub_eq_add_neg] using siteExponent_bound ha hg hvU s)) (norm_nonneg _))
      (by norm_num)
  have hd (s v : ℝ) : HasDerivAt (F · s) (F' v s) v := by
    have h := (((hasDerivAt_id v).const_mul 64).mul_const s).sub_const (a * s ^ 2)
      |>.sub_const (g / 4 * s ^ 4)
    have h' := h.exp.const_mul (s ^ k)
    change HasDerivAt (fun x => s ^ k * Real.exp (siteExponent a g x s)) _ v
    convert h' using 1
    · rfl
    change 64 * (s ^ (k + 1) * Real.exp (siteExponent a g v s)) = _
    simp only [siteExponent, id_eq, pow_succ]
    ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds u (by norm_num))
    (Eventually.of_forall hmeas) hInt hmeas' (ae_of_all _ hBound) hB
    (ae_of_all _ fun s v _ => hd s v)).2
  rw [show (∫ s, F' u s) = 64 * rawSiteMoment a g (k + 1) u from integral_const_mul 64 _] at h
  exact h

private theorem rawSite_contDiff {a g : ℝ} (ha : 2 ≤ a) (hg : 0 ≤ g) :
    ∀ k, ContDiff ℝ ∞ (rawSiteMoment a g k) := by
  have hfin : ∀ (n k : ℕ), ContDiff ℝ n (rawSiteMoment a g k) := by
    intro n
    induction n with
    | zero =>
      intro k
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun u =>
        (rawSite_hasDerivAt ha hg k u).continuousAt)
    | succ n ih =>
      intro k
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      have hder : deriv (rawSiteMoment a g k) = fun v => 64 * rawSiteMoment a g (k + 1) v :=
        funext fun u => (rawSite_hasDerivAt ha hg k u).deriv
      rw [hder]
      exact ⟨fun u => (rawSite_hasDerivAt ha hg k u).differentiableAt, by simp,
        contDiff_const.mul (ih (k + 1))⟩
  intro k
  exact contDiff_infty.mpr fun n => hfin n k

private theorem rawSite_zero_pos {a g : ℝ} (ha : 2 ≤ a) (hg : 0 ≤ g) (u : ℝ) :
    0 < rawSiteMoment a g 0 u := by
  have hi : Integrable (fun s => Real.exp (siteExponent a g u s)) := by
    simpa only [pow_zero, one_mul] using rawSite_integrable ha hg 0 u
  simpa only [rawSiteMoment, pow_zero, one_mul] using
    integral_pos_of_integrable_nonneg_nonzero
      (f := fun s => Real.exp (siteExponent a g u s)) (x := (0 : ℝ))
      (by unfold siteExponent; fun_prop) hi (fun _ => (Real.exp_pos _).le) (Real.exp_pos _).ne'

private theorem siteMoment_eq_ratio {mass g : ℝ} (k : ℕ) (u : ℝ) :
    (∫ s : ℝ, s ^ k ∂singleSiteFirstPosterior mass g u) =
      rawSiteMoment (32 + mass / 2) g k u / rawSiteMoment (32 + mass / 2) g 0 u := by
  let a := 32 + mass / 2
  have he (s : ℝ) : -32 * (s - u) ^ 2 - mass / 2 * s ^ 2 - g / 4 * s ^ 4 =
      siteExponent a g u s + (-32 * u ^ 2) := by
    dsimp only [a, siteExponent]
    ring
  have hZ : (∫ s : ℝ, Real.exp (siteExponent a g u s + (-32 * u ^ 2))) =
      Real.exp (-32 * u ^ 2) * rawSiteMoment a g 0 u := by
    simp only [Real.exp_add, rawSiteMoment, pow_zero, one_mul]
    simp_rw [mul_comm _ (Real.exp (-32 * u ^ 2))]
    exact integral_const_mul _ _
  unfold singleSiteFirstPosterior
  simp_rw [he]
  rw [integral_tilted, hZ]
  simp only [Real.exp_add, mul_comm (Real.exp (siteExponent a g u _)) (Real.exp (-32 * u ^ 2)),
    mul_div_mul_left _ _ (Real.exp_pos (-32 * u ^ 2)).ne', smul_eq_mul]
  change (∫ s : ℝ, Real.exp (siteExponent a g u s) / rawSiteMoment a g 0 u * s ^ k) =
    rawSiteMoment a g k u / rawSiteMoment a g 0 u
  calc
    _ = ∫ s : ℝ, (s ^ k * Real.exp (siteExponent a g u s)) / rawSiteMoment a g 0 u :=
      integral_congr_ae (ae_of_all _ fun s => by ring)
    _ = _ := integral_div _ _

/-- Every one-site posterior moment is a smooth function of the observation. -/
public theorem exports_site_posterior_moment_contDiff {mass g : ℝ} (hmass : -60 ≤ mass)
    (hg : 0 ≤ g) (k : ℕ) :
    ContDiff ℝ ∞ (fun u => ∫ s : ℝ, s ^ k ∂singleSiteFirstPosterior mass g u) := by
  have ha : 2 ≤ 32 + mass / 2 := by linarith only [hmass]
  simp_rw [siteMoment_eq_ratio]
  exact (rawSite_contDiff ha hg k).div (rawSite_contDiff ha hg 0)
    (fun u => (rawSite_zero_pos ha hg u).ne')

/-- Differentiating a moment of the one-site posterior inserts the centered spin. -/
public theorem exports_site_posterior_moment_hasDerivAt {mass g : ℝ} (hmass : -60 ≤ mass)
    (hg : 0 ≤ g) (k : ℕ) (u : ℝ) :
    HasDerivAt (fun v => ∫ s : ℝ, s ^ k ∂singleSiteFirstPosterior mass g v)
      (64 * ((∫ s : ℝ, s ^ (k + 1) ∂singleSiteFirstPosterior mass g u) -
        (∫ s : ℝ, s ^ k ∂singleSiteFirstPosterior mass g u) *
          (∫ s : ℝ, s ^ 1 ∂singleSiteFirstPosterior mass g u))) u := by
  have ha : 2 ≤ 32 + mass / 2 := by linarith only [hmass]
  let a := 32 + mass / 2
  have hz : rawSiteMoment a g 0 u ≠ 0 := (rawSite_zero_pos ha hg u).ne'
  simp_rw [siteMoment_eq_ratio]
  have ha' : 2 ≤ a := ha
  have h := (rawSite_hasDerivAt ha' hg k u).div (rawSite_hasDerivAt ha' hg 0 u) hz
  convert h using 1
  change 64 * (rawSiteMoment a g (k + 1) u / rawSiteMoment a g 0 u -
      rawSiteMoment a g k u / rawSiteMoment a g 0 u *
      (rawSiteMoment a g 1 u / rawSiteMoment a g 0 u)) = _
  field_simp [hz]

private theorem rawSite_ibp {a g : ℝ} (ha : 2 ≤ a) (hg : 0 ≤ g) (k : ℕ) (u : ℝ) :
    (2 * a) * rawSiteMoment a g (k + 2) u + g * rawSiteMoment a g (k + 4) u =
      (k + 1 : ℝ) * rawSiteMoment a g k u + 64 * u * rawSiteMoment a g (k + 1) u := by
  let ρ (s : ℝ) := Real.exp (siteExponent a g u s)
  let D (s : ℝ) := (k + 1 : ℝ) * (s ^ k * ρ s) + (64 * u) * (s ^ (k + 1) * ρ s) -
    (2 * a) * (s ^ (k + 2) * ρ s) - g * (s ^ (k + 4) * ρ s)
  have hi (n : ℕ) : Integrable (fun s => s ^ n * ρ s) := rawSite_integrable ha hg n u
  have hD (s : ℝ) : HasDerivAt (fun x => x ^ (k + 1) * ρ x) (D s) s := by
    have hx := hasDerivAt_id' s
    have hρ : HasDerivAt ρ ((64 * u - 2 * a * s - g * s ^ 3) * ρ s) s := by
      have h := (((hx.const_mul (64 * u)).sub ((hx.pow 2).const_mul a)).sub
        ((hx.pow 4).const_mul (g / 4))).exp
      convert h using 1
      · rfl
      dsimp [ρ, siteExponent]
      ring
    have hp : HasDerivAt (fun x : ℝ => x ^ (k + 1)) ((k + 1 : ℝ) * s ^ k) s := by
      change HasDerivAt ((fun x : ℝ => x) ^ (k + 1)) ((k + 1 : ℝ) * s ^ k) s
      simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one] using hx.pow (k + 1)
    have h := hp.mul hρ
    convert h using 1
    simp only [D, pow_add s k]
    ring
  have hInt : Integrable D :=
    ((((hi k).const_mul _).add ((hi (k + 1)).const_mul _)).sub
      ((hi (k + 2)).const_mul _)).sub ((hi (k + 4)).const_mul _)
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hD hInt (hi (k + 1))
  dsimp only [D] at h
  rw [integral_sub, integral_sub, integral_add] at h
  · simp only [integral_const_mul] at h
    change (k + 1 : ℝ) * rawSiteMoment a g k u + 64 * u * rawSiteMoment a g (k + 1) u -
      2 * a * rawSiteMoment a g (k + 2) u - g * rawSiteMoment a g (k + 4) u = 0 at h
    linarith only [h]
  · exact (hi k).const_mul _
  · exact (hi (k + 1)).const_mul _
  · exact ((hi k).const_mul _).add ((hi (k + 1)).const_mul _)
  · exact (hi (k + 2)).const_mul _
  · exact (((hi k).const_mul _).add ((hi (k + 1)).const_mul _)).sub ((hi (k + 2)).const_mul _)
  · exact (hi (k + 4)).const_mul _

private theorem rawSite_even_nonneg (a g u : ℝ) {k : ℕ} (hk : Even k) :
    0 ≤ rawSiteMoment a g k u :=
  integral_nonneg fun _ => mul_nonneg (hk.pow_nonneg _) (Real.exp_nonneg _)

private theorem rawSite_even_step {a g : ℝ} (ha : 2 ≤ a) (hg : 0 ≤ g) {k : ℕ}
    (hk : Even k) (u : ℝ) :
    rawSiteMoment a g (k + 2) u ≤ ((k + 1 : ℝ) + (32 * u) ^ 2) * rawSiteMoment a g k u := by
  let ρ (s : ℝ) := Real.exp (siteExponent a g u s)
  have hi (n : ℕ) : Integrable (fun s => s ^ n * ρ s) := rawSite_integrable ha hg n u
  have hI := integral_mono ((hi (k + 1)).const_mul (64 * u))
    ((hi (k + 2)).add ((hi k).const_mul ((32 * u) ^ 2))) (fun s => by
      change 64 * u * (s ^ (k + 1) * ρ s) ≤ s ^ (k + 2) * ρ s + (32 * u) ^ 2 * (s ^ k * ρ s)
      rw [pow_succ, show s ^ (k + 2) = s ^ k * s ^ 2 from pow_add _ _ _]
      have hρ : 0 ≤ ρ s := Real.exp_nonneg _
      nlinarith only [mul_nonneg (mul_nonneg (hk.pow_nonneg s) hρ) (sq_nonneg (s - 32 * u))])
  rw [integral_const_mul, integral_add' (hi (k + 2)) ((hi k).const_mul _),
    integral_const_mul] at hI
  change 64 * u * rawSiteMoment a g (k + 1) u ≤
    rawSiteMoment a g (k + 2) u + (32 * u) ^ 2 * rawSiteMoment a g k u at hI
  have hpos₂ := rawSite_even_nonneg a g u (hk.add (by decide : Even 2))
  have hpos₄ := rawSite_even_nonneg a g u (hk.add (by decide : Even 4))
  have hinteg := rawSite_ibp ha hg k u
  nlinarith only [hI, hinteg, mul_nonneg hg hpos₄, mul_nonneg (show 0 ≤ a - 1 by linarith only [ha]) hpos₂]

private noncomputable def siteMoment (mass g : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  ∫ s : ℝ, s ^ k ∂singleSiteFirstPosterior mass g u

private theorem abs_siteMoment_le {mass g : ℝ} (hmass : -60 ≤ mass) (hg : 0 ≤ g)
    {k : ℕ} (hk : k ≤ 6) (u : ℝ) :
    |siteMoment mass g k u| ≤ 2 * (1029 * (1 + |u|) ^ 2) ^ 3 := by
  let a := 32 + mass / 2
  let B := 1029 * (1 + |u|) ^ 2
  have ha : 2 ≤ a := by dsimp [a]; linarith only [hmass]
  have hB : 1 ≤ B := by dsimp only [B]; nlinarith only [abs_nonneg u, sq_nonneg |u|]
  have hcoef {n : ℕ} (hn : n ≤ 4) : (n + 1 : ℝ) + (32 * u) ^ 2 ≤ B := by
    have hn' : (n : ℝ) ≤ 4 := by exact_mod_cast hn
    dsimp only [B]
    nlinarith only [hn', abs_nonneg u, sq_abs u, sq_nonneg u]
  have hstep {n : ℕ} (hn : n ≤ 4) (he : Even n) :
      rawSiteMoment a g (n + 2) u ≤ B * rawSiteMoment a g n u :=
    (rawSite_even_step ha hg he u).trans
      (mul_le_mul_of_nonneg_right (hcoef hn) (rawSite_even_nonneg a g u he))
  have h₂ : rawSiteMoment a g 2 u ≤ B * rawSiteMoment a g 0 u := hstep (by decide : 0 ≤ 4) (by decide)
  have h₄ : rawSiteMoment a g 4 u ≤ B * rawSiteMoment a g 2 u := hstep (by decide : 2 ≤ 4) (by decide)
  have h₆ : rawSiteMoment a g 6 u ≤ B * rawSiteMoment a g 4 u := hstep (by decide : 4 ≤ 4) (by decide)
  have hbound : rawSiteMoment a g 6 u ≤ B ^ 3 * rawSiteMoment a g 0 u := by
    calc
      _ ≤ B * (B * (B * rawSiteMoment a g 0 u)) :=
        h₆.trans (mul_le_mul_of_nonneg_left
          (h₄.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))) (by positivity))
      _ = _ := by ring
  let ρ (s : ℝ) := Real.exp (siteExponent a g u s)
  have hi (n : ℕ) : Integrable (fun s => s ^ n * ρ s) := rawSite_integrable ha hg n u
  have hp (s : ℝ) : |s ^ k * ρ s| ≤ s ^ 0 * ρ s + s ^ 6 * ρ s := by
    rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _), ← add_mul, abs_pow, pow_zero]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    have hs6 : 0 ≤ s ^ (6 : ℕ) := (by decide : Even 6).pow_nonneg s
    by_cases hs : |s| ≤ 1
    · exact (pow_le_one₀ (abs_nonneg _) hs).trans (by linarith only [hs6])
    · have h : |s| ^ k ≤ |s| ^ 6 := pow_le_pow_right₀ (le_of_not_ge hs) hk
      rw [← abs_pow s 6, abs_of_nonneg hs6] at h
      exact h.trans (by linarith)
  have hraw : |rawSiteMoment a g k u| ≤ rawSiteMoment a g 0 u + rawSiteMoment a g 6 u := by
    calc
      _ ≤ ∫ s, |s ^ k * ρ s| := by
        simpa only [rawSiteMoment, Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun s : ℝ => s ^ k * ρ s)
      _ ≤ ∫ s, s ^ 0 * ρ s + s ^ 6 * ρ s := integral_mono (hi k).abs ((hi 0).add (hi 6)) hp
      _ = _ := integral_add (hi 0) (hi 6)
  have hZ := rawSite_zero_pos ha hg u
  unfold siteMoment
  rw [siteMoment_eq_ratio, abs_div, abs_of_pos hZ]
  apply (div_le_iff₀ hZ).mpr
  change _ ≤ 2 * B ^ 3 * rawSiteMoment a g 0 u
  have hB3 : 1 ≤ B ^ 3 := one_le_pow₀ hB
  nlinarith only [hraw, hbound, mul_nonneg (sub_nonneg.mpr hB3) hZ.le]

private theorem siteMoment_third_eq {mass g : ℝ} (hmass : -60 ≤ mass) (hg : 0 ≤ g) :
    let M := siteMoment mass g
    iteratedDeriv 3 (M 3) = fun u => 64 ^ 3 *
      (M 6 u - 3 * M 5 u * M 1 u - 3 * M 4 u * M 2 u + 6 * M 4 u * M 1 u ^ 2 -
        M 3 u ^ 2 + 6 * M 3 u * M 1 u * M 2 u - 6 * M 3 u * M 1 u ^ 3) := by
  intro M
  have hd (k : ℕ) (u : ℝ) : HasDerivAt (M k) (64 * (M (k + 1) u - M k u * M 1 u)) u :=
    exports_site_posterior_moment_hasDerivAt hmass hg k u
  have h₁ : iteratedDeriv 1 (M 3) = fun u => 64 * (M 4 u - M 3 u * M 1 u) := by
    rw [iteratedDeriv_one]
    exact funext fun u => (hd 3 u).deriv
  have h₂ : iteratedDeriv 2 (M 3) = fun u => 64 ^ 2 *
      (M 5 u - 2 * M 4 u * M 1 u - M 3 u * M 2 u + 2 * M 3 u * M 1 u ^ 2) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, h₁]
    funext u
    have h := ((hd 4 u).sub ((hd 3 u).mul (hd 1 u))).const_mul (64 : ℝ)
    calc
      _ = _ := h.deriv
      _ = _ := by ring
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, h₂]
  funext u
  have h₅ := hd 5 u
  have h₄₁ := (((hd 4 u).const_mul (2 : ℝ)).mul (hd 1 u))
  have h₃₂ := (hd 3 u).mul (hd 2 u)
  have h₃₁₁ := ((hd 3 u).const_mul (2 : ℝ)).mul ((hd 1 u).pow 2)
  have h := (((h₅.sub h₄₁).sub h₃₂).add h₃₁₁).const_mul ((64 : ℝ) ^ 2)
  calc
    _ = _ := h.deriv
    _ = _ := by simp only [Pi.pow_apply]; ring

private theorem abs_third_polynomial_le {R a b c d e f : ℝ}
    (hR : 1 ≤ R) (ha : |a| ≤ R) (hb : |b| ≤ R) (hc : |c| ≤ R)
    (hd : |d| ≤ R) (he : |e| ≤ R) (hf : |f| ≤ R) :
    |f - 3 * e * a - 3 * d * b + 6 * d * a ^ 2 - c ^ 2 +
      6 * c * a * b - 6 * c * a ^ 3| ≤ 26 * R ^ 4 := by
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have h₁ : R ≤ R ^ 4 := by simpa only [pow_one] using pow_le_pow_right₀ hR (by decide : 1 ≤ 4)
  have h₂ : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR (by decide)
  have h₃ : R ^ 3 ≤ R ^ 4 := pow_le_pow_right₀ hR (by decide)
  have hₑₐ : |3 * e * a| ≤ 3 * R ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (mul_le_mul he ha (abs_nonneg _) hR₀).trans (by simpa only [pow_two] using h₂)
  have hdb : |3 * d * b| ≤ 3 * R ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (mul_le_mul hd hb (abs_nonneg _) hR₀).trans (by simpa only [pow_two] using h₂)
  have hda : |6 * d * a ^ 2| ≤ 6 * R ^ 4 := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (mul_le_mul hd (pow_le_pow_left₀ (abs_nonneg _) ha 2) (sq_nonneg _) hR₀).trans
      (by simpa only [show R * R ^ 2 = R ^ 3 by ring] using h₃)
  have hc₂ : |c ^ 2| ≤ R ^ 4 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hc 2).trans h₂
  have hcab : |6 * c * a * b| ≤ 6 * R ^ 4 := by
    simp only [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (6 : ℝ))]
    calc
      _ ≤ 6 * R * R * R := by gcongr
      _ = 6 * R ^ 3 := by ring
      _ ≤ _ := by gcongr
  have hca : |6 * c * a ^ 3| ≤ 6 * R ^ 4 := by
    simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : 0 ≤ (6 : ℝ))]
    calc
      _ ≤ 6 * R * R ^ 3 := by gcongr
      _ = _ := by ring
  let t₁ := f - 3 * e * a
  let t₂ := t₁ - 3 * d * b
  let t₃ := t₂ + 6 * d * a ^ 2
  let t₄ := t₃ - c ^ 2
  let t₅ := t₄ + 6 * c * a * b
  change |t₅ - 6 * c * a ^ 3| ≤ _
  have h₄₁ : |t₁| ≤ |f| + |3 * e * a| := abs_sub _ _
  have h₄₂ : |t₂| ≤ |t₁| + |3 * d * b| := abs_sub _ _
  have h₄₃ : |t₃| ≤ |t₂| + |6 * d * a ^ 2| := abs_add_le _ _
  have h₄₄ : |t₄| ≤ |t₃| + |c ^ 2| := abs_sub _ _
  have h₄₅ : |t₅| ≤ |t₄| + |6 * c * a * b| := abs_add_le _ _
  exact (abs_sub _ _).trans (by linarith only
    [h₄₁, h₄₂, h₄₃, h₄₄, h₄₅, hf.trans h₁, hₑₐ, hdb, hda, hc₂, hcab, hca])

/-- The uniform third-derivative estimate for the cubic moment at paper line
2656, which is also needed to use the mean identity at line 2668. -/
public theorem exports_site_posterior_cubic_third_bound :
    ∃ C > (0 : ℝ), ∀ mass ≥ -60, ∀ g ≥ (0 : ℝ), ∀ u : ℝ,
      |iteratedDeriv 3 (fun v => ∫ s : ℝ, s ^ 3 ∂singleSiteFirstPosterior mass g v) u| ≤
        C * Real.exp |u| := by
  let C : ℝ := 64 ^ 3 * 26 * (2 * 1029 ^ 3) ^ 4 * 24 ^ 24
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro mass hm g hg u
  let R := 2 * (1029 * (1 + |u|) ^ 2) ^ 3
  have hR : 1 ≤ R := by
    have h : 1 ≤ 1029 * (1 + |u|) ^ 2 := by nlinarith only [abs_nonneg u, sq_nonneg |u|]
    dsimp only [R]
    linarith only [one_le_pow₀ (n := 3) h]
  have h (k : ℕ) (hk : k ≤ 6) : |siteMoment mass g k u| ≤ R := abs_siteMoment_le hm hg hk u
  change |iteratedDeriv 3 (siteMoment mass g 3) u| ≤ _
  rw [siteMoment_third_eq hm hg, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (64 : ℝ) ^ 3)]
  have he : 1 + |u| ≤ 24 * Real.exp (|u| / 24) := by
    linarith only [Real.add_one_le_exp (|u| / 24)]
  have he₄ : (1 + |u|) ^ 24 ≤ 24 ^ 24 * Real.exp |u| := by
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |u|) he 24
    rw [mul_pow, ← Real.exp_nat_mul] at hpow
    convert hpow using 3
    ring
  calc
    _ ≤ 64 ^ 3 * (26 * R ^ 4) := mul_le_mul_of_nonneg_left
      (abs_third_polynomial_le hR (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide))
        (h 4 (by decide)) (h 5 (by decide)) (h 6 (by decide))) (by norm_num)
    _ = 64 ^ 3 * 26 * (2 * 1029 ^ 3) ^ 4 * (1 + |u|) ^ 24 := by dsimp only [R]; ring
    _ ≤ _ := by
      dsimp only [C]
      rw [mul_assoc (64 ^ 3 * 26 * (2 * 1029 ^ 3) ^ 4)]
      exact mul_le_mul_of_nonneg_left he₄ (by positivity)

private theorem rawSite_neg (a g : ℝ) (k : ℕ) (u : ℝ) :
    rawSiteMoment a g k (-u) = (-1 : ℝ) ^ k * rawSiteMoment a g k u := by
  let F (s : ℝ) := s ^ k * Real.exp (siteExponent a g (-u) s)
  have hc := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding F
  change (∫ s : ℝ, F (-s)) = rawSiteMoment a g k (-u) at hc
  rw [← hc]
  have hw (s : ℝ) : siteExponent a g (-u) (-s) = siteExponent a g u s := by
    unfold siteExponent
    ring
  calc
    _ = ∫ s : ℝ, (-1 : ℝ) ^ k * (s ^ k * Real.exp (siteExponent a g u s)) :=
      integral_congr_ae (ae_of_all _ fun s => by dsimp only [F]; rw [hw, neg_pow s k, mul_assoc])
    _ = _ := integral_const_mul _ _

/-- At odd orders the site posterior moments are odd in the observation. -/
public theorem exports_site_posterior_odd_moment (mass g : ℝ) {k : ℕ} (hk : Odd k) :
    Function.Odd (fun u => ∫ s : ℝ, s ^ k ∂singleSiteFirstPosterior mass g u) := by
  intro u
  change siteMoment mass g k (-u) = -siteMoment mass g k u
  unfold siteMoment
  have hn : (-1 : ℝ) ^ k = -1 := by simpa only [one_pow] using hk.neg_pow (1 : ℝ)
  simp only [siteMoment_eq_ratio, rawSite_neg, hn, pow_zero, one_mul, neg_one_mul, neg_div]

/-- The factor of the coupling in the derivative estimate at paper line 2668
comes from the exact integration-by-parts identity for the site posterior mean. -/
public theorem exports_site_posterior_mean_third_bound :
    ∃ C > (0 : ℝ), ∀ mass ≥ -60, ∀ g > (0 : ℝ), ∀ u : ℝ,
      |iteratedDeriv 3 (fun v => ∫ s : ℝ, s ∂singleSiteFirstPosterior mass g v) u| ≤
        C * g * Real.exp |u| := by
  obtain ⟨C, hC, hthird⟩ := exports_site_posterior_cubic_third_bound
  refine ⟨C, hC, ?_⟩
  intro mass hm g hg u
  let a := 64 + mass
  let F (v : ℝ) := ∫ s : ℝ, s ^ 3 ∂singleSiteFirstPosterior mass g v
  have ha : 1 ≤ a := by dsimp only [a]; linarith only [hm]
  have hlin : (fun v => ∫ s : ℝ, s ∂singleSiteFirstPosterior mass g v) =
      (fun v => (64 / a) * v) - (fun v => (g / a) * F v) := by
    funext v
    rw [exports_site_posterior_mean hg (by linarith only [hm])]
    change 64 * v / a - g / a * F v = 64 / a * v - g / a * F v
    ring
  have hF : ContDiff ℝ 3 F := (exports_site_posterior_moment_contDiff hm hg.le 3).of_le (by simp)
  have hL : ContDiff ℝ 3 (fun v : ℝ => (64 / a) * v) := contDiff_const.mul contDiff_id
  rw [hlin, iteratedDeriv_sub hL.contDiffAt (contDiff_const.mul hF).contDiffAt]
  have hL₀ : iteratedDeriv 3 (fun v : ℝ => (64 / a) * v) u = 0 := by
    change iteratedDeriv 3 (fun v : ℝ => (64 / a) * id v) u = 0
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_id]
    norm_num
  rw [hL₀, iteratedDeriv_const_mul_field, zero_sub, abs_neg, abs_mul,
    abs_of_nonneg (div_nonneg hg.le (zero_le_one.trans ha))]
  have hga : g / a ≤ g := (div_le_iff₀ (zero_lt_one.trans_le ha)).mpr
    (le_mul_of_one_le_right hg.le ha)
  calc
    _ ≤ g * (C * Real.exp |u|) := mul_le_mul hga (hthird mass hm g hg.le u) (abs_nonneg _) hg.le
    _ = _ := by ring

end Phi44.Proofs
