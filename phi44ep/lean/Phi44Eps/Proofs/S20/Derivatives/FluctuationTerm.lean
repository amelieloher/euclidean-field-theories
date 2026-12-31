module

public import Phi44Eps.Statements.S20.ChainStatements
public import Phi44Eps.Statements.S20.DerivativeStatements
import Phi44Eps.Proofs.S20.Derivatives.PathMean
import Phi44Eps.Proofs.S20.Derivatives.SquareTerm
import Phi44Eps.Proofs.S20.Derivatives.Smooth
import Phi44Eps.Proofs.S20.Free.Pathwise
import Phi44Eps.Proofs.S20.Identity.Back
import Phi44Eps.Proofs.S20.Identity.Decomp
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Response.Moments
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Size

/-!
# The means of `|ℛ|²` and `|𝒴|²`

Paper `paper/phi44eps.tex`, e.lower.MR, line 9276.

* `termR_bound`: given `h_0` the function `ℛ(y)` is `∑ₓ a(x) (ψ(x) - ψ̄(x))` with `a = ∂_y w̄`. By Lemma 20.13 (the hypothesis `hfl`) and Jensen's inequality the mean of its square is at most `D ε² r_0^α ∑ₓ a(x)² ρ_0(x)^{20}`. The sum over `y` and the
  mean over `h_0` give the bound.
* `termY_bound`: the mean of the bound of `SquareTerm`, with Tonelli's theorem for the integral over the levels.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.CoarseDeriv

open LowerIdentity

variable {B : LowerBlock} (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (hg : IsFerroParam B.g (-B.lam))

private theorem sqNorm_nonneg (v : B.Fld) : 0 ≤ sqNorm v := sum_nonneg fun _ _ => sq_nonneg _

/-- Tonelli's theorem for the integral over the levels. -/
private theorem lintegral_levels_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {S : ℝ → Ω → ℝ} (hS : Measurable (Function.uncurry S)) (h0 : ∀ t ω, 0 ≤ S t ω) {l C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h : ∀ t ∈ Set.Icc 0 l, Integrable (S t) P ∧ ∫ ω, S t ω ∂P ≤ C) : ∫⁻ ω, (ENNReal.ofReal D * ∫⁻ t in Set.Ioc 0 l, ENNReal.ofReal (S t ω)) ∂P ≤ ENNReal.ofReal (D * (l * C)) := by
  have h1 : Measurable (Function.uncurry fun (ω : Ω) (t : ℝ) => ENNReal.ofReal (S t ω)) := (hS.comp measurable_swap).ennreal_ofReal
  calc _ = ENNReal.ofReal D * ∫⁻ t in Set.Ioc 0 l, (∫⁻ ω, ENNReal.ofReal (S t ω) ∂P) := by
        rw [lintegral_const_mul _ h1.lintegral_prod_right, lintegral_lintegral_swap h1.aemeasurable]
    _ ≤ ENNReal.ofReal D * ∫⁻ _ in Set.Ioc 0 l, ENNReal.ofReal C := by
        refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun t ht => ?_) _
        obtain ⟨h2, h3⟩ := h t (Set.Ioc_subset_Icc_self ht)
        rw [← ofReal_integral_eq_lintegral_ofReal h2 (.of_forall (h0 t))]
        exact ENNReal.ofReal_le_ofReal h3
    _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul hD, mul_comm C]

private theorem continuous_eval_at (v : C(unitInterval, TorusSite B.N → ℝ)) : Continuous fun s => evalAt B s v :=
  (v.continuous.comp (continuous_lev B)).congr fun s => (evalAt_apply (B := B) s v).symm

include hε hε1 hr

/-! ### Measurability -/

private theorem measurable_psi {Z : Type} [MeasurableSpace Z] {p : ℝ → Z → B.Fld} (hp : Measurable (Function.uncurry p)) (x : TorusSite B.N) : Measurable fun z => B.psi (fun s => p s z) x := by
  have h1 : Measurable (Function.uncurry fun (z : Z) (t : ℝ) => B.σ t * B.u t (p t z) x ^ 3) :=
    ((continuous_sigma hε hr).measurable.comp measurable_snd).mul (((continuous_u hε hε1 hr x).measurable.comp (measurable_snd.prodMk (hp.comp measurable_swap))).pow_const 3)
  simp only [LowerBlock.psi, intervalIntegral.integral_of_le (last_nonneg (B := B) hε)]
  exact measurable_const.mul (h1.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Ioc 0 B.last))).measurable

private theorem measurable_gradPsi {Z : Type} [MeasurableSpace Z] {p : ℝ → Z → B.Fld} (hp : Measurable (Function.uncurry p)) (x y : TorusSite B.N) : Measurable fun z => B.gradPsi (fun s => p s z) x y := by
  have h1 : Measurable (Function.uncurry fun (z : Z) (t : ℝ) => B.σ t * B.u t (p t z) x ^ 2 * B.kKer t (x - y)) :=
    (((continuous_sigma hε hr).measurable.comp measurable_snd).mul (((continuous_u hε hε1 hr x).measurable.comp (measurable_snd.prodMk (hp.comp measurable_swap))).pow_const 2)).mul
      ((continuous_kKer hε hε1 hr _).measurable.comp measurable_snd)
  simp only [LowerBlock.gradPsi, intervalIntegral.integral_of_le (last_nonneg (B := B) hε)]
  exact (h1.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Ioc 0 B.last))).measurable.neg

omit hε hε1 in
private theorem measurable_rho_joint (x : TorusSite B.N) : Measurable (Function.uncurry fun (t : ℝ) (k : B.Fld) => B.ρ t k x) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ) (k : B.Fld) => B.ρ t k x)
    (fun k => continuousOn_univ.1 (LowerFree.continuousOn_rho hr (p := fun _ => k) (I := Set.univ) continuousOn_const x)) fun t => MovingWeights.measurable_rho B t x

omit hε1 hr in
private theorem psi_eq_of {p q : ℝ → B.Fld} (h : ∀ s ∈ Set.Icc 0 B.last, p s = q s) (x : TorusSite B.N) : B.psi p x = B.psi q x := by
  rw [LowerBlock.psi, LowerBlock.psi]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (last_nonneg hε)] at ht
  simp only [h t ht]

omit hε1 hr in
private theorem gradPsi_eq_of {p q : ℝ → B.Fld} (h : ∀ s ∈ Set.Icc 0 B.last, p s = q s) (x y : TorusSite B.N) : B.gradPsi p x y = B.gradPsi q x y := by
  rw [LowerBlock.gradPsi, LowerBlock.gradPsi]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (last_nonneg hε)] at ht
  simp only [h t ht]

include hg

/-! ### The term `ℛ` -/

/-- Given `h_0 = k`. -/
private theorem termR_given {D : ℝ} (hD : 0 ≤ D) {F : B.Fld → ℝ} {k : B.Fld} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : B.IsChainFrom 0 k φ H P)
    (hfl : ∀ a : B.Fld, Integrable (fun ω => (∑ x, a x * (B.psi (B.path H ω) x - B.psiBar k x)) ^ 4) P ∧
      (∫ ω, (∑ x, a x * (B.psi (B.path H ω) x - B.psiBar k x)) ^ 4 ∂P) ^ (1 / 2 : ℝ) ≤ D * B.ε ^ 2 * B.r₀ ^ B.α * ∑ x, a x ^ 2 * B.ρ 0 k x ^ 20) :
    ∫⁻ ω, ENNReal.ofReal (sqNorm (B.termR F (B.path H ω))) ∂P ≤
      ENNReal.ofReal (D * B.ε ^ 2 * B.r₀ ^ B.α * ∑ y, ∑ x, B.grad 0 (fun k' => B.wbar F k' x) k y ^ 2 * B.ρ 0 k x ^ 20) := by
  have hP : IsProbabilityMeasure P := hch.isProbabilityMeasure
  let X : TorusSite B.N → Ω → ℝ := fun y ω => ∑ x, B.grad 0 (fun k' => B.wbar F k' x) k y * (B.psi (B.path H ω) x - B.psiBar k x)
  have h1 (y : TorusSite B.N) : Integrable (fun ω => X y ω ^ 2) P ∧ ∫ ω, X y ω ^ 2 ∂P ≤ D * B.ε ^ 2 * B.r₀ ^ B.α * ∑ x, B.grad 0 (fun k' => B.wbar F k' x) k y ^ 2 * B.ρ 0 k x ^ 20 := by
    obtain ⟨h2, h3⟩ := hfl fun x => B.grad 0 (fun k' => B.wbar F k' x) k y
    have e (ω : Ω) : (X y ω ^ 2) ^ 2 = X y ω ^ 4 := by ring
    have h4 : 0 ≤ ∫ ω, X y ω ^ 4 ∂P := integral_nonneg fun ω => (by decide : Even 4).pow_nonneg _
    refine ResponseSquare.mean_le_of_sq (fun ω => sq_nonneg _) (by have := Real.rpow_nonneg hr.le B.α; exact mul_nonneg (by positivity) (sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) ((by decide : Even 20).pow_nonneg _))) ?_ ?_
    · simp only [e]
      exact h2
    · simp only [e]
      have h5 := pow_le_pow_left₀ (Real.rpow_nonneg h4 _) h3 2
      rwa [← Real.rpow_natCast, ← Real.rpow_mul h4, show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h5
  have e2 : (fun ω => ENNReal.ofReal (sqNorm (B.termR F (B.path H ω)))) =ᵐ[P] fun ω => ENNReal.ofReal (∑ y, X y ω ^ 2) := by
    filter_upwards [ae_path_zero hε hε1 hr hg hch] with ω hω
    refine congrArg ENNReal.ofReal (sum_congr rfl fun y _ => ?_)
    rw [LowerBlock.termR, hω]
    exact congrArg (· ^ 2) (sum_congr rfl fun x _ => mul_comm _ _)
  rw [lintegral_congr_ae e2, ← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun y _ => (h1 y).1) (.of_forall fun ω => sum_nonneg fun y _ => sq_nonneg _),
    integral_finsetSum _ fun y _ => (h1 y).1, mul_sum]
  exact ENNReal.ofReal_le_ofReal (sum_le_sum fun y _ => (h1 y).2)

/-- **The mean of `|ℛ|²`.** -/
theorem termR_bound {D C : ℝ} (hD : 0 ≤ D) {F : B.Fld → ℝ} (hw : ∀ x, ContDiff ℝ 2 fun k => B.wbar F k x)
    (hfl : ∀ (k a : B.Fld) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChainFrom 0 k φ H P →
      Integrable (fun ω => (∑ x, a x * (B.psi (B.path H ω) x - B.psiBar k x)) ^ 4) P ∧
      (∫ ω, (∑ x, a x * (B.psi (B.path H ω) x - B.psiBar k x)) ^ 4 ∂P) ^ (1 / 2 : ℝ) ≤ D * B.ε ^ 2 * B.r₀ ^ B.α * ∑ x, a x ^ 2 * B.ρ 0 k x ^ 20)
    (hi : Integrable (fun k => ∑ x, ∑ y, B.ρ 0 k x ^ 20 * (1 + torusNorm (x - y) / B.r₀) * B.grad 0 (fun k' => B.wbar F k' x) k y ^ 2) (B.obsLaw 0))
    (hC : ∫ k, ∑ x, ∑ y, B.ρ 0 k x ^ 20 * (1 + torusNorm (x - y) / B.r₀) * B.grad 0 (fun k' => B.wbar F k' x) k y ^ 2 ∂B.obsLaw 0 ≤ C)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : B.IsChain φ H P) :
    Integrable (fun ω => sqNorm (B.termR F (B.path H ω))) P ∧ ∫ ω, sqNorm (B.termR F (B.path H ω)) ∂P ≤ D * B.ε ^ 2 * B.r₀ ^ B.α * C := by
  have h0 (k : B.Fld) : 0 ≤ ∑ x, ∑ y, B.ρ 0 k x ^ 20 * (1 + torusNorm (x - y) / B.r₀) * B.grad 0 (fun k' => B.wbar F k' x) k y ^ 2 :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg ((by decide : Even 20).pow_nonneg _) (LowerKernel.wt_pos hr _).le) (sq_nonneg _)
  have hc : 0 ≤ D * B.ε ^ 2 * B.r₀ ^ B.α := by have := Real.rpow_nonneg hr.le B.α; positivity
  have hC0 : 0 ≤ C := (integral_nonneg h0).trans hC
  have hgr (x y : TorusSite B.N) : Measurable fun k => B.grad 0 (fun k' => B.wbar F k' x) k y := by
    have h1 : (fun k => B.grad 0 (fun k' => B.wbar F k' x) k y) = fun k => fderiv ℝ (fun k' => B.wbar F k' x) k (cutColumn B.N B.ε (B.len 0) y) :=
      funext fun k => grad_eq ((hw x).differentiable two_ne_zero) 0 k y
    rw [h1]
    exact (((hw x).continuous_fderiv two_ne_zero).clm_apply continuous_const).measurable
  have hG1 (Z : Type) [MeasurableSpace Z] (p : ℝ → Z → B.Fld) (hp : Measurable (Function.uncurry p)) : Measurable fun z => ENNReal.ofReal (sqNorm (B.termR F fun s => p s z)) := by
    have hp0 : Measurable (p 0) := hp.comp measurable_prodMk_left
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun y _ => Measurable.pow_const (Finset.measurable_sum _ fun x _ => ?_) 2)
    exact ((measurable_psi hε hε1 hr hp x).sub ((contDiff_psiBar hε hε1 hg hr x).continuous.measurable.comp hp0)).mul ((hgr x y).comp hp0)
  have hG2 (p q : ℝ → B.Fld) (h : ∀ s ∈ Set.Icc 0 B.last, p s = q s) : ENNReal.ofReal (sqNorm (B.termR F p)) = ENNReal.ofReal (sqNorm (B.termR F q)) := by
    refine congrArg ENNReal.ofReal (sum_congr rfl fun y _ => congrArg (· ^ 2) (sum_congr rfl fun x _ => ?_))
    rw [psi_eq_of hε h x, h 0 ⟨le_rfl, last_nonneg hε⟩]
  obtain ⟨hm, hle⟩ := lintegral_path_le hε hε1 hr hg (G := fun p => ENNReal.ofReal (sqNorm (B.termR F p))) hG1 hG2
    (fun k Ω _ P φ H hch => termR_given hε hε1 hr hg hD (F := F) hch fun a => hfl k a Ω P φ H hch) hch
  · refine integrable_of_lintegral_le (fun ω => sqNorm_nonneg _) hm (mul_nonneg hc hC0) (hle.trans ?_)
    calc _ ≤ ∫⁻ k, ENNReal.ofReal (D * B.ε ^ 2 * B.r₀ ^ B.α * ∑ x, ∑ y, B.ρ 0 k x ^ 20 * (1 + torusNorm (x - y) / B.r₀) * B.grad 0 (fun k' => B.wbar F k' x) k y ^ 2) ∂B.obsLaw 0 := by
          refine lintegral_mono fun k => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc)
          rw [sum_comm]
          refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ((by decide : Even 20).pow_nonneg _) (LowerKernel.one_le_wt hr _)) (sq_nonneg _)
      _ = ENNReal.ofReal (∫ k, D * B.ε ^ 2 * B.r₀ ^ B.α * ∑ x, ∑ y, B.ρ 0 k x ^ 20 * (1 + torusNorm (x - y) / B.r₀) * B.grad 0 (fun k' => B.wbar F k' x) k y ^ 2 ∂B.obsLaw 0) :=
          (ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (.of_forall fun k => mul_nonneg hc (h0 k))).symm
      _ ≤ _ := by
          rw [integral_const_mul]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hC hc)

/-! ### The term `𝒴` -/

/-- A jointly measurable version of the path, continuous in the scale. -/
private theorem exists_version {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : B.IsChain φ H P) :
    ∃ q : ℝ → Ω → B.Fld, Measurable (Function.uncurry q) ∧ (∀ ω, Continuous fun s => q s ω) ∧ ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc 0 B.last, q s ω = B.path H ω s := by
  obtain ⟨L, V, hd⟩ := exists_pathData hε hε1 hg hr hch
  have hqc (ω : Ω) : Continuous fun s => evalAt B s (L (H (B.len B.last) ω) + V ω) := continuous_eval_at _
  refine ⟨fun t ω => evalAt B t (L (H (B.len B.last) ω) + V ω), ?_, hqc, hd.path.mono fun ω hω s hs => hω s ⟨by linarith [hs.1], hs.2⟩⟩
  refine measurable_uncurry_of_continuous_of_measurable (u := fun t ω => evalAt B t (L (H (B.len B.last) ω) + V ω)) hqc fun t => ?_
  have h1 : (fun ω => evalAt B t (L (H (B.len B.last) ω) + V ω)) = fun ω => evalAt B t (L (H (B.len B.last) ω)) + evalAt B t (V ω) := funext fun ω => map_add _ _ _
  rw [h1]
  exact ((evalAt B t).continuous.measurable.comp (L.continuous.measurable.comp (hd.obs_meas _))).add ((evalAt B t).continuous.measurable.comp hd.noise_meas)

omit hg in
private theorem measurable_termY {F : B.Fld → ℝ} (hw : ∀ x, Measurable fun k => B.wbar F k x) (Z : Type) [MeasurableSpace Z] (p : ℝ → Z → B.Fld) (hp : Measurable (Function.uncurry p)) :
    Measurable fun z => ENNReal.ofReal (sqNorm (B.termY F fun s => p s z)) := by
  have hp0 : Measurable (p 0) := hp.comp measurable_prodMk_left
  exact ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun y _ => Measurable.pow_const (Finset.measurable_sum _ fun x _ => ((hw x).comp hp0).mul (measurable_gradPsi hε hε1 hr hp x y)) 2)

omit hε1 hr hg in
private theorem termY_congr (F : B.Fld → ℝ) (p q : ℝ → B.Fld) (h : ∀ s ∈ Set.Icc 0 B.last, p s = q s) : ENNReal.ofReal (sqNorm (B.termY F p)) = ENNReal.ofReal (sqNorm (B.termY F q)) := by
  refine congrArg ENNReal.ofReal (sum_congr rfl fun y _ => congrArg (· ^ 2) (sum_congr rfl fun x _ => ?_))
  rw [gradPsi_eq_of hε h x, h 0 ⟨le_rfl, last_nonneg hε⟩]

/-- **The mean of `|𝒴|²`.** -/
theorem termY_bound {D C : ℝ} (hD : 0 ≤ D) (hC0 : 0 ≤ C) {F : B.Fld → ℝ} (hw : ∀ x, Measurable fun k => B.wbar F k x)
    (hY : ∀ p : ℝ → B.Fld, ContinuousOn p (Set.Icc 0 B.last) → sqNorm (B.termY F p) ≤ D * ∫ t in Set.Ioc 0 B.last, ∑ x, B.wbar F (p 0) x ^ 2 * B.ρ t (p t) x ^ 4)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : B.IsChain φ H P)
    (hS : ∀ t ∈ Set.Icc 0 B.last, Integrable (fun ω => ∑ x, B.wbar F (B.path H ω 0) x ^ 2 * B.ρ t (B.path H ω t) x ^ 4) P ∧ ∫ ω, ∑ x, B.wbar F (B.path H ω 0) x ^ 2 * B.ρ t (B.path H ω t) x ^ 4 ∂P ≤ C) :
    Integrable (fun ω => sqNorm (B.termY F (B.path H ω))) P ∧ ∫ ω, sqNorm (B.termY F (B.path H ω)) ∂P ≤ D * (B.last * C) := by
  have hP : IsProbabilityMeasure P := hch.isProbabilityMeasure
  have hl := last_nonneg (B := B) hε
  have h00 : (0 : ℝ) ∈ Set.Icc 0 B.last := ⟨le_rfl, hl⟩
  obtain ⟨hm, -⟩ := lintegral_path_le hε hε1 hr hg (G := fun p => ENNReal.ofReal (sqNorm (B.termY F p))) (m := fun _ => ⊤) (measurable_termY hε hε1 hr hw) (termY_congr hε F) (fun _ _ _ _ _ _ _ => le_top) hch
  · obtain ⟨q, hq, hqc, hqe⟩ := exists_version hε hε1 hr hg hch
    let S : ℝ → Ω → ℝ := fun t ω => ∑ x, B.wbar F (q 0 ω) x ^ 2 * B.ρ t (q t ω) x ^ 4
    have hS0 (t : ℝ) (ω : Ω) : 0 ≤ S t ω := sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) ((by decide : Even 4).pow_nonneg _)
    have hSm : Measurable (Function.uncurry S) := by
      refine Finset.measurable_sum _ fun x _ => ?_
      exact (((hw x).comp ((hq.comp measurable_prodMk_left).comp measurable_snd)).pow_const 2).mul (((measurable_rho_joint hr x).comp (measurable_fst.prodMk hq)).pow_const 4)
    have hSc (ω : Ω) : Continuous fun t => S t ω := continuous_finsetSum _ fun x _ => continuous_const.mul ((continuousOn_univ.1 (LowerFree.continuousOn_rho hr (hqc ω).continuousOn x)).pow 4)
    refine integrable_of_lintegral_le (fun ω => sqNorm_nonneg _) hm (by positivity) ?_
    have hSi (t : ℝ) (ht : t ∈ Set.Icc 0 B.last) : Integrable (S t) P ∧ ∫ ω, S t ω ∂P ≤ C := by
      have e : S t =ᵐ[P] fun ω => ∑ x, B.wbar F (B.path H ω 0) x ^ 2 * B.ρ t (B.path H ω t) x ^ 4 := hqe.mono fun ω hω => by simp only [S, hω 0 h00, hω t ht]
      exact ⟨(hS t ht).1.congr e.symm, (integral_congr_ae e).trans_le (hS t ht).2⟩
    refine le_trans (lintegral_mono_ae (hqe.mono fun ω hω => ?_)) (lintegral_levels_le hSm hS0 hC0 hD hSi)
    rw [← ofReal_integral_eq_lintegral_ofReal ((hSc ω).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) (.of_forall fun t => hS0 t ω), ← ENNReal.ofReal_mul hD]
    refine ENNReal.ofReal_le_ofReal ((hY _ ((hqc ω).continuousOn.congr fun s hs => (hω s hs).symm)).trans_eq (congrArg (D * ·) ?_))
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    simp only [S, hω 0 h00, hω t (Set.Ioc_subset_Icc_self ht)]

end Phi44Eps.Proofs.CoarseDeriv
