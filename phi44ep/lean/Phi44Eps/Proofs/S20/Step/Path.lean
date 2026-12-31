module

public import Phi44Eps.Proofs.S20.Identity.Decomp
public import Phi44Eps.Proofs.S20.Step.Data
import Phi44Eps.Proofs.S20.Chain.Functional
import Phi44Eps.Proofs.S20.Derivatives.Back
import Phi44Eps.Proofs.S20.Derivatives.PathMean
import Phi44Eps.Proofs.S20.Derivatives.SquareTerm
import Phi44Eps.Proofs.S20.Free.Law
import Phi44Eps.Proofs.S20.Free.Moments
import Phi44Eps.Proofs.S20.Identity.Back
import Phi44Eps.Proofs.S20.Identity.Main
import Phi44Eps.Proofs.S20.Identity.Mean
import Phi44Eps.Proofs.S20.Identity.Next
import Phi44Eps.Proofs.S20.Identity.PsiBar
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Identity.Tame
import Phi44Eps.Proofs.S20.Step.Tools
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Means
import Phi44Eps.Proofs.S20.Weights.Size
import Phi44Eps.Proofs.S20.Weights.Truncated
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The path of the observations as a random element of `C([0,1])`

Paper `paper/phi44eps.tex`, lines 8660–8736. A chain is given by a random element `Q` of `C([0,1])`; `traj q t` is the value of the path `q` at the level `t`. `Model B P Q` collects what the proof of Proposition 20.4 uses:
the laws of one and of two observations, the disintegration over `h_0`, and Jensen's inequality for `v₀ + ∂F⁺ = E[𝒲 | h_{K-1}]`. `fluct_le` is Lemma 20.13 with coefficients that depend on `h_0`, and with the weight `ρ_{K-1}`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LowerStep

open LowerIdentity LowerKernel MovingWeights

/-- The space of paths. -/
abbrev Pth (B : LowerBlock) : Type := C(unitInterval, TorusSite B.N → ℝ)

/-- The path `t ↦ h_t`. -/
@[expose] noncomputable def traj {B : LowerBlock} (q : Pth B) : ℝ → B.Fld := fun t => evalAt B t q

variable {B : LowerBlock}

theorem continuous_traj : Continuous fun p : ℝ × Pth B => traj p.2 p.1 := continuous_evalAt

theorem measurable_traj : Measurable (Function.uncurry fun (t : ℝ) (q : Pth B) => traj q t) := continuous_evalAt.measurable

theorem continuous_traj_at (t : ℝ) : Continuous fun q : Pth B => traj q t := (evalAt B t).continuous

/-! ### Measurability of the functions of the path -/

section Measurability

variable (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀)
include hε hε1 hr

theorem measurable_psi {Z : Type} [MeasurableSpace Z] {p : ℝ → Z → B.Fld} (hp : Measurable (Function.uncurry p)) (x : TorusSite B.N) : Measurable fun z => B.psi (fun s => p s z) x := by
  have h1 : Measurable (Function.uncurry fun (z : Z) (t : ℝ) => B.σ t * B.u t (p t z) x ^ 3) :=
    ((continuous_sigma hε hr).measurable.comp measurable_snd).mul (((continuous_u hε hε1 hr x).measurable.comp (measurable_snd.prodMk (hp.comp measurable_swap))).pow_const 3)
  simp only [LowerBlock.psi, intervalIntegral.integral_of_le (last_nonneg (B := B) hε)]
  exact measurable_const.mul (h1.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Ioc 0 B.last))).measurable

theorem measurable_gradPsi {Z : Type} [MeasurableSpace Z] {p : ℝ → Z → B.Fld} (hp : Measurable (Function.uncurry p)) (x y : TorusSite B.N) : Measurable fun z => B.gradPsi (fun s => p s z) x y := by
  have h1 : Measurable (Function.uncurry fun (z : Z) (t : ℝ) => B.σ t * B.u t (p t z) x ^ 2 * B.kKer t (x - y)) :=
    (((continuous_sigma hε hr).measurable.comp measurable_snd).mul (((continuous_u hε hε1 hr x).measurable.comp (measurable_snd.prodMk (hp.comp measurable_swap))).pow_const 2)).mul
      ((CoarseDeriv.continuous_kKer hε hε1 hr _).measurable.comp measurable_snd)
  simp only [LowerBlock.gradPsi, intervalIntegral.integral_of_le (last_nonneg (B := B) hε)]
  exact (h1.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Ioc 0 B.last))).measurable.neg

omit hε1 hr in
theorem gradPsi_congr {p q : ℝ → B.Fld} (h : ∀ s ∈ Set.Icc 0 B.last, p s = q s) (x y : TorusSite B.N) : B.gradPsi p x y = B.gradPsi q x y := by
  rw [LowerBlock.gradPsi, LowerBlock.gradPsi]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (last_nonneg hε)] at ht
  simp only [h t ht]

omit hε1 hr in
theorem termW_congr (F : B.Fld → ℝ) {p q : ℝ → B.Fld} (h : ∀ s ∈ Set.Icc 0 B.last, p s = q s) (y : TorusSite B.N) : B.termW F p y = B.termW F q y := by
  simp only [LowerBlock.termW, LowerBlock.termY, LowerBlock.termR, Pi.add_apply, Pi.sub_apply, gradPsi_congr hε h, psi_congr hε h, h 0 ⟨le_rfl, last_nonneg hε⟩]

theorem measurable_termY {F : B.Fld → ℝ} (hF : IsTrialFunction F) {Z : Type} [MeasurableSpace Z] {p : ℝ → Z → B.Fld} (hp : Measurable (Function.uncurry p)) (y : TorusSite B.N) :
    Measurable fun z => B.termY F (fun s => p s z) y :=
  Finset.measurable_fun_sum _ fun x _ => ((measurable_wbar hF x).comp (hp.comp measurable_prodMk_left)).mul (measurable_gradPsi hε hε1 hr hp x y)

theorem measurable_grad_wbar {F : B.Fld → ℝ} (hF : IsTrialFunction F) (x y : TorusSite B.N) : Measurable fun k => B.grad 0 (fun k' => B.wbar F k' x) k y :=
  CoarseDeriv.measurable_grad (isTame_wbar hε hε1 hr hF x).isTrialFunction.polyLipschitz 0 y

theorem measurable_grad_psiBar (hg : IsFerroParam B.g (-B.lam)) (x y : TorusSite B.N) : Measurable fun k => B.grad 0 (fun k' => B.psiBar k' x) k y :=
  CoarseDeriv.measurable_grad (polyLipschitz_psiBar hε hε1 hg hr x) 0 y

theorem measurable_psiBar (hg : IsFerroParam B.g (-B.lam)) (x : TorusSite B.N) : Measurable fun k => B.psiBar k x := by
  obtain ⟨_, _, -, hc, -⟩ := exists_growth (polyLipschitz_psiBar hε hε1 hg hr x)
  exact hc.measurable

theorem measurable_termR (hg : IsFerroParam B.g (-B.lam)) {F : B.Fld → ℝ} (hF : IsTrialFunction F) {Z : Type} [MeasurableSpace Z] {p : ℝ → Z → B.Fld} (hp : Measurable (Function.uncurry p))
    (y : TorusSite B.N) : Measurable fun z => B.termR F (fun s => p s z) y := by
  have hp0 : Measurable (p 0) := hp.comp measurable_prodMk_left
  exact Finset.measurable_fun_sum _ fun x _ => ((measurable_psi hε hε1 hr hp x).sub ((measurable_psiBar hε hε1 hr hg x).comp hp0)).mul ((measurable_grad_wbar hε hε1 hr hF x y).comp hp0)

theorem measurable_termM (hg : IsFerroParam B.g (-B.lam)) {F : B.Fld → ℝ} (hF : IsTrialFunction F) (y : TorusSite B.N) : Measurable fun k => B.termM F k y :=
  Finset.measurable_fun_sum _ fun x _ => (measurable_wbar hF x).mul (measurable_grad_psiBar hε hε1 hr hg x y)

theorem measurable_termW (hg : IsFerroParam B.g (-B.lam)) {F : B.Fld → ℝ} (hF : IsTrialFunction F) {Z : Type} [MeasurableSpace Z] {p : ℝ → Z → B.Fld} (hp : Measurable (Function.uncurry p))
    (y : TorusSite B.N) : Measurable fun z => B.termW F (fun s => p s z) y := by
  have hp0 : Measurable (p 0) := hp.comp measurable_prodMk_left
  exact ((((isTame_w hε hε1 hr hF y).continuous.measurable.comp hp0).add (measurable_termY hε hε1 hr hF hp y)).sub ((measurable_termM hε hε1 hr hg hF y).comp hp0)).add (measurable_termR hε hε1 hr hg hF hp y)

end Measurability

/-! ### The model -/

/-- The properties of the random path that are used. -/
structure Model (B : LowerBlock) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Q : Ω → Pth B) : Prop where
  prob : IsProbabilityMeasure P
  meas : Measurable Q
  /-- The law of `h_t`. -/
  level : ∀ t ∈ Set.Icc (-1) B.last, ∀ f : B.Fld → ℝ≥0∞, Measurable f → ∫⁻ ω, f (traj (Q ω) t) ∂P = ∫⁻ k, f k ∂B.obsLaw t
  /-- The law of `h_s` and `h_t`. -/
  two : ∀ s t : ℝ, -1 ≤ s → s ≤ t → t ≤ B.last → ∀ f g : B.Fld → ℝ≥0∞, Measurable f → Measurable g →
    ∫⁻ ω, f (traj (Q ω) s) * g (traj (Q ω) t) ∂P = ∫⁻ k, f k * ∫⁻ k', g k' ∂B.stepLaw s t k ∂B.obsLaw s
  /-- The chain given `h_0`. -/
  given : ∀ G : (ℝ → B.Fld) → ℝ≥0∞, (∀ (Z : Type) [MeasurableSpace Z] (p : ℝ → Z → B.Fld), Measurable (Function.uncurry p) → Measurable fun z => G fun s => p s z) →
    (∀ p q : ℝ → B.Fld, (∀ s ∈ Set.Icc 0 B.last, p s = q s) → G p = G q) → ∀ m : B.Fld → ℝ≥0∞,
    (∀ (k : B.Fld) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChainFrom 0 k φ H P → ∫⁻ ω, G (B.path H ω) ∂P ≤ m k) →
    ∫⁻ ω, G (traj (Q ω)) ∂P ≤ ∫⁻ k, m k ∂B.obsLaw 0
  /-- Jensen's inequality for the conditional mean of `𝒲`. -/
  mean : ∀ F : B.Fld → ℝ, IsTrialFunction F → ∀ (c : B.Fld) (v : B.Fld → ℝ≥0∞), Measurable v →
    ∫⁻ k, v k * ENNReal.ofReal ((∑ y, c y * B.tilde B.last (B.next F) k y) ^ 2) ∂B.obsLaw B.last ≤
      ∫⁻ ω, v (traj (Q ω) B.last) * ENNReal.ofReal ((∑ y, c y * B.termW F (traj (Q ω)) y) ^ 2) ∂P

section Exists

variable {S : StaticConstants} {G : GoodTorusConstants} {c C R : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}

theorem exists_model (hF : Facts S G c C B R) (hch : B.IsChain φ H P) : ∃ (L : B.Fld →L[ℝ] Pth B) (V : Ω → Pth B), PathData B P H L V ∧ Model B P fun ω => L (H (B.len B.last) ω) + V ω := by
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hr := hF.r_pos
  have hg := hF.param
  have hl := last_nonneg (B := B) hε
  obtain ⟨L, V, hd⟩ := exists_pathData hε hε1 hg hr hch
  have hP := hd.prob
  have hae : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (-1) B.last, traj (L (H (B.len B.last) ω) + V ω) t = B.path H ω t := hd.path
  refine ⟨L, V, hd, hP, hd.measurable_sum, fun t ht f hf => ?_, fun s t hs hst ht f g hf hg' => ?_, fun G hG hG' m hm => ?_, fun F hT c v hv => ?_⟩
  · rw [← lintegral_obs hF hch t hf]
    exact lintegral_congr_ae (hae.mono fun ω hω => congrArg f (hω t ht))
  · rw [← lintegral_fine hF hch hst hf hg']
    refine lintegral_congr_ae (hae.mono fun ω hω => ?_)
    beta_reduce
    rw [hω s ⟨hs, hst.trans ht⟩, hω t ⟨hs.trans hst, ht⟩]
    rfl
  · refine le_of_eq_of_le (lintegral_congr_ae (hae.mono fun ω hω => ?_)) (CoarseDeriv.lintegral_path_le hε hε1 hr hg hG hG' hm hch).2
    exact hG' _ _ fun s hs => hω s ⟨by linarith [hs.1], hs.2⟩
  · obtain ⟨-, -, -, -, hN, hW, -⟩ := blockIdentity B hε hε1 hg hr F hT Ω P φ H hch
    let Ψ : Pth B → ℝ := fun q => ∑ y, c y * B.termW F (traj q) y
    let g : B.Fld → ℝ := fun k => ∑ y, c y * B.tilde B.last (B.next F) k y
    have hΨ : Measurable Ψ := Finset.measurable_fun_sum _ fun y _ => (measurable_termW hε hε1 hr hg hT measurable_traj y).const_mul _
    have hgm : Measurable g := Finset.measurable_fun_sum _ fun y _ => (measurable_tilde hN B.last y).const_mul _
    have e1 : (fun ω => Ψ (L (H (B.len B.last) ω) + V ω)) =ᵐ[P] fun ω => ∑ y, c y * B.termW F (B.path H ω) y :=
      hae.mono fun ω hω => sum_congr rfl fun y _ => congrArg (c y * ·) (termW_congr hε F (fun s hs => hω s ⟨by linarith [hs.1], hs.2⟩) y)
    have hi : Integrable (fun ω => ∑ y, c y * B.termW F (B.path H ω) y) P := integrable_finsetSum _ fun y _ => (hW y).1.const_mul _
    have he : P[fun ω => Ψ (L (H (B.len B.last) ω) + V ω) | MeasurableSpace.comap (H (B.len B.last)) inferInstance] =ᵐ[P] fun ω => g (H (B.len B.last) ω) := by
      refine (condExp_congr_ae e1).trans ?_
      have h1 := condExp_finsetSum (μ := P) (s := univ) (f := fun y ω => c y * B.termW F (B.path H ω) y) (fun y _ => (hW y).1.const_mul _) (MeasurableSpace.comap (H (B.len B.last)) inferInstance)
      have h2 : (∑ y : TorusSite B.N, fun ω => c y * B.termW F (B.path H ω) y) = fun ω => ∑ y, c y * B.termW F (B.path H ω) y := by
        funext ω
        rw [Finset.sum_apply]
      rw [h2] at h1
      have h3 : ∀ᵐ ω ∂P, ∀ y, P[fun ω => c y * B.termW F (B.path H ω) y | MeasurableSpace.comap (H (B.len B.last)) inferInstance] ω = c y * B.tilde B.last (B.next F) (H (B.len B.last) ω) y := by
        refine ae_all_iff.2 fun y => ?_
        have h4 := condExp_smul (μ := P) (c y) (fun ω => B.termW F (B.path H ω) y) (MeasurableSpace.comap (H (B.len B.last)) inferInstance)
        filter_upwards [h4, (hW y).2] with ω h5 h6
        refine h5.trans ?_
        rw [Pi.smul_apply, h6]
        rfl
      filter_upwards [h1, h3] with ω h4 h5
      rw [h4, Finset.sum_apply]
      exact sum_congr rfl fun y _ => h5 y
    have h := jensen hd hΨ (hi.congr e1.symm) he hv
    have h0 : ∫⁻ ω, v (H (B.len B.last) ω) * ENNReal.ofReal (g (H (B.len B.last) ω) ^ 2) ∂P = ∫⁻ k, v k * ENNReal.ofReal (g k ^ 2) ∂B.obsLaw B.last :=
      lintegral_obs hF hch B.last (hv.mul (hgm.pow_const 2).ennreal_ofReal)
    refine h0.symm.trans_le (h.trans_eq (lintegral_congr_ae (hae.mono fun ω hω => ?_)))
    beta_reduce
    rw [hω B.last ⟨by linarith, le_rfl⟩]
    rfl

end Exists

/-! ### Moments -/

section Moments

variable {S : StaticConstants} {G : GoodTorusConstants} {c C R E : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Q : Ω → Pth B}

/-- (e.lower.size) with a factor that depends on the first observation. -/
theorem two_le (M : Model B P Q) (hD : Data B E) (hr : 0 < B.r₀) {m : ℕ} (hm : m ≤ 8) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ B.last) {f : B.Fld → ℝ} (hf : Measurable f) (hf0 : ∀ k, 0 ≤ f k)
    (x : TorusSite B.N) : ∫⁻ ω, ENNReal.ofReal (f (traj (Q ω) s) * B.ρ t (traj (Q ω) t) x ^ m) ∂P ≤ ∫⁻ k, ENNReal.ofReal (E * (f k * B.ρ s k x ^ m)) ∂B.obsLaw s := by
  have h1 := M.two s t (by linarith) hst ht (fun k => ENNReal.ofReal (f k)) (fun k => ENNReal.ofReal (B.ρ t k x ^ m)) hf.ennreal_ofReal ((measurable_rho B t x).pow_const m).ennreal_ofReal
  simp only [ENNReal.ofReal_mul (hf0 _)]
  rw [h1]
  refine lintegral_mono fun k => ?_
  obtain ⟨h2, h3⟩ := hD.size m hm s t hs hst ht k x
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun k' => pow_nonneg (zero_le_one.trans (one_le_rho hr t k' x)) _), ← ENNReal.ofReal_mul (hf0 k)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h3 (hf0 k)).trans_eq (by ring))

/-- **Lemma 20.13** with coefficients that depend on `h_0`, and with the weight `ρ_{K-1}(y)^j`, `j ≤ 1`. -/
theorem fluct_le (M : Model B P Q) (hF : Facts S G c C B R) (hD : Data B E) {a : B.Fld → B.Fld} (ha : ∀ x, Measurable fun k => a k x) {j : ℕ} (hj : j ≤ 1) (y : TorusSite B.N) :
    ∫⁻ ω, ENNReal.ofReal ((∑ x, a (traj (Q ω) 0) x * (B.psi (traj (Q ω)) x - B.psiBar (traj (Q ω) 0) x)) ^ 2 * B.ρ B.last (traj (Q ω) B.last) y ^ j) ∂P ≤
      ∫⁻ k, ENNReal.ofReal (E ^ 2 * B.ε ^ 2 * B.r₀ ^ B.α * ∑ x, a k x ^ 2 * B.ρ 0 k x ^ 20 * B.ρ 0 k y ^ j) ∂B.obsLaw 0 := by
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hr := hF.r_pos
  have hg := hF.param
  have hl := last_nonneg (B := B) hε
  have hE := hD.one_le
  have hρ (t : ℝ) (k : B.Fld) (x : TorusSite B.N) : 0 ≤ B.ρ t k x := zero_le_one.trans (one_le_rho hr t k x)
  refine M.given (fun p => ENNReal.ofReal ((∑ x, a (p 0) x * (B.psi p x - B.psiBar (p 0) x)) ^ 2 * B.ρ B.last (p B.last) y ^ j)) (fun Z _ p hp => ?_) (fun p q h => ?_) _ fun k Ω _ P φ H hch => ?_
  · have hp0 (t : ℝ) : Measurable (p t) := hp.comp measurable_prodMk_left
    refine Measurable.ennreal_ofReal (((Finset.measurable_fun_sum _ fun x _ => ?_).pow_const 2).mul (((measurable_rho B B.last y).comp (hp0 _)).pow_const j))
    exact ((ha x).comp (hp0 0)).mul ((measurable_psi hε hε1 hr hp x).sub ((measurable_psiBar hε hε1 hr hg x).comp (hp0 0)))
  · simp only [psi_congr hε h, h 0 ⟨le_rfl, hl⟩, h B.last ⟨hl, le_rfl⟩]
  · have hP : IsProbabilityMeasure P := hch.isProbabilityMeasure
    obtain ⟨h1, h2⟩ := hD.fluct k (a k) Ω P φ H hch
    obtain ⟨hHm, hHl⟩ := LowerFree.map_path hε hε1 hg hr hch hl
    set X : Ω → ℝ := fun ω => ∑ x, a k x * (B.psi (B.path H ω) x - B.psiBar k x) with hX
    set D := E * B.ε ^ 2 * B.r₀ ^ B.α * ∑ x, a k x ^ 2 * B.ρ 0 k x ^ 20 with hDd
    have hra := Real.rpow_nonneg hr.le B.α
    have hD0 : 0 ≤ D := mul_nonneg (by positivity) (sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (pow_nonneg (hρ 0 k x) _))
    have h3 (ω : Ω) : (X ω ^ 2) ^ 2 = X ω ^ 4 := by ring
    have hXm : AEStronglyMeasurable (fun ω => X ω ^ 2) P := by
      refine (Real.continuous_sqrt.comp_aestronglyMeasurable h1.aestronglyMeasurable).congr (.of_forall fun ω => ?_)
      change √(X ω ^ 4) = _
      rw [← h3, Real.sqrt_sq (sq_nonneg _)]
    have hX2 : MemLp (fun ω => X ω ^ 2) (ENNReal.ofReal 2) P := by
      rw [ENNReal.ofReal_ofNat]
      refine (memLp_two_iff_integrable_sq hXm).2 ?_
      simp only [h3]
      exact h1
    let W : Ω → ℝ := fun ω => B.ρ B.last (H (B.len B.last) ω) y ^ j
    have hWm : Measurable W := ((measurable_rho B B.last y).comp hHm).pow_const j
    obtain ⟨h4, h5⟩ := hD.size (j * 2) (by omega) 0 B.last le_rfl hl le_rfl k y
    have hWi : Integrable (fun ω => W ω ^ 2) P := by
      have h6 : Integrable (fun k' => B.ρ B.last k' y ^ (j * 2)) (P.map (H (B.len B.last))) := by rw [hHl]; exact h4
      refine ((integrable_map_measure ((measurable_rho B B.last y).pow_const _).aestronglyMeasurable hHm.aemeasurable).1 h6).congr (.of_forall fun ω => ?_)
      exact pow_mul _ _ _
    have hWe : ∫ ω, W ω ^ 2 ∂P ≤ E * (B.ρ 0 k y ^ j) ^ 2 := by
      have h6 := integral_map (μ := P) hHm.aemeasurable (f := fun k' => B.ρ B.last k' y ^ (j * 2)) ((measurable_rho B B.last y).pow_const _).aestronglyMeasurable
      rw [hHl] at h6
      rw [← pow_mul]
      refine le_of_eq_of_le ?_ h5
      rw [h6]
      exact integral_congr_ae (.of_forall fun ω => (pow_mul _ _ _).symm)
    have hW2 : MemLp W (ENNReal.ofReal 2) P := by
      rw [ENNReal.ofReal_ofNat]
      exact (memLp_two_iff_integrable_sq hWm.aestronglyMeasurable).2 hWi
    have hW0 (ω : Ω) : 0 ≤ W ω := pow_nonneg (hρ _ _ _) _
    have h7 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) Real.HolderConjugate.two_two (.of_forall fun ω => sq_nonneg (X ω)) (.of_forall hW0) hX2 hW2
    have h8 : Integrable (fun ω => X ω ^ 2 * W ω) P := by
      rw [ENNReal.ofReal_ofNat] at hX2 hW2
      exact hX2.integrable_mul hW2
    simp only [Real.rpow_two, h3] at h7
    have h9 : (∫ ω, W ω ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ E * B.ρ 0 k y ^ j := by
      rw [← Real.sqrt_eq_rpow]
      refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by linarith) (pow_nonneg (hρ 0 k y) _), hWe.trans ?_⟩
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have h10 : ∫ ω, X ω ^ 2 * W ω ∂P ≤ D * (E * B.ρ 0 k y ^ j) :=
      h7.trans (mul_le_mul h2 h9 (Real.rpow_nonneg (integral_nonneg fun ω => sq_nonneg _) _) hD0)
    have h11 : (fun ω => ENNReal.ofReal ((∑ x, a (B.path H ω 0) x * (B.psi (B.path H ω) x - B.psiBar (B.path H ω 0) x)) ^ 2 * B.ρ B.last (B.path H ω B.last) y ^ j)) =ᵐ[P]
        fun ω => ENNReal.ofReal (X ω ^ 2 * W ω) := by
      filter_upwards [CoarseDeriv.ae_path_zero hε hε1 hr hg hch] with ω hω
      rw [hω]
      rfl
    rw [lintegral_congr_ae h11, ← ofReal_integral_eq_lintegral_ofReal h8 (.of_forall fun ω => mul_nonneg (sq_nonneg _) (hW0 ω))]
    refine ENNReal.ofReal_le_ofReal (h10.trans_eq ?_)
    rw [← sum_mul, hDd]
    ring

end Moments

end Phi44Eps.Proofs.LowerStep
