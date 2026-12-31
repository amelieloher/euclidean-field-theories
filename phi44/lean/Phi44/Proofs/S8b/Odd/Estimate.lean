module

public import Phi44.Proofs.S8b.Odd.Step
public import Phi44.Statements.S8b.OddObservables
import Phi44.Proofs.S8b.Exports.Wave
import Phi44.Proofs.S8b.Exports.ProjectionBounds
import Phi44.Proofs.S1314.TwoGrad.ShiftLaws

/-! The estimates at a single level in the proof of Lemma 8.20. -/

open MeasureTheory
open scoped ENNReal ContDiff

namespace Phi44.Proofs.Odd

public theorem cast_observable {N N' : ℕ} [NeZero N] [NeZero N']
    (e : N = N') {F : TorusField N → ℂ} {j : TorusSite N} {r a K : ℝ}
    (hF : IsOddObservable j r a K F) (h₁ : fderiv ℝ F 0 = 0) :
    IsOddObservable (castSite e j) r a K (transportFun e F) ∧ fderiv ℝ (transportFun e F) 0 = 0 := by
  subst N'
  exact ⟨hF, h₁⟩

public theorem residual_split {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {j : TorusSite N} {F U : TorusField N → ℂ} {c : ℂ}
    (hF : F = c • wave j + U) (hY : MemLp (wave j) 2 μ) (hpos : 0 < sqNorm μ (wave j))
    (hU : MemLp U 2 μ) :
    MemLp F 2 μ ∧ perpPart μ (wave j) F = perpPart μ (wave j) U := by
  rw [hF, add_comm]
  exact ⟨hU.add (hY.const_smul _), by
    rw [exports_perpPart_add_smul hY hU hY, exports_perpPart_self hY hpos, smul_zero, add_zero]⟩

private theorem scale_bound {c d B K : ℝ} (hd : 0 < d)
    (hcd : c⁻¹ ≤ d) {x z : ℝ≥0∞}
    (hx : x ≤ ENNReal.ofReal c⁻¹ * z) (hz : z ≤ ENNReal.ofReal ((K * B) ^ 2)) :
    x.toReal ≤ (Real.sqrt d * B * K) ^ 2 := by
  have hh : x ≤ ENNReal.ofReal ((Real.sqrt d * B * K) ^ 2) := calc
    _ ≤ ENNReal.ofReal d * ENNReal.ofReal ((K * B) ^ 2) :=
      hx.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hcd) hz)
    _ = _ := by
      rw [← ENNReal.ofReal_mul hd.le]
      congr 1
      simp only [mul_pow, Real.sq_sqrt hd.le]
      ring
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
    (ENNReal.toReal_ofReal (sq_nonneg _))

private theorem grad_integrand_measurable {N : ℕ} [NeZero N] {F : TorusField N → ℂ}
    (hF : ContDiff ℝ 2 F) :
    Measurable (fun φ => ∑ x, ‖classicalGrad F φ x‖ₑ ^ (2 : ℕ)) := by
  classical
  have hc (x : TorusSite N) : Continuous (partialAt F x) :=
    (hF.fderiv_right (m := 1) (by norm_num)).continuous.clm_apply continuous_const
  exact Finset.measurable_sum Finset.univ fun x _ => (hc x).measurable.enorm.pow_const (2 : ℕ)

private theorem estimate_step (hBL : BrascampLieb.Stmt) (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) {n : ℕ} (hn : n ≤ M)
    {Cmom : ℝ} (hmom : SubGaussianMoments b Q M Cmom mass g n) (m : ℕ) (hl : m < n)
    (hReg : IsRegularEnergy (flowEnergy b Q M mass g m)) {c : ℝ}
    (hStep : ContDiff ℝ 2 (stepEnergy b Q M mass g m) ∧
      ∀ y : TorusField (levelSide Q b M (m + 1)), HessianGE c (conditionalPotential b (stepEnergy b Q M mass g m) y))
    (j : TorusSite (levelSide Q b M m)) (j' : TorusSite (levelSide Q b M (m + 1)))
    {F : TorusField (levelSide Q b M m) → ℂ} {r a K d D : ℝ}
    (hF : IsOddObservable j r a K F) (h₁ : fderiv ℝ F 0 = 0)
    (hLp : MemLp F 2 (levelLaw b Q M mass g m)) (hr : 0 < r) (ha : 1 ≤ a)
    (hd : 0 < d) (hcd : c⁻¹ ≤ d) (hc : 0 < c)
    (hGradB : sqNormField (levelLaw b Q M mass g m) (classicalGrad F) ≤ ENNReal.ofReal ((K * D) ^ 2))
    (hB : 0 ≤ Real.sqrt d * D * K) :
    let P := condExpStep b (stepEnergy b Q M mass g m)
      (transportFun (levelSide_succ Q b M m ((Nat.succ_le_of_lt hl).trans hn)) F)
    let μ := levelLaw b Q M mass g m
    let ν := levelLaw b Q M mass g (m + 1)
    lpNorm (perpPart μ (wave j) F) 2 μ ≤
      Real.sqrt d * D * K + lpNorm (perpPart ν (wave j') P) 2 ν := by
  intro P μ ν
  have hls : m + 1 ≤ M := (Nat.succ_le_of_lt hl).trans hn
  obtain ⟨hV, hH⟩ := hStep
  obtain ⟨hf, hf₁⟩ := cast_observable (levelSide_succ Q b M m hls) hF h₁
  have hDiff := hF.1.differentiable (by simp)
  let A (φ : TorusField (levelSide Q b M m)) := ∑ x, ‖classicalGrad F φ x‖ₑ ^ 2
  have hA : AEMeasurable A μ :=
    (grad_integrand_measurable (hF.1.of_le (by simp) : ContDiff ℝ 2 F)).aemeasurable
  have hre := component_expGradient hr ha hf hf₁ Complex.reCLM
  have him := component_expGradient hr ha hf hf₁ Complex.imCLM
  have hFluct := @integrate_posterior b Q M _ _ hCons mass g hg (m + 1) (Nat.succ_le_succ hls) c F A hA
    (fun y => @posterior_pointwise b Q M _ _ hBL mass g m hls c hc F hDiff hV y (hH y) hre him)
  have hVar := scale_bound (c := c) hd hcd hFluct hGradB
  have hY := (exports_memLp_waves_of_moments hl.le hmom).1 j
  have hY' := (exports_memLp_waves_of_moments (Nat.succ_le_of_lt hl) hmom).1 j'
  have hYpos := exports_sqNorm_wave_pos ((hD b Q M mass g hg).2.2.1 m (hl.le.trans hn)) j
  have hShift := fun y => TwoGrad.gibbsLaw_shift_preserving y _ hReg.2.2.1
  have hquot := quotient_bound hD hCons b Q M mass g hg (m + 1) 1 (by omega)
    j j' F hLp hShift hF.2.2.1 hY hYpos hY' (Real.sqrt d * D * K) hB hVar
  rw [chain_condExpStep mass g m hls F hF.1.continuous.measurable] at hquot
  exact hquot

/-- Uniform local cost in terms of the two lower Hessian bounds and the
site moment constant. -/
public theorem local_bounds (hBL : BrascampLieb.Stmt) (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    {c₀ c₁ Cmom r a : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hMom : 0 < Cmom) (hr : 0 < r) (ha : 1 ≤ a) :
    ∃ B > (0 : ℝ),
    ∀ {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (_ : 0 < g) {n : ℕ} (hn : n ≤ M)
      (_ : SubGaussianMoments b Q M Cmom mass g n) (m : ℕ) (_ : m ≤ n)
      (_ : IsRegularEnergy (flowEnergy b Q M mass g m))
      (_ : m = n → HessianGE c₀ (flowEnergy b Q M mass g m))
      (_ : m < n → ContDiff ℝ 2 (stepEnergy b Q M mass g m) ∧
        ∀ y, HessianGE c₁ (conditionalPotential b (stepEnergy b Q M mass g m) y))
      (j : TorusSite (levelSide Q b M m)) {K : ℝ} {F : TorusField (levelSide Q b M m) → ℂ},
      IsOddObservable j r a K F → fderiv ℝ F 0 = 0 →
      MemLp F 2 (levelLaw b Q M mass g m) ∧
      (m = n → lpNorm (perpPart (levelLaw b Q M mass g m) (wave j) F) 2
        (levelLaw b Q M mass g m) ≤ B * K) ∧
      ∀ hl : m < n, ∀ j' : TorusSite (levelSide Q b M (m + 1)),
        let P := condExpStep b (stepEnergy b Q M mass g m) (transportFun (levelSide_succ Q b M m
          ((Nat.succ_le_of_lt hl).trans hn)) F)
        lpNorm (perpPart (levelLaw b Q M mass g m) (wave j) F) 2 (levelLaw b Q M mass g m) ≤
          B * K + lpNorm (perpPart (levelLaw b Q M mass g (m + 1)) (wave j') P) 2
            (levelLaw b Q M mass g (m + 1)) := by
  let T := 2 * coerciveExpMass (r / 2) * (1 + 2 * coerciveExpMass (r / 2 / 2))
  let E := Real.sqrt (2 * Real.exp ((a + 2) ^ 2 / (4 * Cmom ^ 2 * Real.exp 1)⁻¹))
  let D := T * (coerciveExpMass (r / 4) ^ 2 * E)
  let d := max c₀⁻¹ c₁⁻¹
  have hd : 0 < d := (inv_pos.mpr hc₀).trans_le (le_max_left _ _)
  have hDpos : 0 < D := by
    have := coerciveExpMass_pos (show 0 < r / 2 by positivity)
    have := coerciveExpMass_pos (show 0 < r / 2 / 2 by positivity)
    have := coerciveExpMass_pos (show 0 < r / 4 by positivity)
    dsimp [D, T, E]
    positivity
  let B := Real.sqrt d * D
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro b Q M _ _ mass g hg n hn hmom m hm hReg hTerm hStep j K F hF h₁
  let μ := levelLaw b Q M mass g m
  have hDom := (hD b Q M mass g hg).2.2.1 m (hm.trans hn)
  let : IsProbabilityMeasure μ := hDom.isProbabilityMeasure
  have hY := (exports_memLp_waves_of_moments hm hmom).1 j
  have hYpos := exports_sqNorm_wave_pos hDom j
  have hK := coefficient_nonneg hF
  have hms (s : ℝ) (hs : 2 ≤ s) (x : TorusSite (levelSide Q b M m)) :=
    (hmom s hs).1 m hm x
  have hsite (x : TorusSite (levelSide Q b M m)) :=
    site_exp_from_moments (measurable_pi_apply x) hMom (fun s hs => hms s hs x) (l := a + 2)
  obtain ⟨hGrad, hGradB⟩ := gradient_norm hr ha hK (show 0 ≤ E by positivity) hsite hF h₁
  change sqNormField μ (classicalGrad F) ≤ ENNReal.ofReal ((K * D) ^ 2) at hGradB
  have hLp := memLp_centered_observable (exp_norm_integrable hMom hms) hr ha hF h₁
  have hB : 0 ≤ B * K := by dsimp [B]; positivity
  refine ⟨hLp, ?_, ?_⟩
  · intro hm'
    obtain ⟨_, hh⟩ := centered_sq_le_gradient hBL hc₀ (hReg.1.of_le (by simp))
      (hTerm hm') (hF.1.differentiable (by simp)) (component_expGradient hr ha hF h₁ Complex.reCLM)
      (component_expGradient hr ha hF h₁ Complex.imCLM) hGrad
    rw [mean_zero_of_odd hReg.2.1 hF.2.1] at hh
    simp only [sub_zero] at hh
    have hbound := scale_bound (c := c₀) hd (le_max_left _ _) hh hGradB
    change (sqNorm (levelLaw b Q M mass g m) F).toReal ≤ _ at hbound
    rw [exports_sqNorm_eq_lpNorm_sq hLp, ENNReal.toReal_ofReal (sq_nonneg _)] at hbound
    exact (exports_perpPart_lpNorm_le_sub hY hLp hYpos 0).trans
      (by rw [zero_smul, sub_zero]; exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hB hbound)
  · intro hl j' P
    exact estimate_step hBL hD hCons (mass := mass) (g := g) hg hn hmom m hl hReg
      (hStep hl) j j' hF h₁ hLp hr ha hd (le_max_right _ _) hc₁ hGradB hB

end Phi44.Proofs.Odd
