module

public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S7b.Calc.Image
import Phi44.Proofs.S7b.Gibbs.Moments
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Differentiating a field-dependent conditional expectation

The observable in paper line 3953 has two field arguments. Freezing the coarse
field in the observable isolates the term given by the conditional gradient
formula. A dominated derivative gives the remaining term.
-/

open Filter MeasureTheory Finset
open scoped ContDiff Matrix Topology

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

private abbrev Coarse (N : ℕ) := TorusField N
private abbrev Fine (b N : ℕ) := TorusField (b * N)

private noncomputable def tiltMap (b N : ℕ) [NeZero b] [NeZero N]
    (x : Fine b N) : Coarse N →L[ℝ] ℝ :=
  ∑ j : TorusSite N, calcBlockCoordinate b N j x • ContinuousLinearMap.proj j

private theorem tiltMap_apply (x : Fine b N) (s : Coarse N) :
    tiltMap b N x s = ∑ j, s j * calcBlockCoordinate b N j x := by
  simp [tiltMap, mul_comm]

private theorem tiltMap_continuous : Continuous (tiltMap b N) := by
  unfold tiltMap
  exact continuous_finsetSum _ fun j _ =>
    (calcBlockCoordinate b N j).continuous.smul continuous_const

private theorem tiltMap_bound (x : Fine b N) :
    ‖tiltMap b N x‖ ≤ (∑ j, ‖calcBlockCoordinate b N j‖ * ‖(ContinuousLinearMap.proj
      (R := ℝ) (φ := fun _ : TorusSite N => ℝ) j)‖) * ‖x‖ := by
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  let Pj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TorusSite N => ℝ) j
  change ‖calcBlockCoordinate b N j x • Pj‖ ≤ ‖calcBlockCoordinate b N j‖ * ‖Pj‖ * ‖x‖
  rw [norm_smul]
  calc
    _ ≤ (‖calcBlockCoordinate b N j‖ * ‖x‖) * ‖Pj‖ :=
      mul_le_mul_of_nonneg_right ((calcBlockCoordinate b N j).le_opNorm x) (norm_nonneg _)
    _ = _ := by ring

private theorem exp_tilt_bound {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (A : E → P →L[ℝ] ℝ)
    {C : ℝ} (hA : ∀ x, ‖A x‖ ≤ C * ‖x‖) {s : P} {R : ℝ} (hs : ‖s‖ ≤ R) (x : E) :
    Real.exp (A x s) ≤ Real.exp ((C * R) * ‖x‖) := by
  apply Real.exp_le_exp.mpr
  calc
    A x s ≤ ‖A x s‖ := le_abs_self _
    _ ≤ ‖A x‖ * ‖s‖ := (A x).le_opNorm s
    _ ≤ (C * ‖x‖) * R := mul_le_mul (hA x) hs (norm_nonneg _) ((norm_nonneg _).trans (hA x))
    _ = _ := by ring

/-- The derivative of the unnormalised integral, for a jointly continuously
differentiable observable with locally uniform exponential bounds. -/
private theorem metric_tilted_raw_deriv {E P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {μ : Measure E} (hm : ∀ a : ℝ, Integrable (fun x => Real.exp (a * ‖x‖)) μ)
    {A : E → P →L[ℝ] ℝ} (hcA : Continuous A) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ x, ‖A x‖ ≤ C * ‖x‖) {F : P × E → ℝ} (hF : ContDiff ℝ 1 F)
    (s₀ : P) {r K a : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hbound : ∀ s ∈ Metric.ball s₀ r, ∀ x,
      ‖F (s, x)‖ + ‖fderiv ℝ F (s, x)‖ ≤ K * Real.exp (a * ‖x‖)) :
    let D := fun s x => Real.exp (A x s) •
      ((fderiv ℝ F (s, x)).comp (ContinuousLinearMap.inl ℝ P E) + F (s, x) • A x)
    HasFDerivAt (fun s => ∫ x, Real.exp (A x s) * F (s, x) ∂μ) (∫ x, D s₀ x ∂μ) s₀ ∧
      Integrable (D s₀) μ := by
  let L := ContinuousLinearMap.inl ℝ P E
  let D := fun (s : P) (x : E) => Real.exp (A x s) •
    ((fderiv ℝ F (s, x)).comp L + F (s, x) • A x)
  let B := C * (‖s₀‖ + r) + a
  have hdF := hF.differentiable (by simp)
  have hcF' := hF.continuous_fderiv (by simp)
  have hD (x : E) (s : P) : HasFDerivAt (fun w => Real.exp (A x w) * F (w, x)) (D s x) s := by
    have hh := (hdF (s, x)).hasFDerivAt.comp s
      ((hasFDerivAt_id (𝕜 := ℝ) s).prodMk (hasFDerivAt_const (𝕜 := ℝ) x s))
    have hL : (ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] E) = L := rfl
    rw [hL] at hh
    change HasFDerivAt (fun w : P => F (w, x)) _ s at hh
    simpa only [D, smul_add, smul_smul, mul_comm (F (s, x))] using
      (((A x).hasFDerivAt (x := s)).exp.fun_mul hh)
  have hcont (s : P) : Continuous (D s) := by
    have hh : Continuous (fun x : E => (s, x)) := continuous_const.prodMk continuous_id
    exact (Real.continuous_exp.comp (hcA.clm_apply continuous_const)).smul
      (((ContinuousLinearMap.compL ℝ P (P × E) ℝ).flip L).continuous.comp
        (hcF'.comp hh) |>.add ((hF.continuous.comp hh).smul hcA))
  have hExp (s : P) (hs : s ∈ Metric.ball s₀ r) (x : E) :
      Real.exp (A x s) ≤ Real.exp (C * (‖s₀‖ + r) * ‖x‖) := by
    apply exp_tilt_bound A hA _ x
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have h := norm_add_le (s - s₀) s₀
    rw [sub_add_cancel] at h
    linarith only [hs, h]
  have hProduct (s : P) (hs : s ∈ Metric.ball s₀ r) (x : E) {u : ℝ}
      (hu₀ : 0 ≤ u) (hu : u ≤ ‖F (s, x)‖ + ‖fderiv ℝ F (s, x)‖) :
      Real.exp (A x s) * u ≤ K * Real.exp (B * ‖x‖) := by
    calc
      _ ≤ Real.exp (C * (‖s₀‖ + r) * ‖x‖) * (K * Real.exp (a * ‖x‖)) :=
        mul_le_mul (hExp s hs x) (hu.trans (hbound s hs x)) hu₀ (Real.exp_pos _).le
      _ = _ := by dsimp [B]; rw [add_mul, Real.exp_add]; ring
  have hmeas (s : P) : AEStronglyMeasurable (fun x => Real.exp (A x s) * F (s, x)) μ :=
    ((Real.continuous_exp.comp (hcA.clm_apply continuous_const)).mul
      (hF.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  have hraw : Integrable (fun x => Real.exp (A x s₀) * F (s₀, x)) μ := by
    refine ((hm B).const_mul K).mono' (hmeas s₀) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hProduct s₀ (Metric.mem_ball_self hr) x (norm_nonneg _)
      (le_add_of_nonneg_right (norm_nonneg _))
  have hDom (x : E) (s : P) (hs : s ∈ Metric.ball s₀ r) :
      ‖D s x‖ ≤ (K * (‖L‖ + C)) * Real.exp ((B + 1) * ‖x‖) := by
    have h₁ := hProduct s hs x (norm_nonneg (F (s, x))) (le_add_of_nonneg_right (norm_nonneg _))
    have h₂ := hProduct s hs x (norm_nonneg (fderiv ℝ F (s, x))) (le_add_of_nonneg_left (norm_nonneg _))
    have hnorm : ‖x‖ ≤ Real.exp ‖x‖ := by linarith only [Real.add_one_le_exp ‖x‖]
    change ‖Real.exp (A x s) • ((fderiv ℝ F (s, x)).comp L + F (s, x) • A x)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (A x s) * (‖fderiv ℝ F (s, x)‖ * ‖L‖ + ‖F (s, x)‖ * (C * ‖x‖)) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hA x) (norm_nonneg _)))
      _ = (Real.exp (A x s) * ‖fderiv ℝ F (s, x)‖) * ‖L‖ +
          (Real.exp (A x s) * ‖F (s, x)‖) * (C * ‖x‖) := by ring
      _ ≤ (K * Real.exp (B * ‖x‖)) * ‖L‖ +
          (K * Real.exp (B * ‖x‖)) * (C * ‖x‖) :=
        add_le_add (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
          (mul_le_mul_of_nonneg_right h₁ (mul_nonneg hC (norm_nonneg _)))
      _ = (K * Real.exp (B * ‖x‖)) * (‖L‖ + C * ‖x‖) := by ring
      _ ≤ (K * Real.exp (B * ‖x‖)) * ((‖L‖ + C) * Real.exp ‖x‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [add_mul]
        exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (norm_nonneg _)))
          (mul_le_mul_of_nonneg_left hnorm hC)
      _ = _ := by
        rw [show (B + 1) * ‖x‖ = B * ‖x‖ + ‖x‖ by ring, Real.exp_add]
        ring
  have hi := (hm (B + 1)).const_mul (K * (‖L‖ + C))
  exact ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds s₀ hr)
    (Eventually.of_forall hmeas) hraw (hcont s₀).aestronglyMeasurable (Eventually.of_forall hDom)
    hi (Eventually.of_forall fun x s _ => hD x s),
    hi.mono' (hcont s₀).aestronglyMeasurable (Eventually.of_forall fun x => hDom x s₀ (Metric.mem_ball_self hr))⟩

/-- For a jointly (C^1) observable vanishing in the base slice, the
derivative of its conditional expectation is the conditional expectation of
its derivative in the coarse argument. All integrals used at that slice are
integrable. -/
private theorem metric_conditional_residual {V : TorusField (b * N) → ℝ}
    (hV : HasBoundedHigherDerivs V) {c : ℝ} (hc : 0 < c)
    (hH : ∀ s : TorusField N, HessianGE c (conditionalPotential b V s))
    {F : TorusField N × TorusField (b * N) → ℝ} (hF : ContDiff ℝ 1 F)
    (s₀ : TorusField N) (hzero : ∀ x, F (s₀, x) = 0)
    {r K a : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hbound : ∀ s ∈ Metric.ball s₀ r, ∀ x,
      ‖F (s, x)‖ + ‖fderiv ℝ F (s, x)‖ ≤ K * Real.exp (a * ‖x‖)) :
    let G := fun x => (fderiv ℝ F (s₀, x)).comp
      (ContinuousLinearMap.inl ℝ (TorusField N) (TorusField (b * N)))
    Integrable G (conditionalLaw b V s₀) ∧
    HasFDerivAt (fun s => ∫ x, F (s, x) ∂conditionalLaw b V s)
      (∫ x, G x ∂conditionalLaw b V s₀) s₀ := by
  let μ := conditionalLaw b V (0 : TorusField N)
  let A := tiltMap b N
  let G := fun x => (fderiv ℝ F (s₀, x)).comp
    (ContinuousLinearMap.inl ℝ (TorusField N) (TorusField (b * N)))
  let C := ∑ j : TorusSite N, ‖calcBlockCoordinate b N j‖ * ‖(ContinuousLinearMap.proj
    (R := ℝ) (φ := fun _ : TorusSite N => ℝ) j)‖
  have he (s : TorusField N) :=
    gibbsLawExpMoments _ (conditionalPotential b V s) c hc (calcPotential_smooth V hV s) (hH s)
  have hm : ∀ a : ℝ, Integrable (fun x => Real.exp (a * ‖x‖)) μ := (he 0).2.2
  have : IsProbabilityMeasure μ := (he 0).2.1
  have ht (s : TorusField N) :
      μ.tilted (fun x => A x s) = conditionalLaw b V s := by
    simp_rw [A, tiltMap_apply]
    exact calcConditional_tilt V s (fun w => (he w).1)
  have hC : 0 ≤ C := sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let Z := fun s => ∫ x, Real.exp (A x s) ∂μ
  let Kraw := fun s => ∫ x, Real.exp (A x s) * F (s, x) ∂μ
  have hExp : Integrable (fun x => Real.exp (A x s₀)) μ := by
    refine (hm (C * ‖s₀‖)).mono' ((Real.continuous_exp.comp
      ((tiltMap_continuous (b := b) (N := N)).clm_apply continuous_const)).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact exp_tilt_bound A tiltMap_bound le_rfl x
  have hZpos : 0 < Z s₀ := integral_exp_pos hExp
  have hZ := (metric_tilted_raw_deriv hm tiltMap_continuous hC tiltMap_bound
    (F := fun _ => 1) contDiff_const s₀ hr (K := 1) (a := 0) zero_le_one
    (fun s _ x => by simp)).1
  simp only [mul_one] at hZ
  obtain ⟨hraw, hint⟩ := metric_tilted_raw_deriv hm tiltMap_continuous hC tiltMap_bound hF s₀ hr hK hbound
  dsimp only at hraw hint
  simp only [hzero, zero_smul, add_zero] at hraw hint
  refine ⟨?_, ?_⟩
  · rw [← ht, integrable_tilted_iff hExp]
    exact hint
  have heq : (fun s => ∫ x, F (s, x) ∂conditionalLaw b V s) = fun s => Kraw s / Z s := by
    funext s
    rw [← ht, integral_tilted, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, Z]
    ring
  rw [heq]
  have hKzero : Kraw s₀ = 0 := by simp [Kraw, hzero]
  change HasFDerivAt Z _ s₀ at hZ
  change HasFDerivAt Kraw (∫ x, Real.exp (A x s₀) • G x ∂μ) s₀ at hraw
  have hZi := (hZ.differentiableAt.inv hZpos.ne').hasFDerivAt
  have hD := hraw.fun_mul hZi
  rw [hKzero, zero_smul, zero_add] at hD
  rw [show (fun s => Kraw s / Z s) = (fun s => Kraw s * (Z s)⁻¹) from rfl]
  change HasFDerivAt _ (∫ x, G x ∂conditionalLaw b V s₀) s₀
  have hCoeff : (∫ x, G x ∂conditionalLaw b V s₀) =
      (Z s₀)⁻¹ • ∫ x, Real.exp (A x s₀) • G x ∂μ := by
    rw [← ht, integral_tilted, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_smul, div_eq_mul_inv, Z, mul_comm]
  rw [hCoeff]
  exact hD

/-- The conditional chain rule used in paper line 3953. The differentiability
and the two integrability statements justify applying the formula to bounds
on the two terms in its integrand. -/
public theorem metric_conditional_chain_rule (hGrad : ConditionalExpectation.Gradient.Stmt)
    {V : TorusField (b * N) → ℝ} (hV : HasBoundedHigherDerivs V) {c : ℝ} (hc : 0 < c)
    (hH : ∀ s : TorusField N, HessianGE c (conditionalPotential b V s))
    {J : TorusField N → TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite N) ℝ}
    (hJ : ∀ s, IsTransfer b V s (J s))
    {F : TorusField N × TorusField (b * N) → ℝ} (hF : ContDiff ℝ 1 F)
    (hg : ∀ s₀ : TorusField N, ∃ r > 0, ∃ K ≥ 0, ∃ a : ℝ, ∀ s ∈ Metric.ball s₀ r, ∀ x,
      ‖F (s, x)‖ + ‖fderiv ℝ F (s, x)‖ ≤ K * Real.exp (a * ‖x‖))
    (s₀ : TorusField N) (y : TorusSite N) :
    let M := fun s : TorusField N => ∫ x, F (s, x) ∂conditionalLaw b V s
    let A := fun x => ∑ z, J s₀ x z y * sitePartial z (fun w => F (s₀, w)) x
    let B := fun x => sitePartial y (fun s => F (s, x)) s₀
    Integrable (fun x => F (s₀, x)) (conditionalLaw b V s₀) ∧
    DifferentiableAt ℝ M s₀ ∧ Integrable A (conditionalLaw b V s₀) ∧
    Integrable B (conditionalLaw b V s₀) ∧
    sitePartial y M s₀ = ∫ x, (A x + B x) ∂conditionalLaw b V s₀ := by
  let L := ContinuousLinearMap.inl ℝ (TorusField N) (TorusField (b * N))
  let R := ContinuousLinearMap.inr ℝ (TorusField N) (TorusField (b * N))
  let P := R.comp (ContinuousLinearMap.snd ℝ (TorusField N) (TorusField (b * N)))
  let F₀ := fun x => F (s₀, x)
  let G := fun p : TorusField N × TorusField (b * N) => F p - F₀ p.2
  have hdF := hF.differentiable (by simp)
  have hcF₀ : ContDiff ℝ 1 F₀ := hF.comp (contDiff_const.prodMk contDiff_id)
  have hd₀ (x : TorusField (b * N)) : HasFDerivAt F₀ ((fderiv ℝ F (s₀, x)).comp R) x :=
    (hdF (s₀, x)).hasFDerivAt.comp x
      ((hasFDerivAt_const (𝕜 := ℝ) s₀ x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  have hg₀ (s : TorusField N) : HasExpGradient (fun x => F (s, x)) := by
    obtain ⟨r, hr, K, _, a, hK⟩ := hg s
    refine ⟨hF.differentiable (by simp) |>.comp
      ((differentiable_const (c := s)).prodMk differentiable_id), K * ‖R‖, a, fun x => ?_⟩
    have h := (hdF (s, x)).hasFDerivAt.comp x
      ((hasFDerivAt_const (𝕜 := ℝ) s x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
    change HasFDerivAt (fun w => F (s, w)) ((fderiv ℝ F (s, x)).comp R) x at h
    rw [h.fderiv]
    calc
      _ ≤ ‖fderiv ℝ F (s, x)‖ * ‖R‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (K * Real.exp (a * ‖x‖)) * ‖R‖ := mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left (norm_nonneg _)).trans (hK s (Metric.mem_ball_self hr) x)) (norm_nonneg _)
      _ = _ := by ring
  obtain ⟨_, hF₀, hc₀, hgr⟩ := hGrad b N V c hc hV hH J hJ F₀ (hg₀ s₀)
  obtain ⟨r, hr, K, hK, a, hbound⟩ := hg s₀
  have hGd (p : TorusField N × TorusField (b * N)) :
      HasFDerivAt G (fderiv ℝ F p - (fderiv ℝ F (s₀, p.2)).comp P) p := by
    have hs : HasFDerivAt (fun q : TorusField N × TorusField (b * N) => q.2)
        (ContinuousLinearMap.snd ℝ _ _) p := (ContinuousLinearMap.snd ℝ (TorusField N) (TorusField (b * N))).hasFDerivAt
    have hd := (hd₀ p.2).comp p hs
    rw [ContinuousLinearMap.comp_assoc] at hd
    exact (hdF p).hasFDerivAt.sub hd
  have hGbound (s : TorusField N) (hs : s ∈ Metric.ball s₀ r) (x : TorusField (b * N)) :
      ‖G (s, x)‖ + ‖fderiv ℝ G (s, x)‖ ≤ (K * (2 + ‖P‖)) * Real.exp (a * ‖x‖) := by
    rw [(hGd (s, x)).fderiv]
    have h₀ := hbound s₀ (Metric.mem_ball_self hr) x
    have h₁ := hbound s hs x
    have h₂ : ‖fderiv ℝ F (s₀, x)‖ * ‖P‖ ≤ (K * Real.exp (a * ‖x‖)) * ‖P‖ :=
      mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (norm_nonneg _)).trans h₀) (norm_nonneg _)
    have h₃ : ‖F (s₀, x)‖ ≤ K * Real.exp (a * ‖x‖) :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans h₀
    have h₄ := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ F (s₀, x)) P).trans h₂
    have h₅ := norm_sub_le (F (s, x)) (F (s₀, x))
    have h₆ := norm_sub_le (fderiv ℝ F (s, x)) ((fderiv ℝ F (s₀, x)).comp P)
    change ‖F (s, x) - F (s₀, x)‖ + ‖fderiv ℝ F (s, x) - (fderiv ℝ F (s₀, x)).comp P‖ ≤ _
    linear_combination
      h₅ + h₆ + h₄ + h₃ + h₁
  have hcG : ContDiff ℝ 1 G := hF.sub (hcF₀.comp contDiff_snd)
  obtain ⟨hintG, hdG⟩ :=
    metric_conditional_residual hV hc hH hcG s₀ (fun x => sub_self (F (s₀, x))) hr
      (by positivity) hGbound
  have hEqG (x : TorusField (b * N)) :
      (fderiv ℝ G (s₀, x)).comp L = (fderiv ℝ F (s₀, x)).comp L := by
    rw [(hGd (s₀, x)).fderiv]
    ext v
    change fderiv ℝ F (s₀, x) (v, 0) - fderiv ℝ F (s₀, x) (0, 0) = _
    rw [show (0, 0) = (0 : TorusField N × TorusField (b * N)) from rfl, map_zero, sub_zero]
    rfl
  change Integrable (fun x => (fderiv ℝ G (s₀, x)).comp L) _ at hintG
  change HasFDerivAt _ (∫ x, (fderiv ℝ G (s₀, x)).comp L ∂conditionalLaw b V s₀) _ at hdG
  simp only [hEqG] at hintG hdG
  let M₀ := fun s => ∫ x, F₀ x ∂conditionalLaw b V s
  have hdM₀ : DifferentiableAt ℝ M₀ s₀ := hc₀.differentiable (by simp) s₀
  have hSplit : (fun s => ∫ x, F (s, x) ∂conditionalLaw b V s) =
      fun s => M₀ s + ∫ x, G (s, x) ∂conditionalLaw b V s := by
    funext s
    have hFs := (hGrad b N V c hc hV hH J hJ (fun x => F (s, x)) (hg₀ s)).2.1 s
    have hsum : (fun x => F (s, x)) = fun x => F₀ x + G (s, x) := by
      funext x
      dsimp [G, F₀]
      ring
    have hiG : Integrable (fun x => G (s, x)) (conditionalLaw b V s) := hFs.sub (hF₀ s)
    change _ = (∫ x, F₀ x ∂conditionalLaw b V s) + _
    rw [← integral_add (hF₀ s) hiG, hsum]
  let e : TorusField N := Pi.single y 1
  have hEval (x : TorusField (b * N)) :
      sitePartial y (fun s => F (s, x)) s₀ = ((fderiv ℝ F (s₀, x)).comp L) e := by
    have h := (hdF (s₀, x)).hasFDerivAt.comp s₀
      ((hasFDerivAt_id (𝕜 := ℝ) s₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) x s₀))
    change HasFDerivAt (fun s => F (s, x)) ((fderiv ℝ F (s₀, x)).comp L) s₀ at h
    exact congrFun (congrArg DFunLike.coe h.fderiv) e
  have hiB : Integrable (fun x => sitePartial y (fun s => F (s, x)) s₀) (conditionalLaw b V s₀) := by
    simp_rw [hEval]
    exact (ContinuousLinearMap.apply ℝ ℝ e).integrable_comp hintG
  have hdSum := hdM₀.hasFDerivAt.fun_add hdG
  rw [← hSplit] at hdSum
  refine ⟨hF₀ s₀, hdSum.differentiableAt, (hgr s₀ y).1, hiB, ?_⟩
  rw [sitePartial, hdSum.fderiv, add_apply,
    ContinuousLinearMap.integral_apply hintG, integral_add (hgr s₀ y).1 hiB]
  rw [show fderiv ℝ M₀ s₀ e = _ from (hgr s₀ y).2]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x => (hEval x).symm)

end Phi44.Proofs
