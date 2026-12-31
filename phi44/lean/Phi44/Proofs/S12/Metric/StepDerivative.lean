module

public import Phi44.Proofs.S12.Metric.ParametricIntegral
public import Phi44.Defs.S12.Links
import Phi44.Proofs.S12.Metric.LinkSmooth
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The one-step derivative of a transported form

The conditional chain rule applied to the entries of the integrand in
e.transport gives paper line 3953. The link bounds and parameter smoothness
give domination, together with the exponential growth of the finer form.
-/

open Filter MeasureTheory Finset
open scoped ContDiff Matrix

namespace Phi44.Proofs

section Growth

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Joint C¹ regularity and exponential growth in the fine argument,
locally uniformly in the coarse argument. -/
private def LocalGrowth (F : P × E → ℝ) : Prop :=
  ContDiff ℝ 1 F ∧ ∀ s₀ : P, ∃ r > 0, ∃ K ≥ 0, ∃ a : ℝ, ∀ s ∈ Metric.ball s₀ r, ∀ x,
    ‖F (s, x)‖ + ‖fderiv ℝ F (s, x)‖ ≤ K * Real.exp (a * ‖x‖)

private theorem localGrowth_add {F G : P × E → ℝ} (hF : LocalGrowth F) (hG : LocalGrowth G) :
    LocalGrowth (fun p => F p + G p) := by
  refine ⟨hF.1.add hG.1, fun s₀ => ?_⟩
  obtain ⟨r, hr, K, hK, a, hbF⟩ := hF.2 s₀
  obtain ⟨r', hr', K', hK', a', hbG⟩ := hG.2 s₀
  refine ⟨min r r', lt_min hr hr', K + K', add_nonneg hK hK', max a a', fun s hs x => ?_⟩
  have h₁ := hbF s (Metric.ball_subset_ball (min_le_left _ _) hs) x
  have h₂ := hbG s (Metric.ball_subset_ball (min_le_right _ _) hs) x
  rw [fderiv_fun_add (hF.1.differentiable (by simp) (s, x)) (hG.1.differentiable (by simp) (s, x))]
  calc
    _ ≤ (‖F (s, x)‖ + ‖fderiv ℝ F (s, x)‖) + (‖G (s, x)‖ + ‖fderiv ℝ G (s, x)‖) := by
      linarith only [norm_add_le (F (s, x)) (G (s, x)), norm_add_le (fderiv ℝ F (s, x)) (fderiv ℝ G (s, x))]
    _ ≤ (K + K') * Real.exp (max a a' * ‖x‖) := by
      rw [add_mul]
      exact add_le_add (h₁.trans (by gcongr; exact le_max_left _ _))
        (h₂.trans (by gcongr; exact le_max_right _ _))

private theorem localGrowth_mul {F G : P × E → ℝ} (hF : LocalGrowth F) (hG : LocalGrowth G) :
    LocalGrowth (fun p => F p * G p) := by
  refine ⟨hF.1.mul hG.1, fun s₀ => ?_⟩
  obtain ⟨r, hr, K, hK, a, hbF⟩ := hF.2 s₀
  obtain ⟨r', hr', K', hK', a', hbG⟩ := hG.2 s₀
  refine ⟨min r r', lt_min hr hr', K * K', mul_nonneg hK hK', a + a', fun s hs x => ?_⟩
  have h₁ := hbF s (Metric.ball_subset_ball (min_le_left _ _) hs) x
  have h₂ := hbG s (Metric.ball_subset_ball (min_le_right _ _) hs) x
  let p : P × E := (s, x)
  change ‖F p * G p‖ + ‖fderiv ℝ (fun q => F q * G q) p‖ ≤ _
  rw [norm_mul, fderiv_fun_mul (hF.1.differentiable (by simp) p) (hG.1.differentiable (by simp) p)]
  calc
    _ ≤ ‖F p‖ * ‖G p‖ + (‖F p‖ * ‖fderiv ℝ G p‖ + ‖G p‖ * ‖fderiv ℝ F p‖) := by
      gcongr
      exact (norm_add_le _ _).trans (by rw [norm_smul, norm_smul])
    _ ≤ (‖F p‖ + ‖fderiv ℝ F p‖) * (‖G p‖ + ‖fderiv ℝ G p‖) := by
      linarith only [mul_nonneg (norm_nonneg (fderiv ℝ F p)) (norm_nonneg (fderiv ℝ G p)),
        show (‖F p‖ + ‖fderiv ℝ F p‖) * (‖G p‖ + ‖fderiv ℝ G p‖) =
          ‖F p‖ * ‖G p‖ + (‖F p‖ * ‖fderiv ℝ G p‖ + ‖G p‖ * ‖fderiv ℝ F p‖) +
          ‖fderiv ℝ F p‖ * ‖fderiv ℝ G p‖ by ring]
    _ ≤ (K * Real.exp (a * ‖x‖)) * (K' * Real.exp (a' * ‖x‖)) :=
      mul_le_mul h₁ h₂ (by positivity) (by positivity)
    _ = _ := by rw [add_mul, Real.exp_add]; ring

private theorem localGrowth_sum {ι : Type*} (I : Finset ι) (F : ι → P × E → ℝ)
    (hF : ∀ i ∈ I, LocalGrowth (F i)) : LocalGrowth (fun p => ∑ i ∈ I, F i p) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa only [sum_empty] using (show LocalGrowth (fun _ : P × E => 0) from
      ⟨contDiff_const, fun _ => ⟨1, zero_lt_one, 0, le_rfl, 0, by simp⟩⟩)
  | insert j I hj ih =>
    simp only [sum_insert hj]
    exact localGrowth_add (hF j (mem_insert_self _ _)) (ih fun i hi => hF i (mem_insert_of_mem hi))

private theorem localGrowth_fine {Q : E → ℝ} (hQ : ContDiff ℝ 1 Q) {K a : ℝ}
    (hbound : ∀ x, |Q x| + ‖fderiv ℝ Q x‖ ≤ K * Real.exp (a * ‖x‖)) :
    LocalGrowth (fun p : P × E => Q p.2) := by
  let L : P × E →L[ℝ] E := ContinuousLinearMap.snd ℝ P E
  have hK : 0 ≤ K := by
    have := (add_nonneg (abs_nonneg _) (norm_nonneg _)).trans (hbound 0)
    simpa only [norm_zero, mul_zero, Real.exp_zero, mul_one] using this
  refine ⟨hQ.comp contDiff_snd, fun _ =>
    ⟨1, zero_lt_one, K * (1 + ‖L‖), by positivity, a, fun s _ x => ?_⟩⟩
  have h := (hQ.differentiable (by simp) x).hasFDerivAt.comp (s, x) L.hasFDerivAt
  change HasFDerivAt (fun p : P × E => Q p.2) _ (s, x) at h
  rw [h.fderiv, Real.norm_eq_abs]
  calc
    _ ≤ |Q x| + ‖fderiv ℝ Q x‖ * ‖L‖ := add_le_add_right (ContinuousLinearMap.opNorm_comp_le _ _) _
    _ ≤ (|Q x| + ‖fderiv ℝ Q x‖) * (1 + ‖L‖) := by
      have hh := mul_nonneg (abs_nonneg (Q x)) (norm_nonneg L)
      nlinarith only [hh, norm_nonneg (fderiv ℝ Q x)]
    _ ≤ (K * Real.exp (a * ‖x‖)) * (1 + ‖L‖) :=
      mul_le_mul_of_nonneg_right (hbound x) (by positivity)
    _ = _ := by ring

end Growth

variable {b N : ℕ} [NeZero b] [NeZero N]

private theorem metric_link_growth (hSmooth : TransferMatrix.SmoothInParameters.Stmt)
    {V : TorusField (b * N) → ℝ} (hV : HasBoundedHigherDerivs V) {c : ℝ} (hc : 0 < c)
    (hH : ∀ s : TorusField N, HessianGE c (conditionalPotential b V s))
    (hD : ∀ s : TorusField N, HasGibbsDensity (conditionalPotential b V s))
    {J : TorusField N → TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite N) ℝ}
    (hJ : IsLink b V J) {A : ℝ} (hA : ∀ s x u y, |J s x u y| ≤ A)
    (u : TorusSite (b * N)) (y : TorusSite N) :
    LocalGrowth (fun p : TorusField N × TorusField (b * N) => J p.1 p.2 u y) := by
  obtain ⟨hcd, hd⟩ := metric_link_smooth hSmooth hV hc hH hD hJ u y
  have hA₀ : 0 ≤ A := (abs_nonneg _).trans (hA 0 0 u y)
  refine ⟨hcd.of_le (by simp), fun s₀ => ?_⟩
  obtain ⟨r, hr, K, a, hK⟩ := hd s₀
  refine ⟨r, hr, A + |K|, by positivity, max a 0, fun s hs x => ?_⟩
  have he : 1 ≤ Real.exp (max a 0 * ‖x‖) :=
    Real.one_le_exp (mul_nonneg (le_max_right _ _) (norm_nonneg _))
  rw [Real.norm_eq_abs, add_mul]
  refine add_le_add ((hA s x u y).trans (le_mul_of_one_le_right hA₀ he)) ((hK s hs x).trans ?_)
  exact (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le).trans (by
    gcongr
    exact le_max_left _ _)

/-- Paper line 3953, for an adjacent pair of levels with the normalisation
in e.transport. The hypotheses on Q are the entrywise conclusion of the
regularity statement for transported forms. -/
public theorem metric_transport_step_derivative (hGrad : ConditionalExpectation.Gradient.Stmt)
    (hSmooth : TransferMatrix.SmoothInParameters.Stmt)
    {V : TorusField (b * N) → ℝ} (hV : HasBoundedHigherDerivs V) {c : ℝ} (hc : 0 < c)
    (hH : ∀ s : TorusField N, HessianGE c (conditionalPotential b V s))
    (hD : ∀ s : TorusField N, HasGibbsDensity (conditionalPotential b V s))
    {J : TorusField N → TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite N) ℝ}
    (hJ : IsLink b V J) {A : ℝ} (hA : ∀ s x u y, |J s x u y| ≤ A)
    (Q : TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (hQ : ∃ K a : ℝ, ∀ u v, ContDiff ℝ 1 (fun x => Q x u v) ∧
      ∀ x, |Q x u v| + ‖fderiv ℝ (fun w => Q w u v) x‖ ≤ K * Real.exp (a * ‖x‖))
    (s : TorusField N) (y y₁ y₂ : TorusSite N) :
    let F := fun (t : TorusField N) (x : TorusField (b * N)) => ((J t x)ᵀ * Q x * J t x) y₁ y₂
    let G := fun x => ∑ z, J s x z y * sitePartial z (F s) x
    let H := fun x => sitePartial y (fun t => F t x) s
    let Q' := fun t => ((b : ℝ) ^ 2)⁻¹ * ∫ x, F t x ∂conditionalLaw b V t
    Integrable (F s) (conditionalLaw b V s) ∧
    DifferentiableAt ℝ Q' s ∧ Integrable G (conditionalLaw b V s) ∧
    Integrable H (conditionalLaw b V s) ∧
    (b : ℝ) ^ 2 * sitePartial y Q' s = ∫ x, (G x + H x) ∂conditionalLaw b V s := by
  let F := fun p : TorusField N × TorusField (b * N) => ((J p.1 p.2)ᵀ * Q p.2 * J p.1 p.2) y₁ y₂
  have hlink := metric_link_growth hSmooth hV hc hH hD hJ hA
  obtain ⟨K, a, hq⟩ := hQ
  have hg (u v : TorusSite (b * N)) :
      LocalGrowth (fun p : TorusField N × TorusField (b * N) => Q p.2 u v) :=
    localGrowth_fine (hq u v).1 (hq u v).2
  have hF : LocalGrowth F := by
    simp only [F, Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
    exact localGrowth_sum univ _ fun v _ => localGrowth_sum univ _ fun u _ =>
      localGrowth_mul (localGrowth_mul (hlink u y₁) (hg u v)) (hlink v y₂)
  obtain ⟨hInt, hDiff, hG, hH', hDer⟩ := metric_conditional_chain_rule hGrad hV hc hH hJ hF.1 hF.2 s y
  dsimp only at hInt hDiff hG hH' hDer ⊢
  refine ⟨hInt, hDiff.const_mul _, hG, hH', ?_⟩
  have hd := hDiff.hasFDerivAt.const_mul (((b : ℝ) ^ 2)⁻¹)
  have he : (b : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne b))
  rw [sitePartial, hd.fderiv, smul_apply, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ he, one_mul]
  exact hDer

end Phi44.Proofs
