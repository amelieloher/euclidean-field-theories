module

public import Phi44Eps.Statements.Foundations.FndB.GaussianFields
import Phi44Eps.Proofs.Foundations.FormDomain.Lipschitz
import Phi44Eps.Proofs.Foundations.Reversible.Main
import Phi44Eps.Proofs.Foundations.SemigroupOfDynamics.Main
import Phi44Eps.Proofs.Foundations.Spectral.Main
import Phi44Eps.Proofs.Foundations.SpectralCost.Limits
import Phi44Eps.Proofs.Foundations.SpectralCost.Main

/-!
# The increments of a reversible diffusion

`StationaryIncrement.Stmt` (paper `paper/phi44eps.tex`, lines 7755–7757). Let `f(φ) = φ(x)`, with the spectral measure `σ`. By stationarity
`E[(k(t,x) - k(s,x))²] = 2 (‖f‖² - ⟨f, e^{τ𝓛} f⟩) = 2 ∫ (1 - e^{-uτ}) σ(du) ≤ 2 τ ∫ u σ(du)` with `τ = |t - s|`, and the first moment of `σ` is the energy `|B 1_x|² = (Bᵀ B)(x,x)` of `f`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal Matrix InnerProductSpace

namespace Phi44Eps.Proofs

namespace Association

variable {X : Type} [Fintype X] [DecidableEq X] {B : Matrix X X ℝ} {U : (X → ℝ) → ℝ}

omit [DecidableEq X] in
/-- The spin at a site is square integrable. -/
private theorem memLp_spin {μ : Measure (X → ℝ)} (h : Integrable (fun φ : X → ℝ => ‖φ‖ ^ 2) μ) (x : X) : MemLp (fun φ : X → ℝ => φ x) 2 μ := by
  refine (memLp_two_iff_integrable_sq (measurable_pi_apply x).aestronglyMeasurable).2 (h.mono' ((measurable_pi_apply x).pow_const 2).aestronglyMeasurable (ae_of_all _ fun φ => ?_))
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm φ x) 2

omit [Fintype X] in
private theorem spinGradient_spin (x : X) (φ : X → ℝ) : spinGradient (fun φ : X → ℝ => φ x) φ = Pi.single x 1 := by
  ext y
  have h : HasFDerivAt (fun φ : X → ℝ => φ x) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x) φ := hasFDerivAt_apply x φ
  rw [spinGradient, h.fderiv, ContinuousLinearMap.proj_apply, Pi.single_comm]

private theorem normSq_col (B : Matrix X X ℝ) (x : X) : normSq (B *ᵥ Pi.single x 1) = (Bᵀ * B) x x := by
  simp only [normSq, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two]

/-- `‖f‖² - ⟨f, e^{t𝓛} f⟩ ≤ t (Bᵀ B)(x,x)` for the spin `f` at the site `x`. -/
private theorem norm_sq_sub_inner_le (hB : IsUnit B.det) (hU : IsGibbsEnergy U) (x : X) (hf : MemLp (fun φ : X → ℝ => φ x) 2 (gibbsMeasure U)) {t : ℝ} (ht : 0 ≤ t) :
    ‖hf.toLp‖ ^ 2 - ⟪hf.toLp, diffusionSemigroup B (gibbsMeasure U) t hf.toLp⟫_ℝ ≤ t * (Bᵀ * B) x x := by
  have hP := hU.isProbabilityMeasure
  obtain ⟨σ, hσ, -⟩ := (spectralMeasureResolvent X B U hB hU.contDiff hP hf.toLp).1
  have := hσ.isFiniteMeasure
  obtain ⟨V, hV, hV'⟩ := lipschitzInFormDomain X U hU.contDiff hP (fun φ => φ x) (LipschitzWith.eval x).locallyLipschitz hf
    (by simp only [spinGradient_spin]; exact memLp_const _)
  obtain ⟨h₁, h₂, -⟩ := spectralMeasureEnergy X B U hB hU.contDiff hP hf.toLp σ hσ
  have h₃ : ∫ u, u ∂σ = (Bᵀ * B) x x := by
    rw [← h₂ V hV, gradientEnergy, integral_congr_ae (g := fun _ => (Bᵀ * B) x x) (hV'.mono fun φ h => by simp only [h, spinGradient_spin, normSq_col])]
    simp
  have h₀ := SpectralCost.ae_nonneg_of_support hσ.nonneg
  have hi : Integrable (fun u => Real.exp (-u * t)) σ := by
    refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (h₀.mono fun u hu => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.2 (mul_nonneg hu ht)
  have h₄ : σ.real Set.univ = ∫ _, (1 : ℝ) ∂σ := by simp
  rw [← hσ.mass, hσ.eq t ht, h₄, ← integral_sub (integrable_const _) hi, ← h₃, ← integral_const_mul]
  refine integral_mono ((integrable_const _).sub hi) ((h₁.1 ⟨V, hV⟩).const_mul t) fun u => ?_
  have := Real.add_one_le_exp (-u * t)
  simp only
  linarith only [this]

/-- The increment from time `0`. -/
private theorem increment_zero (hB : IsUnit B.det) (hU : IsGibbsEnergy U) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : X → ℝ≥0 → Ω → ℝ} {k : ℝ≥0 → Ω → X → ℝ}
    (hk : IsDiffusionFrom B U (gibbsMeasure U) W k P) (t : ℝ≥0) (x : X) :
    Integrable (fun ω => (k t ω x - k 0 ω x) ^ 2) P ∧ ∫ ω, (k t ω x - k 0 ω x) ^ 2 ∂P ≤ 2 * (t * (Bᵀ * B) x x) := by
  obtain ⟨hm, hs⟩ := ((diffusionReversible X B U hB hU).1 Ω P W k hk).1
  have hf := memLp_spin (hU.moments 2) x
  -- the law at every time is `e^{-U}`
  have hl (s : ℝ≥0) : P.map (k s) = gibbsMeasure U := by
    have h := congrArg (Measure.map fun v : Fin 1 → X → ℝ => v 0) (hs s 1 fun _ => 0)
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply _).aemeasurable (AEMeasurable.of_eval fun _ => hm _),
      AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply _).aemeasurable (AEMeasurable.of_eval fun _ => hm _)] at h
    simp only [zero_add] at h
    exact h.trans hk.data.initial_law.map_eq
  have hL (s : ℝ≥0) : MemLp (fun ω => k s ω x) 2 P := (hl s ▸ hf).comp_of_map (hm s)
  have he (s : ℝ≥0) : ∀ᵐ ω ∂P, hf.toLp (fun φ => φ x) (k s ω) = k s ω x := ae_of_ae_map (hm s) (by rw [hl s]; exact hf.coeFn_toLp)
  have hsq (s : ℝ≥0) : ∫ ω, k s ω x ^ 2 ∂P = ‖hf.toLp‖ ^ 2 := by
    have h : ∫ φ, φ x ^ 2 ∂P.map (k s) = ∫ ω, k s ω x ^ 2 ∂P := integral_map (hm s) ((measurable_pi_apply x).pow_const 2).aestronglyMeasurable
    rw [← h, hl, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (hf.coeFn_toLp.mono fun φ h => ?_)
    simp only [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hc : ∫ ω, k t ω x * k 0 ω x ∂P = ⟪hf.toLp, diffusionSemigroup B (gibbsMeasure U) t hf.toLp⟫_ℝ := by
    rw [← ((diffusionSemigroupOfDynamics X B U hB hU Ω P W).1 k hk hf.toLp hf.toLp t).2, observableCorr, Real.toNNReal_coe]
    refine integral_congr_ae ?_
    filter_upwards [he 0, he t] with ω h h'
    rw [h, h', mul_comm]
  refine ⟨((hL t).sub (hL 0)).integrable_sq, ?_⟩
  have h₁ : ∫ ω, (k t ω x - k 0 ω x) ^ 2 ∂P = 2 * (‖hf.toLp‖ ^ 2 - ⟪hf.toLp, diffusionSemigroup B (gibbsMeasure U) t hf.toLp⟫_ℝ) := by
    have e (ω : Ω) : (k t ω x - k 0 ω x) ^ 2 = k t ω x ^ 2 + k 0 ω x ^ 2 - 2 * (k t ω x * k 0 ω x) := by ring
    simp only [e]
    have i₁ : Integrable (fun ω => k t ω x ^ 2 + k 0 ω x ^ 2) P := (hL t).integrable_sq.add (hL 0).integrable_sq
    have i₂ : Integrable (fun ω => 2 * (k t ω x * k 0 ω x)) P := ((hL t).integrable_mul (hL 0)).const_mul 2
    rw [integral_sub i₁ i₂, integral_add (hL t).integrable_sq (hL 0).integrable_sq, integral_const_mul, hsq, hsq, hc]
    ring
  rw [h₁]
  exact mul_le_mul_of_nonneg_left (norm_sq_sub_inner_le hB hU x hf t.2) zero_le_two

/-- The increment between two ordered times. -/
private theorem increment_of_le (hB : IsUnit B.det) (hU : IsGibbsEnergy U) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : X → ℝ≥0 → Ω → ℝ} {k : ℝ≥0 → Ω → X → ℝ}
    (hk : IsDiffusionFrom B U (gibbsMeasure U) W k P) {s t : ℝ≥0} (hst : s ≤ t) (x : X) :
    Integrable (fun ω => (k t ω x - k s ω x) ^ 2) P ∧ ∫ ω, (k t ω x - k s ω x) ^ 2 ∂P ≤ 2 * |(t : ℝ) - s| * (Bᵀ * B) x x := by
  obtain ⟨hm, hs⟩ := ((diffusionReversible X B U hB hU).1 Ω P W k hk).1
  obtain ⟨τ, rfl⟩ := exists_add_of_le hst
  have h := hs s 2 ![0, τ]
  have hq : Measurable fun v : Fin 2 → X → ℝ => (v 1 x - v 0 x) ^ 2 := by fun_prop
  have h₁ : AEMeasurable (fun ω i => k (![0, τ] i + s) ω) P := AEMeasurable.of_eval fun _ => hm _
  have h₂ : AEMeasurable (fun ω i => k (![0, τ] i) ω) P := AEMeasurable.of_eval fun _ => hm _
  obtain ⟨h₃, h₄⟩ := increment_zero hB hU hk τ x
  have i₁ := integrable_map_measure (g := fun v : Fin 2 → X → ℝ => (v 1 x - v 0 x) ^ 2) hq.aestronglyMeasurable h₁
  have i₂ := integrable_map_measure (g := fun v : Fin 2 → X → ℝ => (v 1 x - v 0 x) ^ 2) hq.aestronglyMeasurable h₂
  have e₁ := integral_map h₁ (f := fun v : Fin 2 → X → ℝ => (v 1 x - v 0 x) ^ 2) hq.aestronglyMeasurable
  have e₂ := integral_map h₂ (f := fun v : Fin 2 → X → ℝ => (v 1 x - v 0 x) ^ 2) hq.aestronglyMeasurable
  rw [h] at i₁ e₁
  simp only [Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add] at i₁ i₂ e₁ e₂
  rw [add_comm s τ]
  refine ⟨i₁.1 (i₂.2 h₃), ?_⟩
  have h₅ : |((τ + s : ℝ≥0) : ℝ) - s| = τ := by rw [NNReal.coe_add, add_sub_cancel_right, abs_of_nonneg τ.coe_nonneg]
  rw [← e₁, e₂, h₅, mul_assoc]
  exact h₄

end Association

open Association in
/-- **The increments of a reversible diffusion.** -/
public theorem stationaryIncrement : Phi44Eps.StationaryIncrement.Stmt := by
  intro X _ _ B U hB hU Ω _ P _ W k hk s t x
  rcases le_total s t with h | h
  · exact increment_of_le hB hU hk h x
  · have h₁ := increment_of_le hB hU hk h x
    simp only [sub_sq_comm (k t _ x), abs_sub_comm (t : ℝ)]
    exact h₁

end Phi44Eps.Proofs
