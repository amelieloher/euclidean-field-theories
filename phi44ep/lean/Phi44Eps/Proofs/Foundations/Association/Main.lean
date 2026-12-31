module

public import Phi44Eps.Statements.Foundations.FndB.Coupling
import Phi44Eps.Proofs.Foundations.DiffusionOrder.Main
import Phi44Eps.Proofs.Foundations.FormDomain.Lipschitz
import Phi44Eps.Proofs.Foundations.FormDomain.Rules
import Phi44Eps.Proofs.Foundations.Resolvent.Equation
import Phi44Eps.Proofs.Foundations.Spectral.Main
import Phi44Eps.Proofs.Foundations.SpectralCost.Graph
import Phi44Eps.Proofs.Foundations.SpectralCost.Limits
import Phi44Eps.Proofs.Foundations.SpectralCost.Main

/-!
# Association along a diffusion

`DiffusionAssociation.Stmt` (paper `paper/phi44eps.tex`, lines 6148–6155). Let `R_κ = κ(κ - 𝓛)⁻¹`, and let `F`, `G` be increasing functions in `L²`. Then `R_κ F` and `R_l G` are increasing functions in the
form domain, so their gradients are nonnegative (`FormDomainRules.Stmt`). Since the entries of `D = Bᵀ B` are nonnegative, the equation of the resolvent gives
`⟨F - R_κ F, R_l G⟩ = κ⁻¹ ∫ ⟨∂R_κ F, D ∂R_l G⟩ ≥ 0`. As `κ ↓ 0`, `R_κ F` converges to the mean of `F`; as `l → ∞`, `R_l G` converges to `G`. No truncation or mollification is needed.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix Topology InnerProductSpace

namespace Phi44Eps.Proofs

namespace Association

variable {X : Type} [Fintype X] [DecidableEq X] {B : Matrix X X ℝ} {U : (X → ℝ) → ℝ}

/-- As the rate tends to zero, the resolvents converge to the mean. -/
private theorem tendsto_resolvent_mean (hB : IsUnit B.det) (hU : ContDiff ℝ 2 U) (hP : IsProbabilityMeasure (gibbsMeasure U)) (f : Lp ℝ 2 (gibbsMeasure U)) :
    Tendsto (fun n : ℕ => diffusionResolvent B (gibbsMeasure U) ((n : ℝ) + 1)⁻¹ f) atTop (𝓝 ((∫ φ, f φ ∂gibbsMeasure U) • Lp.const 2 (gibbsMeasure U) (1 : ℝ))) := by
  set m := ∫ φ, f φ ∂gibbsMeasure U with hm
  set e := Lp.const 2 (gibbsMeasure U) (1 : ℝ)
  have hκ (n : ℕ) : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  obtain ⟨⟨σ, hσ, -⟩, hr⟩ := spectralMeasureResolvent X B U hB hU hP f
  have := hσ.isFiniteMeasure
  have h₁ : Tendsto (fun n : ℕ => ‖diffusionResolvent B (gibbsMeasure U) ((n : ℝ) + 1)⁻¹ f‖ ^ 2 - m ^ 2) atTop (𝓝 0) := by
    have h := (SpectralCost.tendsto_integral_mass hσ.nonneg).sub_const (m ^ 2)
    rw [(spectralMeasureEnergy X B U hB hU hP f σ hσ).2.2.1, sub_self] at h
    exact h.congr fun n => by rw [(hr σ hσ _ (hκ n)).2.1]
  have he : ⟪e, e⟫_ℝ = 1 := by
    rw [SpectralCost.inner_one, integral_congr_ae (Lp.coeFn_const (p := 2) (μ := gibbsMeasure U) (1 : ℝ))]
    simp
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h₂ : Tendsto (fun n : ℕ => ‖diffusionResolvent B (gibbsMeasure U) ((n : ℝ) + 1)⁻¹ f - m • e‖ ^ 2) atTop (𝓝 0) := by
    refine h₁.congr fun n => ?_
    have h₃ : ⟪diffusionResolvent B (gibbsMeasure U) ((n : ℝ) + 1)⁻¹ f, e⟫_ℝ = m := by
      rw [← Semigroup.resolventCLM_apply, SpectralCost.resolvent_inner_one (FormDomain.gibbsMeasure_ac U) B (hκ n) f, SpectralCost.inner_one]
    rw [norm_sub_sq_real, real_inner_smul_right, h₃, ← real_inner_self_eq_norm_sq (m • e), real_inner_smul_left, real_inner_smul_right, he]
    ring
  simpa using h₂.sqrt

omit [DecidableEq X] in
/-- `⟨v, D w⟩ ≥ 0` for nonnegative vectors `v`, `w` if the entries of `D = Bᵀ B` are nonnegative. -/
private theorem dotProduct_mulVec_nonneg (hD : ∀ x y, 0 ≤ (Bᵀ * B) x y) {v w : X → ℝ} (hv : ∀ x, 0 ≤ v x) (hw : ∀ x, 0 ≤ w x) : 0 ≤ (B *ᵥ v) ⬝ᵥ (B *ᵥ w) := by
  have e : (B *ᵥ v) ⬝ᵥ (B *ᵥ w) = v ⬝ᵥ ((Bᵀ * B) *ᵥ w) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v, Matrix.vecMul_transpose]
  rw [e]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hv x) (Finset.sum_nonneg fun y _ => mul_nonneg (hD x y) (hw y))

/-- The fast part of an increasing function has a nonnegative correlation with the slow part of another one. -/
private theorem inner_fast_slow_nonneg (hB : IsUnit B.det) (hU : IsGibbsEnergy U) (hD : ∀ x y, 0 ≤ (Bᵀ * B) x y) (hoff : ∀ φ x y, x ≠ y → (Bᵀ * B * spinHessian U φ) x y ≤ 0)
    {F G : (X → ℝ) → ℝ} (hF : Monotone F) (hG : Monotone G) (hF₂ : MemLp F 2 (gibbsMeasure U)) (hG₂ : MemLp G 2 (gibbsMeasure U)) {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) :
    0 ≤ ⟪hF₂.toLp F - diffusionResolvent B (gibbsMeasure U) κ (hF₂.toLp F), diffusionResolvent B (gibbsMeasure U) l (hG₂.toLp G)⟫_ℝ := by
  have hP := hU.isProbabilityMeasure
  obtain ⟨V, hV, -, hVe⟩ := resolventEquation X B U hB hU.contDiff hP (hF₂.toLp F) κ hκ
  obtain ⟨W, hW, -, -⟩ := resolventEquation X B U hB hU.contDiff hP (hG₂.toLp G) l hl
  obtain ⟨f, hf, hf'⟩ := (diffusionPreservesOrder X B U hB hU hoff F hF₂ hF).2 κ hκ
  obtain ⟨g, hg, hg'⟩ := (diffusionPreservesOrder X B U hB hU hoff G hG₂ hG).2 l hl
  have hV₀ := (formDomainRules X U hU.contDiff hP _ _ hV).2.2 f hf hf'
  have hW₀ := (formDomainRules X U hU.contDiff hP _ _ hW).2.2 g hg hg'
  refine nonneg_of_mul_nonneg_right ((hVe _ _ hW).1 ▸ integral_nonneg_of_ae ?_) hκ
  filter_upwards [hV₀, hW₀] with φ h₁ h₂ using dotProduct_mulVec_nonneg hD h₁ h₂

end Association

open Association in
/-- **Association from the semigroup.** Increasing functions in `L²` of the law `e^{-U}` have a nonnegative covariance. -/
public theorem diffusionAssociation : Phi44Eps.DiffusionAssociation.Stmt := by
  intro X _ _ B U hB hU hD hoff F G hF hG hF₂ hG₂
  have hP := hU.isProbabilityMeasure
  set f := hF₂.toLp F
  set g := hG₂.toLp G
  set e := Lp.const 2 (gibbsMeasure U) (1 : ℝ)
  -- the rate of the slow part of `F` tends to zero
  have h₁ {l : ℝ} (hl : 0 < l) : 0 ≤ ⟪f - (∫ φ, f φ ∂gibbsMeasure U) • e, diffusionResolvent B (gibbsMeasure U) l g⟫_ℝ :=
    ge_of_tendsto' (((tendsto_resolvent_mean hB hU.contDiff hP f).const_sub f).inner tendsto_const_nhds) fun n =>
      inner_fast_slow_nonneg hB hU hD hoff hF hG hF₂ hG₂ (by positivity) hl
  -- the rate of the slow part of `G` tends to infinity
  have h₂ : 0 ≤ ⟪f - (∫ φ, f φ ∂gibbsMeasure U) • e, g⟫_ℝ :=
    ge_of_tendsto (tendsto_const_nhds.inner ((Semigroup.isResolventFamily_resolventCLM (μ := gibbsMeasure U) B).tendsto_resolvent g))
      ((eventually_gt_atTop 0).mono fun l hl => h₁ hl)
  have h₃ : ⟪f, g⟫_ℝ = ∫ φ, (F * G) φ ∂gibbsMeasure U := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hF₂.coeFn_toLp, hG₂.coeFn_toLp] with φ h h'
    rw [h, h']
    exact mul_comm _ _
  rw [inner_sub_left, real_inner_smul_left, real_inner_comm g e, SpectralCost.inner_one, h₃, integral_congr_ae hF₂.coeFn_toLp, integral_congr_ae hG₂.coeFn_toLp] at h₂
  rwa [covariance_eq_sub hF₂ hG₂]

end Phi44Eps.Proofs
