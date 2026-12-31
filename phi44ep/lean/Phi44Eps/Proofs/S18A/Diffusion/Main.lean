module

public import Phi44Eps.Statements.Foundations.FndB.SpectralMeasure
public import Phi44Eps.Statements.S18A.BlockStatements
import Phi44Eps.Proofs.Foundations.Resolvent.Graph
import Phi44Eps.Proofs.Foundations.Reversible.Main
import Phi44Eps.Proofs.Foundations.SemigroupOfDynamics.Main
import Phi44Eps.Proofs.Foundations.Spectral.Main
import Phi44Eps.Proofs.Foundations.SpectralCost.Main
import Phi44Eps.Proofs.S18A.Diffusion.Prediction
import Phi44Eps.Proofs.S18A.Diffusion.Spectral

/-!
# The diffusion of a block

Paper `paper/phi44eps.tex`, lines 7571–7594 and 7674. The law of `h_r` under `𝔼_R` is `e^{-U}`, and (e.exist.diffusion) is the diffusion with the energy `U` and the mobility `D_{r,R} = BᵀB`,
`B = D_{r,R}^{1/2}`. So existence, reversibility and the formula for the time correlation are those of a general energy. The spectral measure `σ` of `f` has the mass `𝔼[f²]` and no mass at `0`, since
`𝔼[f] = 0`. The inequality e.exist.max is the Cauchy–Schwarz inequality for the projection on the closed graph of `ω^{-1/2} B ∂`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Matrix InnerProductSpace Topology

namespace Phi44Eps.Proofs

namespace BlockDiffusion

/-! ### The resolvent of a general energy -/

section Abstract

variable {X : Type} [Fintype X] [DecidableEq X] {μ : Measure (X → ℝ)}

omit [DecidableEq X] in
/-- `Q(V) = ∫ ⟨V, D V⟩ dμ` is the energy of the gradient `V`, for `D = BᵀB`. -/
theorem quadratic_eq_gradientEnergy {B D : Matrix X X ℝ} (hD : Bᵀ * B = D) (V : Lp (EuclideanSpace ℝ X) 2 μ) :
    ∫ h, (V h).ofLp ⬝ᵥ (D *ᵥ (V h).ofLp) ∂μ = gradientEnergy B μ V := by
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  change (V h).ofLp ⬝ᵥ (D *ᵥ (V h).ofLp) = ∑ x, (B *ᵥ (V h).ofLp) x ^ 2
  rw [← hD, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact Finset.sum_congr rfl fun x _ => (sq _).symm

/-- The energy is the square of the norm of `B V`. -/
private theorem gradientEnergy_eq_norm (B : Matrix X X ℝ) (V : Lp (EuclideanSpace ℝ X) 2 μ) : gradientEnergy B μ V = ‖ResolventForm.matMul μ B V‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ResolventForm.coeFn_matMul B V] with h hh
  rw [hh, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
  rfl

/-- **e.exist.max**: `⟨f,u⟩² ≤ ⟨f, R f⟩ (‖u‖² + ω⁻¹ Q(u))` with `R = ω(ω - 𝓛)⁻¹`. -/
theorem sq_inner_le (B : Matrix X X ℝ) {ω : ℝ} (hω : 0 < ω) (f u : Lp ℝ 2 μ) (V : Lp (EuclideanSpace ℝ X) 2 μ) (hu : InFormDomain μ u V) :
    ⟪f, u⟫_ℝ ^ 2 ≤ ⟪f, diffusionResolvent B μ ω f⟫_ℝ * (‖u‖ ^ 2 + ω⁻¹ * gradientEnergy B μ V) := by
  let K := formGraph B μ ω
  let F : GraphSpace μ := WithLp.toLp 2 (f, 0)
  let W : GraphSpace μ := WithLp.toLp 2 (u, ResolventForm.matMul μ ((√ω)⁻¹ • B) V)
  have hW : W ∈ K := ResolventForm.matMul_mem (by simp) hu
  have h1 : ⟪F, W⟫_ℝ = ⟪f, u⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    simp [F, W]
  have h2 : ⟪F, W⟫_ℝ = ⟪K.starProjection F, W⟫_ℝ := by
    have h := Submodule.starProjection_inner_eq_zero (K := K) F W hW
    rw [inner_sub_left] at h
    linarith
  have h3 : ‖K.starProjection F‖ ^ 2 = ⟪f, diffusionResolvent B μ ω f⟫_ℝ := by
    have h := Submodule.starProjection_inner_eq_zero (K := K) F _ (Submodule.starProjection_apply_mem K F)
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at h
    have h4 : ⟪F, K.starProjection F⟫_ℝ = ⟪f, diffusionResolvent B μ ω f⟫_ℝ := by
      rw [WithLp.prod_inner_apply]
      simp only [F, inner_zero_left, add_zero]
      rfl
    linarith
  have h5 : ‖W‖ ^ 2 = ‖u‖ ^ 2 + ω⁻¹ * gradientEnergy B μ V := by
    rw [WithLp.prod_norm_sq_eq_of_L2, gradientEnergy_eq_norm]
    change ‖u‖ ^ 2 + ‖ResolventForm.matMul μ ((√ω)⁻¹ • B) V‖ ^ 2 = _
    rw [ResolventForm.matMul_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hω.le]
  rw [← h1, h2, ← h3, ← h5, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

/-- The identity of line 7674: `‖w₀‖² + ω⁻¹ Q(w₀) = ⟨f, w₀⟩` for `w₀ = ω(ω - 𝓛)⁻¹ f`. -/
theorem resolvent_energy {B : Matrix X X ℝ} (hB : IsUnit B.det) {ω : ℝ} (hω : 0 < ω) (f : Lp ℝ 2 μ) :
    ∃ V₀, InFormDomain μ (diffusionResolvent B μ ω f) V₀ ∧
      ‖diffusionResolvent B μ ω f‖ ^ 2 + ω⁻¹ * gradientEnergy B μ V₀ = ⟪f, diffusionResolvent B μ ω f⟫_ℝ := by
  have hV := ResolventForm.inFormDomain_of_mem hB (ResolventForm.flux_mem B hω f)
  refine ⟨_, hV, ?_⟩
  have h1 := ResolventForm.flux_inner B (κ := ω) f (ResolventForm.flux_mem B hω f)
  rw [gradientEnergy_eq_norm, ResolventForm.matMul_inv hB, ← real_inner_self_eq_norm_sq (ResolventForm.flux B μ ω f), h1, inv_mul_cancel_left₀ hω.ne',
    Semigroup.resolventCLM_apply, inner_sub_left, real_inner_self_eq_norm_sq]
  ring

variable {B : Matrix X X ℝ} {U : (X → ℝ) → ℝ}

/-- The facts on the class `F` in `L²` of a function `f` with mean zero and positive variance: the spectral measure has the mass `∫ f²` and no mass on `(-∞,0]`. -/
theorem exists_spectralMeasure (hB : IsUnit B.det) (hU : IsGibbsEnergy U) (F : Lp ℝ 2 (gibbsMeasure U)) (h0 : ∫ h, F h ∂gibbsMeasure U = 0) :
    ∃ σ : Measure ℝ, IsSpectralMeasure B (gibbsMeasure U) F σ ∧ σ (Set.Iic 0) = 0 ∧
      ∀ ω : ℝ, 0 < ω → ⟪F, diffusionResolvent B (gibbsMeasure U) ω F⟫_ℝ = ∫ u, ω / (u + ω) ∂σ := by
  obtain ⟨⟨σ, hσ, -⟩, h1⟩ := spectralMeasureResolvent X B U hB hU.contDiff hU.isProbabilityMeasure F
  have hfin := hσ.isFiniteMeasure
  have h2 := (spectralMeasureEnergy X B U hB hU.contDiff hU.isProbabilityMeasure F σ hσ).2.2.1
  rw [h0, zero_pow two_ne_zero, measureReal_eq_zero_iff] at h2
  refine ⟨σ, hσ, ?_, fun ω hω => (h1 σ hσ ω hω).1⟩
  rw [← Set.Iio_union_right]
  exact measure_union_null hσ.nonneg h2

end Abstract

/-! ### The class of `f` -/

section Block

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam r R : ℝ}

private theorem coeFn_farClass (h : MemLp (farPrediction N ε g lam r R) 2 (blockObsLaw N ε g lam r R)) :
    farClass N ε g lam r R =ᵐ[blockObsLaw N ε g lam r R] farPrediction N ε g lam r R := by
  rw [farClass, toL2, dite_eq_left h]
  exact h.coeFn_toLp

private theorem inner_farClass (h : MemLp (farPrediction N ε g lam r R) 2 (blockObsLaw N ε g lam r R)) (u : Lp ℝ 2 (blockObsLaw N ε g lam r R)) :
    ∫ k, farPrediction N ε g lam r R k * u k ∂blockObsLaw N ε g lam r R = ⟪farClass N ε g lam r R, u⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_farClass h] with k hk
  rw [hk, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem norm_sq_eq (u : Lp ℝ 2 (blockObsLaw N ε g lam r R)) : ∫ k, u k ^ 2 ∂blockObsLaw N ε g lam r R = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun k => by simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])

/-- The spectral measure of the class of `f`, with everything that `S_{r,K}` needs. -/
private theorem block_spectral (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hr : 0 < r) (hrR : r < R) :
    ∃ σ : Measure ℝ, IsLaplaceTransform σ (blockTimeCorr N ε g lam r R) ∧ σ (Set.Iic 0) = 0 ∧ σ.real Set.univ = ∫ h, farPrediction N ε g lam r R h ^ 2 ∂blockObsLaw N ε g lam r R ∧
      blockTimeCorr N ε g lam r R 0 = ∫ h, farPrediction N ε g lam r R h ^ 2 ∂blockObsLaw N ε g lam r R ∧
      ∀ ω : ℝ, 0 < ω → ⟪farClass N ε g lam r R, diffusionResolvent (blockRoot N ε r R) (blockObsLaw N ε g lam r R) ω (farClass N ε g lam r R)⟫_ℝ = ∫ u, ω / (u + ω) ∂σ := by
  obtain ⟨hD, hU, hμ, -⟩ := blockEnergy_facts (N := N) hε hg hr hrR
  have hL := memLp_farPrediction (N := N) hε hg hr hrR ENNReal.ofNat_ne_top (q := 2)
  have h0 := integral_farPrediction (N := N) hε hg hr hrR
  rw [← hμ] at hL h0
  have h1 : ∫ h, farClass N ε g lam r R h ∂blockObsLaw N ε g lam r R = 0 := (integral_congr_ae (coeFn_farClass hL)).trans h0
  have key : ∀ (μ : Measure (TorusField N)) (F : Lp ℝ 2 μ), μ = gibbsMeasure (blockEnergy N ε g lam r R) → ∫ h, F h ∂μ = 0 →
      ∃ σ : Measure ℝ, IsSpectralMeasure (blockRoot N ε r R) μ F σ ∧ σ (Set.Iic 0) = 0 ∧ ∀ ω : ℝ, 0 < ω → ⟪F, diffusionResolvent (blockRoot N ε r R) μ ω F⟫_ℝ = ∫ u, ω / (u + ω) ∂σ := by
    rintro μ F rfl hF
    exact exists_spectralMeasure (blockRoot_det hD) hU F hF
  obtain ⟨σ, h2, h3, h4⟩ := key _ _ hμ h1
  have h5 : ∫ h, farPrediction N ε g lam r R h ^ 2 ∂blockObsLaw N ε g lam r R = ‖farClass N ε g lam r R‖ ^ 2 := by
    rw [← norm_sq_eq]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_farClass hL] with k hk
    rw [hk]
  refine ⟨σ, h2, h3, h2.mass.trans h5.symm, ?_, h4⟩
  rw [h5, blockTimeCorr, diffusionSemigroup, ite_eq_left rfl, real_inner_self_eq_norm_sq]

private theorem variance_pos (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hr : 0 < r) (hrR : r < R) :
    0 < ∫ h, farPrediction N ε g lam r R h ^ 2 ∂blockObsLaw N ε g lam r R := by
  rw [(blockEnergy_facts hε hg hr hrR).2.2.1]
  exact integral_farPrediction_sq_pos hε hg hr hrR

private theorem lt_mul_exp {K : ℝ} (hr : 0 < r) (hK : 0 < K) : r < r * Real.exp K := lt_mul_of_one_lt_right hr (Real.one_lt_exp_iff.2 hK)

/-- (e.exist.diffusion) is the diffusion of the energy `U`. -/
private theorem isBlockDiffusion_iff (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hr : 0 < r) (hrR : r < R) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : TorusSite N → ℝ≥0 → Ω → ℝ} {φ : ℝ≥0 → Ω → TorusField N} :
    IsBlockDiffusion N ε g lam r R W φ P ↔ IsDiffusionFrom (blockRoot N ε r R) (blockEnergy N ε g lam r R) (gibbsMeasure (blockEnergy N ε g lam r R)) W φ P := by
  have hμ := (blockEnergy_facts (N := N) hε hg hr hrR).2.2.1
  have h (ω : Ω) : IsDiffusionPath (blockRoot N ε r R) (blockEnergy N ε g lam r R) (noisePath W ω) (fun t => φ t ω) ↔
      IsForcedPath (fun _ => blockDrift N ε g lam r R) (fun t => √2 • (blockRoot N ε r R *ᵥ fun y => W y t ω)) fun t => φ t ω := by
    rw [IsDiffusionPath, diffusionDrift_eq hε hg hr hrR, blockRoot_transpose]
    rfl
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hμ ▸ h1, h2.mono fun ω hω => (h ω).2 hω⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hμ ▸ h1, h2.mono fun ω hω => (h ω).1 hω⟩

/-- The time correlation of a solution is `⟨f, e^{t𝓛} f⟩`. -/
private theorem observableCorr_eq (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hr : 0 < r) (hrR : r < R) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : TorusSite N → ℝ≥0 → Ω → ℝ} {φ : ℝ≥0 → Ω → TorusField N} (h : IsBlockDiffusion N ε g lam r R W φ P) (hs : IsStationaryProcess φ P) (t : ℝ≥0) :
    Integrable (fun ω => farPrediction N ε g lam r R (φ 0 ω) * farPrediction N ε g lam r R (φ t ω)) P ∧
      observableCorr φ P (farPrediction N ε g lam r R) (farPrediction N ε g lam r R) t = blockTimeCorr N ε g lam r R t := by
  obtain ⟨hD, hU, hμ, -⟩ := blockEnergy_facts (N := N) hε hg hr hrR
  have hL := memLp_farPrediction (N := N) hε hg hr hrR ENNReal.ofNat_ne_top (q := 2)
  rw [← hμ] at hL
  have key : ∀ (μ : Measure (TorusField N)) (F : Lp ℝ 2 μ), μ = gibbsMeasure (blockEnergy N ε g lam r R) →
      Integrable (fun ω => F (φ 0 ω) * F (φ t ω)) P ∧ observableCorr φ P F F t = ⟪F, diffusionSemigroup (blockRoot N ε r R) μ t F⟫_ℝ := by
    rintro μ F rfl
    exact (diffusionSemigroupOfDynamics _ _ _ (blockRoot_det hD) hU Ω P W).1 φ ((isBlockDiffusion_iff hε hg hr hrR).1 h) F F t
  obtain ⟨h1, h2⟩ := key _ (farClass N ε g lam r R) hμ
  -- the law at the time `t`
  have hlaw (t : ℝ≥0) : P.map (φ t) = blockObsLaw N ε g lam r R := by
    rw [← h.data.initial_law.map_eq]
    have h3 := congrArg (Measure.map fun q : Fin 1 → TorusField N => q 0) (hs.map_shift t 1 fun _ => 0)
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable (aemeasurable_pi_iff.2 fun _ => hs.aemeasurable _),
      AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable (aemeasurable_pi_iff.2 fun _ => hs.aemeasurable _)] at h3
    simpa only [Function.comp_def, zero_add] using h3
  have hae (t : ℝ≥0) : ∀ᵐ ω ∂P, farClass N ε g lam r R (φ t ω) = farPrediction N ε g lam r R (φ t ω) :=
    ae_of_ae_map (hs.aemeasurable t) ((hlaw t).le.absolutelyContinuous.ae_le (coeFn_farClass hL))
  have h4 : (fun ω => farClass N ε g lam r R (φ 0 ω) * farClass N ε g lam r R (φ t ω)) =ᵐ[P] fun ω => farPrediction N ε g lam r R (φ 0 ω) * farPrediction N ε g lam r R (φ t ω) := by
    filter_upwards [hae 0, hae t] with ω h5 h6
    rw [h5, h6]
  refine ⟨h1.congr h4, Eq.trans ?_ h2⟩
  rw [observableCorr, observableCorr, Real.toNNReal_coe]
  exact (integral_congr_ae h4).symm

end Block

end BlockDiffusion

open BlockDiffusion

/-! ### The targets -/

/-- **The diffusion of a block** (lines 7571–7583). -/
theorem blockDiffusionFactsProcess : Phi44Eps.BlockDiffusionFacts.partProcess.Stmt := by
  intro N _ ε g lam r R hε hg hr hrR
  obtain ⟨hD, hU, hμ, -⟩ := blockEnergy_facts (N := N) hε hg hr hrR
  have hrev := diffusionReversible (TorusSite N) (blockRoot N ε r R) _ (blockRoot_det hD) hU
  refine ⟨hμ ▸ hU.isProbabilityMeasure, hD, fun p hp => hμ ▸ memLp_farPrediction hε hg hr hrR hp, ?_, variance_pos hε hg hr hrR, ?_, fun Ω _ P _ W φ h => ?_⟩
  · rw [hμ]
    exact integral_farPrediction hε hg hr hrR
  · obtain ⟨Q, ⟨Ω, mΩ, P, W, φ, hP, h, -⟩, -⟩ := hrev.2
    exact ⟨Ω, mΩ, P, W, φ, hP, (isBlockDiffusion_iff hε hg hr hrR).2 h⟩
  · obtain ⟨h1, h2⟩ := hrev.1 Ω P W φ ((isBlockDiffusion_iff hε hg hr hrR).1 h)
    exact ⟨h1, h2, observableCorr_eq hε hg hr hrR h h1⟩

/-- **The spectral measure of the static correlation** (e.exist.slope, line 7588, and line 7590). -/
theorem blockDiffusionFactsSpectral : Phi44Eps.BlockDiffusionFacts.partSpectral.Stmt := by
  intro N _ ε g lam r K hε hg hr hK
  have hrR := lt_mul_exp hr hK
  obtain ⟨σ, h1, h2, h3, h4, -⟩ := block_spectral (N := N) hε hg hr hrR
  exact laplaceRatio_facts h1 h2 (variance_pos hε hg hr hrR) h3 h4

/-- **The static correlation and the resolvent** (e.exist.max, line 7592, and the identity of line 7674). -/
theorem blockDiffusionFactsResolvent : Phi44Eps.BlockDiffusionFacts.partResolvent.Stmt := by
  intro N _ ε g lam r K ω hε hg hr hK hω
  have hrR := lt_mul_exp hr hK
  obtain ⟨hD, -, hμ, -⟩ := blockEnergy_facts (N := N) hε hg hr hrR
  obtain ⟨σ, h1, h2, h3, h4, h5⟩ := block_spectral (N := N) hε hg hr hrR
  have hL := memLp_farPrediction (N := N) hε hg hr hrR ENNReal.ofNat_ne_top (q := 2)
  rw [← hμ] at hL
  have hS := (h5 ω hω).trans (mul_laplaceRatio h1 h2 (variance_pos hε hg hr hrR) h3 h4 hω).symm
  intro R μ f Ef Q w₀
  have hQ (V : Lp (EuclideanSpace ℝ (TorusSite N)) 2 μ) : Q V = gradientEnergy (blockRoot N ε r R) μ V := quadratic_eq_gradientEnergy (blockRoot_sq hD) V
  refine ⟨fun u V hu => ?_, (inner_farClass hL w₀).trans hS, ?_⟩
  · have h6 := sq_inner_le (blockRoot N ε r R) hω (farClass N ε g lam r R) u V hu
    rw [hS, ← hQ, ← norm_sq_eq, ← inner_farClass hL] at h6
    exact h6
  · obtain ⟨V₀, h6, h7⟩ := resolvent_energy (blockRoot_det hD) hω (farClass N ε g lam r R)
    refine ⟨V₀, h6, ?_⟩
    rw [hQ, inner_farClass hL, norm_sq_eq]
    exact h7

end Phi44Eps.Proofs
