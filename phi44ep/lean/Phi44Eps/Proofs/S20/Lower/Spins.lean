module

public import Phi44Eps.Statements.S20.ChainStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S15.LocalLimits.Moments
import Phi44Eps.Proofs.S15.Variational.Lipschitz
import Phi44Eps.Proofs.S15.Variational.Minimum
import Phi44Eps.Proofs.S20.Chain.Gradient
import Phi44Eps.Proofs.S20.Identity.Back
import Phi44Eps.Proofs.S20.Identity.Decomp
import Phi44Eps.Proofs.S20.Weights.Means
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space

/-!
# From a function of an observation to a function of the spins

Paper `paper/phi44eps.tex`, proof of Proposition 20.1, line 8774: "Let `F := E[F_J | φ]`. By Lemma 20.2(i), `v₀ + ∂F` is the mean of `v₀ + ∂F_J` given `φ`, so its second moment satisfies the same bound. Conditional means do not increase second
moments." With e.vol.upper this bounds the response of the zero wave on the torus (`response_le`).

`condExp_sq_le` and `sqrt_integral_add_sq_le` are the two facts on second moments that the proof of the proposition uses.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Phi44Eps.Proofs.LowerExponent

/-! ### Second moments -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Conditional means do not increase second moments. -/
theorem condExp_sq_le [IsFiniteMeasure P] {f g : Ω → ℝ} (m : MeasurableSpace Ω) (hf : MemLp f 2 P) (hg : P[f | m] =ᵐ[P] g) : MemLp g 2 P ∧ ∫ ω, g ω ^ 2 ∂P ≤ ∫ ω, f ω ^ 2 ∂P := by
  refine ⟨(hf.condExp (m := m) one_le_two).ae_eq hg, ?_⟩
  have h := integral_norm_condExp_rpow_le (μ := P) (m := m) (p := 2) (by norm_num) (f := f)
    (by simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf)
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  exact (integral_congr_ae (hg.mono fun ω hω => congrArg (· ^ 2) hω.symm)).trans_le h

private theorem norm_toLp_eq {f : Ω → ℝ} (hf : MemLp f 2 P) : ‖hf.toLp f‖ = √(∫ ω, f ω ^ 2 ∂P) := by
  rw [← Real.sqrt_sq (norm_nonneg (hf.toLp f)), ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  refine integral_congr_ae (hf.coeFn_toLp.mono fun ω hω => ?_)
  simp only [hω, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Minkowski's inequality. -/
theorem sqrt_integral_add_sq_le {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) : √(∫ ω, (f ω + g ω) ^ 2 ∂P) ≤ √(∫ ω, f ω ^ 2 ∂P) + √(∫ ω, g ω ^ 2 ∂P) := by
  have h := norm_add_le (hf.toLp f) (hg.toLp g)
  rw [← MemLp.toLp_add hf hg, norm_toLp_eq hf, norm_toLp_eq hg, norm_toLp_eq (hf.add hg)] at h
  exact h

end Moments

/-! ### The function of the spins -/

/-- A function of one observation in the class of line 8660, as a functional of the path. -/
private theorem pathPolyLipschitz_eval {X : Type*} [Fintype X] {F : (X → ℝ) → ℝ} (hF : PolyLipschitz F) (r : ℝ) : PathPolyLipschitz (Icc r r) fun p : ℝ → X → ℝ => F (p r) := by
  obtain ⟨C, m, h⟩ := hF
  refine ⟨|C| * 2 ^ m, m, fun p q _ _ M D hM => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hM r ⟨le_rfl, le_rfl⟩
  have h0 : 0 ≤ M := (norm_nonneg _).trans h1
  have h4 : 1 + ‖p r‖ + ‖q r‖ ≤ 2 * (1 + M) := by linarith
  calc |F (p r) - F (q r)| ≤ C * (1 + ‖p r‖ + ‖q r‖) ^ m * ‖p r - q r‖ := h _ _
    _ ≤ |C| * (2 * (1 + M)) ^ m * D := by gcongr; exact le_abs_self C
    _ = |C| * 2 ^ m * (1 + M) ^ m * D := by rw [mul_pow]; ring

/-- The gradient of a function of the class grows at most polynomially. -/
private theorem spinGradient_growth {X : Type} [Fintype X] [DecidableEq X] {G : (X → ℝ) → ℝ} (hG : PolyLipschitz G) : ∃ (C : ℝ) (m : ℕ), LocallyLipschitz G ∧ (∀ φ, |G φ| ≤ C * (1 + ‖φ‖) ^ m) ∧
    ∀ φ, DifferentiableAt ℝ G φ → ‖spinGradient G φ‖ ≤ C * (1 + ‖φ‖) ^ m := by
  obtain ⟨C, m, h⟩ := hG
  have hp : LowerChainPath.PolyLip |C| m G := ⟨abs_nonneg C, fun x y => (h x y).trans (by gcongr; exact le_abs_self C)⟩
  refine ⟨|G 0| + |C| * 3 ^ m + |C|, m + 1, hp.locallyLipschitz, fun φ => (hp.growth φ).trans ?_, fun φ hφ => ?_⟩
  · have h1 : 0 ≤ |C| * 3 ^ m := by positivity
    gcongr
    linarith
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
    rw [spinGradient, ← hφ.lineDeriv_eq_fderiv, Real.norm_eq_abs]
    refine (hp.abs_lineDeriv_le φ _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one]
    have h1 : (1 : ℝ) ≤ 1 + ‖φ‖ := le_add_of_nonneg_right (norm_nonneg φ)
    exact mul_le_mul (by linarith [abs_nonneg (G 0), abs_nonneg C]) (pow_le_pow_right₀ h1 (Nat.le_succ m)) (by positivity) (by positivity)

variable {B : LowerBlock} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}

/-- A function of polynomial growth of an observation is square integrable. -/
theorem memLp_obs (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) (hch : B.IsChain φ H P) (t : ℝ) {f : B.Fld → ℝ} (hf : Measurable f) {C : ℝ} {m : ℕ}
    (hb : ∀ k, |f k| ≤ C * (1 + ‖k‖) ^ m) : MemLp (fun ω => f (H (B.len t) ω)) 2 P := by
  refine (memLp_two_iff_integrable_sq (hf.comp (hch.measurable_obs _ ⟨B.len_pos hr t, le_top⟩)).aestronglyMeasurable).2 ?_
  refine LowerIdentity.integrable_obs hε hε1 hg hr hch t (hf.pow_const 2) (C := C ^ 2) (m := m * 2) fun k => ?_
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb k) 2

/-- **The response on the torus** (line 8774 with e.vol.upper): every function `F` of an observation in the class of trial functions gives an upper bound for `κ Γ_κ[v₀]`. -/
theorem response_le (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hg' : B.g < ⊤) (hr : 0 < B.r₀) (hch : B.IsChain φ H P) (t : ℝ) {F : B.Fld → ℝ} (hF : IsTrialFunction F)
    {κ : ℝ} (hκ : 0 < κ) :
    κ * torusSpinResponse B.ε B.g B.lam B.N κ (zeroWave B.N) ≤ ∫ k, sqNorm (B.tilde t F k) ∂B.obsLaw t + κ * ∫ ω, F (B.path H ω t) ^ 2 ∂P := by
  have hP := hch.isProbabilityMeasure
  have hF' := LowerIdentity.isTame_of_isTrialFunction hF
  have hl := B.len_pos hr t
  have hHm := hch.measurable_obs (B.len t) ⟨hl, le_top⟩
  have hφm := hch.measurable_field
  have hlaw : P.map φ = torusLaw B.N B.ε B.g B.lam 0 0 := hch.field_law.trans (LocalLimits.torusCutLawTop_top _ _ _ _)
  obtain ⟨-, hd, -, hG⟩ := lowerChainGradient B.N B.ε B.g B.lam hε.le hε1 hg Ω P φ H hch (B.len t) (B.len t) hl le_rfl (fun p => F (p (B.len t))) (pathPolyLipschitz_eval hF.polyLipschitz _)
  obtain ⟨G, hG, hG1, hG2⟩ := hG hg'
  -- the second moments
  have hX : MemLp (fun ω => F (H (B.len t) ω)) 2 P := by
    obtain ⟨_, _, hF1⟩ := id hF'
    exact memLp_obs hε hε1 hg hr hch t hF'.continuous.measurable hF1.growth
  have hW (x : TorusSite B.N) : MemLp (fun ω => B.tilde t F (H (B.len t) ω) x) 2 P := by
    obtain ⟨_, _, -, hb⟩ := LowerIdentity.tilde_growth hF' t x
    exact memLp_obs hε hε1 hg hr hch t (MovingWeights.measurable_tilde hF t x) hb
  obtain ⟨-, h1⟩ := condExp_sq_le _ hX hG1
  have h2 (x : TorusSite B.N) : MemLp (fun ω => zeroWave B.N x + spinGradient G (φ ω) x) 2 P ∧
      ∫ ω, (zeroWave B.N x + spinGradient G (φ ω) x) ^ 2 ∂P ≤ ∫ ω, B.tilde t F (H (B.len t) ω) x ^ 2 ∂P := by
    refine condExp_sq_le (MeasurableSpace.comap φ inferInstance) (hW x) ?_
    have h3 := condExp_add (m := MeasurableSpace.comap φ inferInstance) (integrable_const (μ := P) (zeroWave B.N x)) (hd x).1
    refine EventuallyEq.trans h3 ?_
    filter_upwards [hG2 x] with ω hω
    rw [Pi.add_apply, hω, condExp_const hφm.comap_le]
  -- the function in the form domain
  obtain ⟨C, m, hG3, hG4, hG5⟩ := spinGradient_growth hG
  obtain ⟨hf, hV, hfV⟩ := locallyLipschitzInFormDomain (TorusSite B.N) B.g (-B.lam) (torusMatrix B.N B.ε B.lam 0) 0 hg.1 hg' G C m hG3 hG4 hG5
  refine (variationalFormulasMobility B.ε ⟨hε, hε1⟩ B.g hg.1 hg' B.lam B.N κ hκ _ _ hfV).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hκ.le))
  · have e1 : ∫ ψ, ‖WithLp.toLp 2 (zeroWave B.N) + hV.toLp _ ψ‖ ^ 2 ∂torusLaw B.N B.ε B.g B.lam 0 0 = ∫ ψ, ∑ x, (zeroWave B.N x + spinGradient G ψ x) ^ 2 ∂torusLaw B.N B.ε B.g B.lam 0 0 := by
      refine integral_congr_ae (hV.coeFn_toLp.mono fun ψ hψ => ?_)
      simp only [hψ, EuclideanSpace.norm_sq_eq, PiLp.add_apply, Real.norm_eq_abs, sq_abs]
    have hm (x : TorusSite B.N) : Measurable fun ψ => (zeroWave B.N x + spinGradient G ψ x) ^ 2 := ((measurable_fderiv_apply_const ℝ G (Pi.single x 1)).const_add _).pow_const 2
    refine e1.trans_le ?_
    rw [← hlaw, integral_map hφm.aemeasurable (Finset.measurable_sum _ fun x _ => hm x).aestronglyMeasurable,
      integral_finsetSum _ fun x _ => (memLp_two_iff_integrable_sq (h2 x).1.aestronglyMeasurable).1 (h2 x).1]
    refine (Finset.sum_le_sum fun x _ => (h2 x).2).trans_eq ?_
    rw [← integral_finsetSum _ fun x _ => (memLp_two_iff_integrable_sq (hW x).aestronglyMeasurable).1 (hW x), ← LowerIdentity.map_obs hε hε1 hg hr hch t]
    exact (integral_map (f := fun k => sqNorm (B.tilde t F k)) hHm.aemeasurable
      (Finset.measurable_sum _ fun x _ => (MovingWeights.measurable_tilde hF t x).pow_const 2).aestronglyMeasurable).symm
  · have e2 : ∫ ψ, hf.toLp G ψ ^ 2 ∂torusLaw B.N B.ε B.g B.lam 0 0 = ∫ ψ, G ψ ^ 2 ∂torusLaw B.N B.ε B.g B.lam 0 0 := integral_congr_ae (hf.coeFn_toLp.mono fun ψ hψ => congrArg (· ^ 2) hψ)
    refine (e2.trans ?_).trans_le h1
    rw [← hlaw, integral_map hφm.aemeasurable (hG3.continuous.measurable.pow_const 2).aestronglyMeasurable]

end Phi44Eps.Proofs.LowerExponent
