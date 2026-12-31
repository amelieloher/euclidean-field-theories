module

public import Phi44Eps.Statements.S20.ChainStatements
import Phi44Eps.Proofs.Foundations.DiffusionGradient.Average
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Law
import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S20.Tangent.Driver
import Phi44Eps.Proofs.S20.Tangent.Flow
import Phi44Eps.Proofs.S9.ChainEquation.Unique
import Phi44Eps.Proofs.S9.Tangent.Flow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The push formula

Paper `paper/phi44eps.tex`, e.lower.push (line 8913). The target is `pushFormula`. For a fixed path of the Brownian motion the observation `h_t` is a function of the value `k` at the level `s`. Its derivative is
`(d_t/d_s) 𝒰_{s,t}`, and by Lemma 9.8 it is bounded by a number that does not depend on the path or on `k`. All moments of `h_t` are finite. So the mean over the paths can be differentiated under the integral
(`mean_hasFDerivAt`), for functions that grow with their derivative at most polynomially.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Matrix Topology

namespace Phi44Eps.Proofs

namespace LowerTangent

open Reversible.Wiener

section Mean

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam R r : ℝ}

/-- The derivative in the initial value is bounded, uniformly in the path and in the value. -/
private theorem exists_deriv_bound (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hR : 0 < R) (hr : r ∈ Ioc 0 R) : ∃ Λ : ℝ≥0,
    ∀ F : TorusField N → WienerPath (TorusSite N) → ℝ → TorusField N, (∀ k z, IsChainPath N ε g lam R (pathOf z) k (F k z)) →
      ∀ z k, DifferentiableAt ℝ (fun k => F k z r) k ∧ ‖fderiv ℝ (fun k => F k z r) k‖ ≤ Λ := by
  refine ⟨(∑ x : TorusSite N, ∑ y, |chainPropagator N ε g lam r R x y|).toNNReal, fun F hF z k => ?_⟩
  have h0 : 0 ≤ ∑ x : TorusSite N, ∑ y, |chainPropagator N ε g lam r R x y| := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => abs_nonneg _
  obtain ⟨J, hJ, -, -, -, hb⟩ := chainTangentBound N ε g lam R hε hε1 hg hR (pathOf z) (continuous_pathOf z) (fun k => F k z) (fun k => hF k z) k
  refine ⟨(hJ r hr).differentiableAt, ?_⟩
  rw [(hJ r hr).fderiv, Real.coe_toNNReal _ h0]
  refine ContinuousLinearMap.opNorm_le_bound _ h0 fun v => (pi_norm_le_iff_of_nonneg (mul_nonneg h0 (norm_nonneg v))).2 fun x => ?_
  rw [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
  calc ‖(J r *ᵥ v) x‖ ≤ ∑ y, |chainPropagator N ε g lam r R x y| * ‖v‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [norm_mul]
        have h1 := hb r hr x y
        exact mul_le_mul (by rw [Real.norm_of_nonneg h1.1]; exact h1.2.trans (le_abs_self _)) (norm_le_pi_norm v y) (norm_nonneg _) (abs_nonneg _)
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun x => ∑ y, |chainPropagator N ε g lam r R x y|) (fun x _ => Finset.sum_nonneg fun y _ => abs_nonneg _)
          (Finset.mem_univ x)) (norm_nonneg v)

/-- **Differentiation under the mean** over the paths of the noise. -/
private theorem mean_hasFDerivAt (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hR : 0 < R) (hr : r ∈ Ioc 0 R)
    {F : TorusField N → WienerPath (TorusSite N) → ℝ → TorusField N} (hF : ∀ k z, IsChainPath N ε g lam R (pathOf z) k (F k z)) {f : TorusField N → ℝ} (hf : ContDiff ℝ 1 f)
    {C : ℝ} {m : ℕ} (hC : 0 ≤ C) (h0 : ∀ k, |f k| ≤ C * (1 + ‖k‖) ^ m) (h1 : ∀ k, ‖fderiv ℝ f k‖ ≤ C * (1 + ‖k‖) ^ m) (k : TorusField N) :
    Integrable (fun z => (fderiv ℝ f (F k z r)).comp (fderiv ℝ (fun k => F k z r) k)) (wienerMeasure (TorusSite N)) ∧
      HasFDerivAt (fun k => ∫ x, f x ∂torusObsLaw N ε g lam r (.ofReal R) k)
        (∫ z, (fderiv ℝ f (F k z r)).comp (fderiv ℝ (fun k => F k z r) k) ∂wienerMeasure (TorusSite N)) k := by
  obtain ⟨Λ, hΛ⟩ := exists_deriv_bound (N := N) hε hε1 hg hR hr
  replace hΛ := hΛ F hF
  have hz (k : TorusField N) : Continuous fun z => F k z r := continuous_solution hε hε1 hg hR (hF k) hr
  have hlaw (k : TorusField N) := map_solution hε hε1 hg hR (hF k) hr
  have hlip (z : WienerPath (TorusSite N)) : LipschitzWith Λ fun k => F k z r := lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (fun k => (hΛ z k).1) fun k => (hΛ z k).2
  have hFc : Continuous fun p : WienerPath (TorusSite N) × TorusField N => F p.2 p.1 r := continuous_prod_of_continuous_lipschitzWith' _ Λ hlip hz
  have hd (z : WienerPath (TorusSite N)) (k : TorusField N) : HasFDerivAt (fun k => f (F k z r)) ((fderiv ℝ f (F k z r)).comp (fderiv ℝ (fun k => F k z r) k)) k :=
    ((hf.differentiable one_ne_zero _).hasFDerivAt).comp k (hΛ z k).1.hasFDerivAt
  have hmom (k : TorusField N) : Integrable (fun z => (1 + ‖F k z r‖) ^ m) (wienerMeasure (TorusSite N)) := by
    have hP := ObsLaws.isProbabilityMeasure_obsLaw (N := N) (ε := ε) (lam := lam) hg.1 r (.ofReal R) k
    have h2 := DiffusionGradient.integrable_rho_pow (ObsEnergy.integrable_norm_pow_torusObsLaw (N := N) hg.1 ε lam r (.ofReal R) k) m
    rw [← hlaw k] at h2
    exact h2.comp_measurable (hz k).measurable
  have hint (k : TorusField N) : Integrable (fun z => f (F k z r)) (wienerMeasure (TorusSite N)) :=
    ((hmom k).const_mul C).mono' (hf.continuous.comp (hz k)).aestronglyMeasurable (ae_of_all _ fun z => h0 _)
  have hbd : ∀ z, ∀ x ∈ Metric.ball k 1, ‖(fderiv ℝ f (F x z r)).comp (fderiv ℝ (fun k => F k z r) x)‖ ≤ C * (1 + Λ) ^ m * Λ * (1 + ‖F k z r‖) ^ m := by
    intro z x hx
    have h2 : ‖F x z r‖ ≤ ‖F k z r‖ + Λ := by
      have h3 := (hlip z).dist_le_mul x k
      rw [dist_eq_norm] at h3
      have h4 : (Λ : ℝ) * dist x k ≤ Λ := mul_le_of_le_one_right Λ.coe_nonneg (le_of_lt hx)
      have h5 := norm_le_insert' (F x z r) (F k z r)
      linarith
    have h6 : 1 + ‖F x z r‖ ≤ (1 + Λ) * (1 + ‖F k z r‖) := by linarith [mul_nonneg Λ.coe_nonneg (norm_nonneg (F k z r)), h2]
    calc _ ≤ ‖fderiv ℝ f (F x z r)‖ * ‖fderiv ℝ (fun k => F k z r) x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (C * (1 + ‖F x z r‖) ^ m) * Λ := mul_le_mul (h1 _) (hΛ z x).2 (norm_nonneg _) (by positivity)
      _ ≤ (C * ((1 + Λ) * (1 + ‖F k z r‖)) ^ m) * Λ := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have hbi : Integrable (fun z => C * (1 + Λ) ^ m * Λ * (1 + ‖F k z r‖) ^ m) (wienerMeasure (TorusSite N)) := (hmom k).const_mul _
  have hm : AEStronglyMeasurable (fun z => (fderiv ℝ f (F k z r)).comp (fderiv ℝ (fun k => F k z r) k)) (wienerMeasure (TorusSite N)) := by
    have h2 : Continuous (Function.uncurry fun (z : WienerPath (TorusSite N)) (k : TorusField N) => f (F k z r)) := hf.continuous.comp hFc
    have h3 := (measurable_fderiv_with_param ℝ h2).comp (measurable_prodMk_right (y := k) : Measurable fun z : WienerPath (TorusSite N) => (z, k))
    have h4 : (fun z => (fderiv ℝ f (F k z r)).comp (fderiv ℝ (fun k => F k z r) k)) = (fun p : WienerPath (TorusSite N) × TorusField N => fderiv ℝ (fun k => f (F k p.1 r)) p.2) ∘
        fun z => (z, k) := funext fun z => (hd z k).fderiv.symm
    rw [h4]
    exact h3.aestronglyMeasurable
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := wienerMeasure (TorusSite N)) (F := fun k z => f (F k z r)) (Metric.ball_mem_nhds k one_pos)
    (.of_forall fun k => (hint k).aestronglyMeasurable) (hint k) hm (ae_of_all _ hbd) hbi (ae_of_all _ fun z x _ => hd z x)
  refine ⟨hbi.mono' hm (ae_of_all _ fun z => hbd z k (Metric.mem_ball_self one_pos)), hmain.congr_of_eventuallyEq (.of_forall fun k => ?_)⟩
  beta_reduce
  rw [← hlaw k, integral_map (hz k).aemeasurable hf.continuous.aestronglyMeasurable]

end Mean

/-! ### The cube of a linear function -/

section Cube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem hasFDerivAt_cube (c : ℝ) (L : E →L[ℝ] ℝ) (k : E) : HasFDerivAt (fun k => c * L k ^ 3) ((c * (3 * L k ^ 2)) • L) k := by
  refine ((L.hasFDerivAt.pow 3).const_mul c).congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

private theorem cube_bounds (c : ℝ) (L : E →L[ℝ] ℝ) : ∃ C : ℝ, 0 ≤ C ∧ (∀ k, |c * L k ^ 3| ≤ C * (1 + ‖k‖) ^ 3) ∧ ∀ k, ‖fderiv ℝ (fun k => c * L k ^ 3) k‖ ≤ C * (1 + ‖k‖) ^ 3 := by
  have hL (k : E) : |L k| ≤ ‖L‖ * (1 + ‖k‖) := (L.le_opNorm k).trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
  refine ⟨3 * (|c| * ‖L‖ ^ 3), by positivity, fun k => ?_, fun k => ?_⟩
  · have h1 : |L k| ^ 3 ≤ (‖L‖ * (1 + ‖k‖)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (hL k) 3
    rw [abs_mul, abs_pow]
    calc _ ≤ |c| * (‖L‖ * (1 + ‖k‖)) ^ 3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
      _ = 1 * (|c| * ‖L‖ ^ 3 * (1 + ‖k‖) ^ 3) := by ring
      _ ≤ 3 * (|c| * ‖L‖ ^ 3 * (1 + ‖k‖) ^ 3) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  · have h1 : |L k| ^ 2 ≤ (‖L‖ * (1 + ‖k‖)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hL k) 2
    rw [(hasFDerivAt_cube c L k).fderiv, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (three_pos : (0 : ℝ) < 3)]
    calc _ ≤ |c| * (3 * (‖L‖ * (1 + ‖k‖)) ^ 2) * ‖L‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num)) (abs_nonneg c)) (norm_nonneg _)
      _ = 3 * (|c| * ‖L‖ ^ 3) * (1 + ‖k‖) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [norm_nonneg k]) (by norm_num)) (by positivity)

end Cube

variable {B : LowerBlock}

private theorem solves_congr {X : Type} [Fintype X] [DecidableEq X] {A A' U : ℝ → Matrix X X ℝ} {s a : ℝ} (h : ∀ t, s ≤ t → A t = A' t) (hU : Solves A s a U) : Solves A' s a U := by
  refine ⟨hU.continuousOn, fun t ht x y => (hU.eq t ht x y).trans ?_⟩
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le ht] at hτ
  simp only [h τ hτ.1]

/-- The equation of the tangent flow reads the path only from the level `s` on. -/
private theorem isTangentFlow_congr {p p' : ℝ → B.Fld} {s : ℝ} {U : ℝ → B.Mat} (h : ∀ t, s ≤ t → p t = p' t) (hU : B.IsTangentFlow p s U) : B.IsTangentFlow p' s U := by
  refine isTangentFlow_iff.2 (solves_congr (fun t ht => ?_) (isTangentFlow_iff.1 hU))
  simp only [coeff, h t ht]

/-- `v ↦ c (A v)(x)` as a continuous linear function. -/
private noncomputable def rowLin {X : Type} [Fintype X] (c : ℝ) (A : Matrix X X ℝ) (x : X) : (X → ℝ) →L[ℝ] ℝ :=
  c • ∑ y, A x y • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) y

private theorem rowLin_apply {X : Type} [Fintype X] (c : ℝ) (A : Matrix X X ℝ) (x : X) (v : X → ℝ) : rowLin c A x v = c * (A *ᵥ v) x := by
  simp only [rowLin, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.mulVec, dotProduct]

/-- `k ↦ u_t(k)(x)` as a continuous linear function. -/
private noncomputable def uLin (B : LowerBlock) (t : ℝ) (x : TorusSite B.N) : B.Fld →L[ℝ] ℝ := rowLin (B.d t)⁻¹ (B.mat (B.symF t)) x

private theorem uLin_apply (t : ℝ) (x : TorusSite B.N) (k : B.Fld) : uLin B t x k = B.u t k x := rowLin_apply _ _ _ _

end LowerTangent

open LowerTangent Reversible.Wiener

/-- **The push formula** (`Phi44Eps.PushFormula.Stmt`, e.lower.push, line 8913). -/
theorem pushFormula : Phi44Eps.PushFormula.Stmt := by
  intro B hε0 hε1 hg hr s t hst k Ω _ P φ H hch T hT x q
  have hε := hε0.le
  have hs := B.len_pos hr s
  have hdt : B.d t ≠ 0 := (FreeField.cutMass_pos (ε := B.ε) (by linarith) (B.len_pos hr t)).ne'
  have hmem := len_mem hr hst
  choose F hF _ using fun (k : B.Fld) (z : WienerPath (TorusSite B.N)) => observationChainUnique B.N B.ε B.g B.lam (B.len s) hε hε1 hg hs (pathOf z) (continuous_pathOf z) k
  let f : B.Fld → ℝ := fun k => B.σ t * uLin B t x k ^ 3
  have hf : ContDiff ℝ 1 f := contDiff_const.mul ((uLin B t x).contDiff.pow 3)
  obtain ⟨C, hC, h0, h1⟩ := cube_bounds (B.σ t) (uLin B t x)
  have key (k : B.Fld) := mean_hasFDerivAt hε hε1 hg hs hmem hF hf hC h0 h1 k
  obtain ⟨Z, hZ, hZl, hZe⟩ := ae_solution hε hε1 hg hs (hF k) hch
  intro M Y
  have hM : M = fun k => ∫ x, f x ∂torusObsLaw B.N B.ε B.g B.lam (B.len t) (.ofReal (B.len s)) k := by
    funext k'
    simp only [M, f, uLin_apply]
    rfl
  -- the derivative along the path of `ω`
  have hY : ∀ᵐ ω ∂P, (fderiv ℝ f (F k (Z ω) (B.len t))).comp (fderiv ℝ (fun k => F k (Z ω) (B.len t)) k) q = 3 * Y ω := by
    filter_upwards [hZe, hT] with ω h2 h3
    have h4 : B.IsTangentFlow (fun t => F k (Z ω) (B.len t)) s (T ω) := isTangentFlow_congr (fun t ht => h2 _ (len_mem hr ht)) h3
    have h5 := (flow_hasFDerivAt hε hε1 hg hr (continuous_pathOf (Z ω)) (V := fun k => F k (Z ω)) (fun k => hF k (Z ω)) h4 hst).fderiv
    have h6 : F k (Z ω) (B.len t) = B.path H ω t := (h2 _ hmem).symm
    have hd : (B.d t)⁻¹ * (B.d t / B.d s) = (B.d s)⁻¹ := by
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hdt, one_mul]
    have h7 : uLin B t x (((B.d t / B.d s) • T ω t) *ᵥ q) = ((B.mat (B.symF t) * T ω t) *ᵥ ((B.d s)⁻¹ • q)) x := by
      rw [uLin_apply, LowerBlock.u, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, hd, Matrix.mulVec_mulVec, Matrix.mulVec_smul]
    rw [h5, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, (hasFDerivAt_cube (B.σ t) (uLin B t x) _).fderiv, smul_apply, h7, h6,
      uLin_apply, smul_eq_mul]
    simp only [Y]
    ring
  have hi : Integrable (fun z => (fderiv ℝ f (F k z (B.len t))).comp (fderiv ℝ (fun k => F k z (B.len t)) k) q) (P.map Z) := by
    rw [hZl]
    exact (key k).1.apply_continuousLinearMap q
  refine ⟨hM ▸ fun k' => (key k').2.differentiableAt, ?_, ?_⟩
  · have h2 := ((hi.comp_aemeasurable hZ).congr hY).const_mul (1 / 3)
    refine h2.congr (ae_of_all _ fun ω => ?_)
    simp only
    ring
  · rw [hM, (key k).2.fderiv, ContinuousLinearMap.integral_apply (key k).1, ← hZl, integral_map hZ hi.aestronglyMeasurable, integral_congr_ae hY, integral_const_mul]

end Phi44Eps.Proofs
