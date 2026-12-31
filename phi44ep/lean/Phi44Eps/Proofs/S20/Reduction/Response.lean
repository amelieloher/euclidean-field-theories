module

public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Tangent.Expansion
import Phi44Eps.Proofs.S9.Tangent.Response

/-!
# The coefficient `β_{s,t}` is continuous

Paper `paper/phi44eps.tex`, line 9070. `β_{s,t}(x) = ∑_y (𝒦_{s,t} Θ_s)(x,y)` is a function of `h_s = k`. With the response `R_s(k) = α d_s e^{r_s²Δ} G_s(k)` of Section 9 we have
`α 𝒦_{s,t} Θ_s(k) = f_t 𝒰⁰_{s,t} (R_s(0) - R_s(k))`, so `β_{s,t}` is continuous in `(s,t,k)`. The proofs of e.lower.reduced use this for the time integrals and for the conditional means.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.LowerReduction

open LowerTangent

variable {B : LowerBlock}

/-- `α d_s e^{r_s²Δ} G_s(k)` as a product of matrices. -/
private theorem response_eq (s : ℝ) (k : B.Fld) :
    chainResponse B.N B.ε B.g B.lam (B.len s) k = B.α • (B.mat (B.symHeat s) * (B.d s • (Matrix.of (fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len s) k)) : B.Mat))) := by
  ext x y
  have h1 (z : TorusSite B.N) : B.op (B.symHeat s) z = torusSmoothingKernel B.N (B.len s) z := by
    simp only [LowerBlock.op, torusSmoothingKernel, torusHeatKernel]
    congr 1
    funext X
    rw [LowerBlock.symHeat, neg_mul]
  simp only [chainResponse, Matrix.smul_apply, Matrix.mul_apply, LowerBlock.mat, Matrix.circulant_apply, h1, smul_eq_mul, Finset.mul_sum, LowerBlock.α, LowerBlock.d, Matrix.of_apply]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- `α 𝒦_{s,t} Θ_s(k) = f_t 𝒰⁰_{s,t} (R_s(0) - R_s(k))`. -/
private theorem ker_theta_eq (s t : ℝ) (k : B.Fld) :
    B.α • (B.mat (B.symKer s t) * B.theta s k) = B.mat (B.symF t * B.symU s t) * (chainResponse B.N B.ε B.g B.lam (B.len s) 0 - chainResponse B.N B.ε B.g B.lam (B.len s) k) := by
  have h1 : B.theta s k = B.d s • (Matrix.of (fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len s) 0)) : B.Mat) - B.d s • (Matrix.of (fieldCov (torusCutLaw B.N B.ε B.g B.lam (B.len s) k)) : B.Mat) := by
    ext x y
    simp only [LowerBlock.theta, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_sub]
  have h2 : B.mat (B.symKer s t) = B.mat (B.symF t * B.symU s t) * B.mat (B.symHeat s) := (mat_mul _ _).symm
  rw [response_eq, response_eq, h1, h2]
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc, smul_sub]

section

variable (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀)

include hε hε1 hr

private theorem continuous_symbol {X : ℝ} (hX : 0 ≤ X) : Continuous fun z : ℝ × ℝ => (B.symF z.2 * B.symU z.1 z.2) X := by
  have hα := LowerKernel.alpha_bounds hε hε1
  have hα' : 0 ≤ alphaExp B.ε / 2 := by
    have : B.α = alphaExp B.ε := rfl
    linarith [hα.1]
  have hD : Continuous fun t => B.symD t X := continuous_iff_continuousAt.2 fun t => (LowerKernel.hasDerivAt_symD hε hε1 hr t hX).continuousAt
  have hG : Continuous fun t => B.symG t X := continuous_iff_continuousAt.2 fun t => (LowerKernel.hasDerivAt_symG hε hε1 hr t hX).continuousAt
  have hl : Continuous B.len := continuous_const.mul (Real.continuous_exp.comp continuous_neg)
  have hF : Continuous fun t => B.symF t X := by
    have hb : Continuous bump := Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id)
    have h1 : Continuous fun t => (B.Ξ * B.len t) ^ 2 * X := ((continuous_const.mul hl).pow 2).mul continuous_const
    simp only [LowerBlock.symF, cubicProfile]
    exact ((Real.continuous_exp.comp ((Real.continuous_rpow_const hα').comp h1).neg).mul (continuous_const.sub (hb.comp (continuous_const.mul h1)))).mul (hb.comp (h1.div_const _))
  simp only [Pi.mul_apply, LowerBlock.symU]
  exact (hF.comp continuous_snd).mul (((Real.continuous_exp.comp (continuous_const.mul (continuous_snd.sub continuous_fst)).neg).mul
    (continuous_const.add (hD.comp continuous_snd))).mul (hG.comp continuous_fst))

private theorem continuous_mat : Continuous fun z : ℝ × ℝ => B.mat (B.symF z.2 * B.symU z.1 z.2) := by
  refine continuous_pi fun x => continuous_pi fun y => ?_
  simp only [LowerBlock.mat, Matrix.circulant_apply, LowerBlock.op, torusLaplaceKernel]
  exact continuous_const.mul (continuous_finsetSum _ fun k _ => (continuous_symbol hε hε1 hr (Fourier.lapSymbol_nonneg _)).mul continuous_const)

omit hr in
/-- `β_{s,t}(x) = α⁻¹ ∑_{y,z} (f_t 𝒰⁰_{s,t})(x,z) (R_s(0) - R_s(k))(z,y)`. -/
private theorem responseRow_eq (s t : ℝ) (k : B.Fld) (x : TorusSite B.N) :
    B.responseRow s t k x = B.α⁻¹ * ∑ y, ∑ w, B.mat (B.symF t * B.symU s t) x w * (chainResponse B.N B.ε B.g B.lam (B.len s) 0 w y - chainResponse B.N B.ε B.g B.lam (B.len s) k w y) := by
  have hα : B.α ≠ 0 := by have := (LowerKernel.alpha_bounds hε hε1).1; positivity
  have h (y : TorusSite B.N) : ∑ w, B.mat (B.symF t * B.symU s t) x w * (chainResponse B.N B.ε B.g B.lam (B.len s) 0 w y - chainResponse B.N B.ε B.g B.lam (B.len s) k w y) =
      B.α * (B.mat (B.symKer s t) * B.theta s k) x y := by
    have h1 := congrFun (congrFun (ker_theta_eq (B := B) s t k) x) y
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at h1
    exact h1.symm
  simp only [h, ← Finset.mul_sum]
  rw [inv_mul_cancel_left₀ hα]
  rfl

private theorem continuous_mat_entry (x w : TorusSite B.N) : Continuous fun z : ℝ × ℝ => B.mat (B.symF z.2 * B.symU z.1 z.2) x w :=
  (continuous_apply w).comp ((continuous_apply x).comp (continuous_mat hε hε1 hr))

private theorem continuous_response_entry (hg : IsFerroParam B.g (-B.lam)) (w y : TorusSite B.N) : Continuous fun z : ℝ × B.Fld => chainResponse B.N B.ε B.g B.lam (B.len z.1) z.2 w y := by
  have hR : Continuous fun z : ℝ × B.Fld => chainResponse B.N B.ε B.g B.lam (B.len z.1) z.2 := SourceTangent.continuous_response (R := B.r₀) hε.le hε1 hg hr
  exact (continuous_apply y).comp ((continuous_apply w).comp hR)

/-- **`β_{s,t}(x)` is continuous in `(s,t,h_s)`.** -/
theorem continuous_responseRow (hg : IsFerroParam B.g (-B.lam)) (x : TorusSite B.N) : Continuous fun z : ℝ × ℝ × B.Fld => B.responseRow z.1 z.2.1 z.2.2 x := by
  simp only [responseRow_eq hε hε1]
  refine continuous_const.mul (continuous_finsetSum _ fun y _ => continuous_finsetSum _ fun w _ => ?_)
  have h1 : Continuous fun z : ℝ × ℝ × B.Fld => (z.1, z.2.1) := by fun_prop
  have h2 : Continuous fun z : ℝ × ℝ × B.Fld => (z.1, (0 : B.Fld)) := by fun_prop
  have h3 : Continuous fun z : ℝ × ℝ × B.Fld => (z.1, z.2.2) := by fun_prop
  exact ((continuous_mat_entry hε hε1 hr x w).comp h1).mul (((continuous_response_entry hε hε1 hr hg w y).comp h2).sub ((continuous_response_entry hε hε1 hr hg w y).comp h3))

/-- `s ↦ β_{s,t}(x)` along a continuous path of the observations. -/
theorem continuousOn_responseRow (hg : IsFerroParam B.g (-B.lam)) {p : ℝ → B.Fld} {I : Set ℝ} (hp : ContinuousOn p I) (t : ℝ) (x : TorusSite B.N) : ContinuousOn (fun s => B.responseRow s t (p s) x) I := by
  have h1 : ContinuousOn (fun s => ((s, t, p s) : ℝ × ℝ × B.Fld)) I := continuousOn_id.prodMk (continuousOn_const.prodMk hp)
  have h2 := (continuous_responseRow hε hε1 hr hg x).comp_continuousOn h1
  simpa only [Function.comp_def] using h2

/-- The bound of `|β_{s,t}(x)|` by a continuous function of `(s,t)`. -/
private theorem abs_responseRow_le (hg : IsFerroParam B.g (-B.lam)) (s t : ℝ) (k : B.Fld) (x : TorusSite B.N) :
    |B.responseRow s t k x| ≤ B.α⁻¹ * ∑ y, ∑ w, |B.mat (B.symF t * B.symU s t) x w| * chainResponse B.N B.ε B.g B.lam (B.len s) 0 w y := by
  have hα : 0 < B.α := by have := (LowerKernel.alpha_bounds hε hε1).1; positivity
  rw [responseRow_eq hε hε1, abs_mul, abs_of_pos (inv_pos.2 hα)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)))
    (inv_pos.2 hα).le
  have h3 := SourceTangent.response_nonneg hε.le hε1 hg (B.len_pos hr s) k w y
  have h4 := SourceTangent.response_le hε.le hε1 hg (B.len_pos hr s) k w y
  rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h4)]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

/-- `β_{s,t}` is bounded, for all values of `h_s`, for `s` and `t` in a compact interval. This is qualitative: it is used for integrability only. -/
theorem exists_responseRow_bound (hg : IsFerroParam B.g (-B.lam)) (T : ℝ) (x : TorusSite B.N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ k : B.Fld, |B.responseRow s t k x| ≤ K := by
  have hf : Continuous fun z : ℝ × ℝ => B.α⁻¹ * ∑ y, ∑ w, |B.mat (B.symF z.2 * B.symU z.1 z.2) x w| * chainResponse B.N B.ε B.g B.lam (B.len z.1) 0 w y := by
    refine continuous_const.mul (continuous_finsetSum _ fun y _ => continuous_finsetSum _ fun w _ => ?_)
    have h2 : Continuous fun z : ℝ × ℝ => (z.1, (0 : B.Fld)) := by fun_prop
    exact (continuous_mat_entry hε hε1 hr x w).abs.mul ((continuous_response_entry hε hε1 hr hg w y).comp h2)
  have hc : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨|K|, abs_nonneg _, fun s hs t ht k => (abs_responseRow_le hε hε1 hr hg s t k x).trans ?_⟩
  exact (le_abs_self _).trans ((hK (s, t) ⟨hs, ht⟩).trans (le_abs_self K))

end

end Phi44Eps.Proofs.LowerReduction
