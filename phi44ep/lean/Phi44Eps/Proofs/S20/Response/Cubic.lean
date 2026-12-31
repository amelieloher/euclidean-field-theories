module

public import Phi44Eps.Proofs.S20.Identity.Tame
public import Phi44Eps.Proofs.S20.Response.Inputs
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S20.Identity.Mean
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Response.Moments
import Phi44Eps.Proofs.S20.Response.Pathwise
import Phi44Eps.Proofs.S20.Response.Response
import Phi44Eps.Proofs.S20.Smoothing.Translation
import Phi44Eps.Proofs.S20.Tangent.Flow
import Phi44Eps.Proofs.S20.Tangent.Push
import Phi44Eps.Proofs.S9.ChainExists.Existence

/-!
# The gradient of the mean of the cubic function

Paper `paper/phi44eps.tex`, the proof of Lemma 20.13 (line 9203). `cubic B a t` is `Φ = ∑ₓ a(x) σ_t u_t(x)³`. As in e.lower.push, the derivative of `E[Φ | h_s = k]` in the direction `(α d_s e^{r_s²Δ})^{1/2} v` is a mean of the square, and Lemma 20.7
bounds it. So `|(α d_s e^{r_s²Δ})^{1/2} Φ_s'|² ≤ 9 (α/d_s) (8 E⁴ ε (e^{-α(t-s)} + ε))² ∑ₓ a(x)² ρ_s(x)^{20}` (`gradient_le`).
-/

public section

open MeasureTheory Finset
open scoped Matrix

namespace Phi44Eps.Proofs.ResponseSquare

variable {B : LowerBlock} {E : ℝ}

/-- `Φ = ∑ₓ a(x) σ_t u_t(x)³` as a function of `h_t` (line 9203). -/
@[expose] noncomputable def cubic (B : LowerBlock) (a : B.Fld) (t : ℝ) (k : B.Fld) : ℝ := ∑ x, a x * (B.σ t * B.u t k x ^ 3)

/-- One term of `Φ` is in the class of functions that are differentiated twice. -/
theorem isTame_cube (t : ℝ) (x : TorusSite B.N) : LowerIdentity.IsTame fun k : B.Fld => B.σ t * B.u t k x ^ 3 := by
  let L : B.Fld →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TorusSite B.N => ℝ) x).comp ((B.d t)⁻¹ • (Matrix.toLin' (B.mat (B.symF t))).toContinuousLinearMap)
  have hL (k : B.Fld) : B.u t k x = L k := rfl
  simp only [hL, pow_succ, pow_zero, one_mul]
  exact (((LowerIdentity.isTame_clm L).mul (LowerIdentity.isTame_clm L)).mul (LowerIdentity.isTame_clm L)).const_mul _

theorem isTrialFunction_cubic (a : B.Fld) (t : ℝ) : IsTrialFunction (cubic B a t) :=
  (LowerIdentity.isTame_sum univ fun x _ => (isTame_cube t x).const_mul (a x)).isTrialFunction

theorem integrable_cube (h : Inputs B E) (s t : ℝ) (k : B.Fld) (x : TorusSite B.N) : Integrable (fun k' : B.Fld => B.σ t * B.u t k' x ^ 3) (B.stepLaw s t k) := by
  have hT := isTame_cube (B := B) t x
  have hc := hT.continuous
  obtain ⟨C, m, hT⟩ := hT
  exact LowerIdentity.integrable_obsLaw h.param.1 _ _ k hc.measurable hT.growth

theorem integral_cubic (h : Inputs B E) (a : B.Fld) (s t : ℝ) (k : B.Fld) : ∫ k', cubic B a t k' ∂B.stepLaw s t k = ∑ x, a x * ∫ k', B.σ t * B.u t k' x ^ 3 ∂B.stepLaw s t k := by
  unfold cubic
  rw [integral_finsetSum _ fun x _ => (integrable_cube h s t k x).const_mul (a x)]
  exact sum_congr rfl fun x _ => integral_const_mul _ _

/-! ### The matrix of the noise -/

private theorem noise_eq (B : LowerBlock) (s : ℝ) : chainNoiseMatrix B.N B.ε B.r₀ s = √(B.α * B.d s) • Matrix.circulant (torusHeatKernel B.N (B.len s ^ 2 / 2)) := rfl

private theorem noise_transpose (B : LowerBlock) (s : ℝ) : (chainNoiseMatrix B.N B.ε B.r₀ s)ᵀ = chainNoiseMatrix B.N B.ε B.r₀ s := by
  ext x y
  have h : torusHeatKernel B.N (B.len s ^ 2 / 2) (y - x) = torusHeatKernel B.N (B.len s ^ 2 / 2) (x - y) := by
    rw [← neg_sub x y]
    exact ((torusFunctionalCalculus B.N).2.2.1 _).2 _
  rw [Matrix.transpose_apply, noise_eq, Matrix.smul_apply, Matrix.smul_apply, Matrix.circulant_apply, Matrix.circulant_apply, h]

private theorem sqNorm_smul (c : ℝ) (v : B.Fld) : √(sqNorm (c • v)) = |c| * √(sqNorm v) := by
  have h : sqNorm (c • v) = c ^ 2 * sqNorm v := by
    simp only [sqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, mul_sum]
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

private theorem noise_norm_le (B : LowerBlock) (s : ℝ) (v : B.Fld) : √(sqNorm (chainNoiseMatrix B.N B.ε B.r₀ s *ᵥ v)) ≤ √(B.α * B.d s) * √(sqNorm v) := by
  have h0 : ∀ x, 0 ≤ torusHeatKernel B.N (B.len s ^ 2 / 2) x := Kernels.torusHeatKernel_nonneg B.N (by positivity)
  have h1 : ∑ x, |torusHeatKernel B.N (B.len s ^ 2 / 2) x| = 1 := (sum_congr rfl fun x _ => abs_of_nonneg (h0 x)).trans (Kernels.sum_torusHeatKernel B.N _)
  have h2 := LowerSmoothing.conv_norm_le (torusHeatKernel B.N (B.len s ^ 2 / 2)) v
  rw [h1, one_mul] at h2
  rw [noise_eq, Matrix.smul_mulVec, sqNorm_smul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)

/-! ### The gradient -/

/-- The derivative of `E[Φ | h_s = k]` in a direction `q`, from e.lower.push and Lemma 20.7. -/
private theorem abs_fderiv_le (h : Inputs B E) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ B.last) (a k q : B.Fld) :
    |fderiv ℝ (fun k => ∫ k', cubic B a t k' ∂B.stepLaw s t k) k q| ≤
      3 * (8 * E ^ 4 * B.ε * (Real.exp (-(B.α * (t - s))) + B.ε) * √(∑ x, a x ^ 2 * B.ρ s k x ^ 20) * √(sqNorm ((B.d s)⁻¹ • q))) := by
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 B.N B.ε B.g B.lam _ k h.ε_pos.le h.ε_le h.param (isChainBase h s k)
  have hex (ω : Ω) : ∃ U : ℝ → B.Mat, ContinuousOn (B.path H ω) (Set.Ici s) → B.IsTangentFlow (B.path H ω) s U := by
    by_cases hc : ContinuousOn (B.path H ω) (Set.Ici s)
    · obtain ⟨U, hU, -⟩ := (tangentFlow B h.ε_pos.le h.ε_le h.param h.r_pos s).1 _ hc
      exact ⟨U, fun _ => hU⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose T hT' using hex
  have hT : ∀ᵐ ω ∂P, B.IsTangentFlow (B.path H ω) s (T ω) := (ae_continuousOn_path h hch).mono fun ω hω => hT' ω hω
  have hpush (x : TorusSite B.N) := pushFormula B h.ε_pos h.ε_le h.param h.r_pos s t hst k Ω P φ H hch T hT x q
  obtain ⟨hi, hb⟩ := response_le h hs hst ht k a ((B.d s)⁻¹ • q) hch hT
  obtain ⟨hσ, -⟩ := h.square t ⟨hs.trans hst, ht⟩
  set Y : TorusSite B.N → Ω → ℝ := fun x ω => B.σ t * B.u t (B.path H ω t) x ^ 2 * ((B.mat (B.symF t) * T ω t) *ᵥ ((B.d s)⁻¹ • q)) x with hY
  have hYi (x : TorusSite B.N) : Integrable (Y x) P := (hpush x).2.1
  have h1 : HasFDerivAt (fun k => ∫ k', cubic B a t k' ∂B.stepLaw s t k) (∑ x, a x • fderiv ℝ (fun k => ∫ k', B.σ t * B.u t k' x ^ 3 ∂B.stepLaw s t k) k) k := by
    simp only [integral_cubic h]
    exact HasFDerivAt.fun_sum fun x _ => ((hpush x).1 k).hasFDerivAt.const_mul (a x)
  have h2 : fderiv ℝ (fun k => ∫ k', cubic B a t k' ∂B.stepLaw s t k) k q = 3 * ∫ ω, ∑ x, a x * Y x ω ∂P := by
    rw [h1.fderiv, _root_.sum_apply, integral_finsetSum _ fun x _ => (hYi x).const_mul (a x), mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [smul_apply, smul_eq_mul, integral_const_mul]
    refine (congrArg (a x * ·) (hpush x).2.2).trans ?_
    simp only [hY]
    ring
  rw [h2, abs_mul, abs_of_pos (three_pos : (0 : ℝ) < 3)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hb) three_pos.le
  refine (abs_integral_le_integral_abs).trans (integral_mono (integrable_finsetSum _ fun x _ => (hYi x).const_mul (a x)).abs hi fun ω => ?_)
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => ?_)
  rw [abs_mul, hY, abs_mul, abs_of_nonneg (mul_nonneg hσ (sq_nonneg _)), mul_assoc (|a x|)]

/-- **The rate of the quadratic variation** (line 9209). -/
theorem gradient_le (h : Inputs B E) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ B.last) (a k : B.Fld) :
    sqNorm (chainNoiseMatrix B.N B.ε B.r₀ s *ᵥ spinGradient (fun k => ∫ k', cubic B a t k' ∂B.stepLaw s t k) k) ≤
      9 * (B.α * (B.d s)⁻¹) * (8 * E ^ 4 * B.ε * (Real.exp (-(B.α * (t - s))) + B.ε)) ^ 2 * ∑ x, a x ^ 2 * B.ρ s k x ^ 20 := by
  have hE : 0 ≤ E := zero_le_one.trans h.one_le
  have hε := h.ε_pos.le
  have hα := LowerKernel.alpha_bounds h.ε_pos h.ε_le
  have hd := LowerKernel.d_pos h.ε_pos h.ε_le h.r_pos s
  set M : B.Fld → ℝ := fun k => ∫ k', cubic B a t k' ∂B.stepLaw s t k with hM
  set A := chainNoiseMatrix B.N B.ε B.r₀ s with hA
  set y := A *ᵥ spinGradient M k with hy
  set S := ∑ x, a x ^ 2 * B.ρ s k x ^ 20 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans (one_le_rho h s k x)) _)
  set R := 8 * E ^ 4 * B.ε * (Real.exp (-(B.α * (t - s))) + B.ε) with hR
  have hR0 : 0 ≤ R := by positivity
  -- `|y|²` is the derivative in the direction `A y`
  have h1 : sqNorm y = fderiv ℝ M k (A *ᵥ y) := by
    have e1 : sqNorm y = (A *ᵥ y) ⬝ᵥ spinGradient M k := by
      calc sqNorm y = y ⬝ᵥ (A *ᵥ spinGradient M k) := sum_congr rfl fun x _ => sq (y x)
        _ = (y ᵥ* A) ⬝ᵥ spinGradient M k := Matrix.dotProduct_mulVec _ _ _
        _ = _ := by rw [← Matrix.vecMul_transpose, hA, noise_transpose]
    have e2 : A *ᵥ y = ∑ z, (A *ᵥ y) z • (Pi.single z 1 : B.Fld) := by
      funext x
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e1]
    conv_rhs => rw [e2, map_sum]
    exact sum_congr rfl fun z _ => by rw [map_smul, smul_eq_mul]; rfl
  have h2 := abs_fderiv_le h hs hst ht a k (A *ᵥ y)
  have h3 : √(sqNorm ((B.d s)⁻¹ • (A *ᵥ y))) ≤ (B.d s)⁻¹ * (√(B.α * B.d s) * √(sqNorm y)) := by
    rw [sqNorm_smul, abs_of_pos (inv_pos.2 hd)]
    exact mul_le_mul_of_nonneg_left (noise_norm_le B s y) (inv_pos.2 hd).le
  set c := 3 * (R * √S * ((B.d s)⁻¹ * √(B.α * B.d s))) with hc
  have hc0 : 0 ≤ c := by positivity
  have h4 : √(sqNorm y) ^ 2 ≤ c * √(sqNorm y) := by
    rw [Real.sq_sqrt (sqNorm_nonneg y)]
    calc sqNorm y ≤ 3 * (R * √S * √(sqNorm ((B.d s)⁻¹ • (A *ᵥ y)))) := h1.trans_le ((le_abs_self _).trans h2)
      _ ≤ 3 * (R * √S * ((B.d s)⁻¹ * (√(B.α * B.d s) * √(sqNorm y)))) := by gcongr
      _ = _ := by rw [hc]; ring
  have h5 : √(sqNorm y) ≤ c := by
    rcases (Real.sqrt_nonneg (sqNorm y)).eq_or_lt with h0 | h0
    · rw [← h0]
      exact hc0
    · rw [sq] at h4
      exact le_of_mul_le_mul_right h4 h0
  calc sqNorm y = √(sqNorm y) ^ 2 := (Real.sq_sqrt (sqNorm_nonneg y)).symm
    _ ≤ c ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 2
    _ = 9 * (R ^ 2 * √S ^ 2 * ((B.d s)⁻¹ ^ 2 * √(B.α * B.d s) ^ 2)) := by rw [hc]; ring
    _ = _ := by
      rw [Real.sq_sqrt hS0, Real.sq_sqrt (mul_nonneg (by linarith) hd.le)]
      field_simp

end Phi44Eps.Proofs.ResponseSquare
