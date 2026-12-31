module

public import Phi44Eps.Proofs.S20.Reduction.Inputs
import Phi44Eps.Proofs.S20.Free.Pathwise
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Reduction.Norms
import Phi44Eps.Proofs.S20.Reduction.Response
import Phi44Eps.Proofs.S20.Tangent.Expansion
import Phi44Eps.Proofs.S20.Weights.Covariance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The expansion along one path

Paper `paper/phi44eps.tex`, Step 1 of the proof of Lemma 20.11, lines 9046–9068. For a continuous path `p` of the observations, the tangent flow `U` along it, and fixed functions `b`, `v`, the expansion e.lower.duhamel is used twice: with `f_t`, and
once more without `f_t`, for `U_s d_0⁻¹ D_0 v - v`. The result (`pathwise_le`) is

`∑ₓ b(x) (f_t U_t d_0⁻¹ D_0 v)(x) = -α ∫₀ᵗ ∑ₓ b(x) v(x) β_{s,t}(x) ds + error`,

with an error in terms of `X_s = (∑ₓ b(x)² ρ_s(x)^{32})^{1/2}` (`weightNorm`). The mean of the error is taken in `Reduction/Given.lean`.
-/

public section

open MeasureTheory Finset
open scoped Matrix

namespace Phi44Eps.Proofs.LowerReduction

variable {B : LowerBlock}

/-- `X_s = (∑ₓ b(x)² ρ_s(x)^{32})^{1/2}` along the path `p`. -/
@[expose] noncomputable def weightNorm (B : LowerBlock) (b : B.Fld) (p : ℝ → B.Fld) (s : ℝ) : ℝ := √(∑ x, b x ^ 2 * B.ρ s (p s) x ^ 32)

theorem weightNorm_nonneg (b : B.Fld) (p : ℝ → B.Fld) (s : ℝ) : 0 ≤ weightNorm B b p s := Real.sqrt_nonneg _

theorem continuousOn_weightNorm (hr : 0 < B.r₀) {p : ℝ → B.Fld} {I : Set ℝ} (hp : ContinuousOn p I) (b : B.Fld) : ContinuousOn (weightNorm B b p) I :=
  (continuousOn_finsetSum _ fun x _ => continuousOn_const.mul ((LowerFree.continuousOn_rho hr hp x).pow 32)).sqrt

/-! ### Matrices -/

/-- The Cauchy–Schwarz inequality for a matrix. -/
private theorem pairing_le (b w : B.Fld) (M : B.Mat) : ∑ x, |b x| * |(M *ᵥ w) x| ≤ √(∑ y, (∑ x, |b x| * |M x y|) ^ 2) * √(sqNorm w) := by
  calc ∑ x, |b x| * |(M *ᵥ w) x| ≤ ∑ x, ∑ y, |b x| * |M x y| * |w y| := by
        refine sum_le_sum fun x _ => ?_
        simp only [mul_assoc, ← mul_sum]
        exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun y _ => abs_mul _ _)) (abs_nonneg _)
    _ = ∑ y, (∑ x, |b x| * |M x y|) * |w y| := by
        rw [sum_comm]
        exact sum_congr rfl fun y _ => (sum_mul _ _ _).symm
    _ ≤ _ := (le_abs_self _).trans (abs_sum_mul_le (fun y => ∑ x, |b x| * |M x y|) fun y => |w y|)
    _ = _ := by rw [nrm_abs]; rfl

private theorem abs_pairing_le (b w : B.Fld) : |∑ x, b x * w x| ≤ ∑ x, |b x| * |w x| := (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => abs_mul _ _)

/-- A formula for the entries of a matrix, applied to a function. -/
private theorem mulVec_integral {s t : ℝ} (ht : s ≤ t) {V A : B.Mat} {Q : ℝ → B.Mat} {a : ℝ} (hQ : ∀ x y, ContinuousOn (fun τ => Q τ x y) (Set.Icc s t))
    (h : ∀ x y, V x y = A x y - a * ∫ τ in s..t, Q τ x y) (v : B.Fld) (x : TorusSite B.N) :
    ContinuousOn (fun τ => (Q τ *ᵥ v) x) (Set.Icc s t) ∧ (V *ᵥ v) x = (A *ᵥ v) x - a * ∫ τ in s..t, (Q τ *ᵥ v) x := by
  refine ⟨continuousOn_finsetSum _ fun y _ => (hQ x y).mul continuousOn_const, ?_⟩
  have e : ∫ τ in s..t, ∑ y, Q τ x y * v y = ∑ y, ∫ τ in s..t, Q τ x y * v y :=
    intervalIntegral.integral_finsetSum fun y _ => ((hQ x y).mul (continuousOn_const (c := v y))).intervalIntegrable_of_Icc ht
  change ∑ y, V x y * v y = ∑ y, A x y * v y - a * ∫ τ in s..t, ∑ y, Q τ x y * v y
  rw [e, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [h x y, intervalIntegral.integral_mul_const]
  ring

/-- The expansion with `f_t`, with the continuity of the integrand. -/
private theorem expansion_F (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) {p : ℝ → B.Fld} (hp : ContinuousOn p (Set.Ici 0)) {U : ℝ → B.Mat}
    (hU : B.IsTangentFlow p 0 U) {t : ℝ} (ht : 0 ≤ t) :
    (∀ x y, ContinuousOn (fun τ => (B.mat (B.symKer τ t) * (B.theta τ (p τ) + B.thetaFree τ) * U τ) x y) (Set.Icc 0 t)) ∧
    ∀ x y, (B.mat (B.symF t) * U t) x y = B.mat (B.symF t * B.symU 0 t) x y - B.α * ∫ τ in (0 : ℝ)..t, (B.mat (B.symKer τ t) * (B.theta τ (p τ) + B.thetaFree τ) * U τ) x y := by
  obtain ⟨hc, -⟩ := LowerTangent.expansion hε hε1 hg hr hp hU ht
  refine ⟨fun x y => ?_, fun x y => (tangentFlowExpansion B hε hε1 hg hr 0 p hp U hU t ht x y).1⟩
  refine (continuousOn_finsetSum univ fun z _ => (continuousOn_const (c := B.mat (B.symF t) x z)).mul (hc z y)).congr fun τ _ => ?_
  have h2 : B.mat (B.symKer τ t) = B.mat (B.symF t) * B.mat (B.symU τ t * B.symHeat τ) := by
    rw [LowerTangent.mat_mul]
    exact LowerTangent.mat_congr fun X _ => by simp only [LowerBlock.symKer, Pi.mul_apply, mul_assoc]
  change (B.mat (B.symKer τ t) * (B.theta τ (p τ) + B.thetaFree τ) * U τ) x y = _
  rw [h2, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply, ← Matrix.mul_assoc]
  rfl

/-! ### The integrand -/

section Step

variable {E : ℝ} (hI : Inputs B E) {p : ℝ → B.Fld} (hp : ContinuousOn p (Set.Ici 0)) {U : ℝ → B.Mat} (hU : B.IsTangentFlow p 0 U) (b v : B.Fld)

/-- `c(y) = ∑ₓ |b(x)| |𝒦_{s,t}(Θ_s + Θ_s⁰)|(x,y)`. -/
private noncomputable def carried (B : LowerBlock) (b k : B.Fld) (s t : ℝ) : B.Fld := fun y => ∑ x, |b x| * |(B.mat (B.symKer s t) * (B.theta s k + B.thetaFree s)) x y|

include hI

private theorem carried_le {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ B.last) :
    √(sqNorm (carried B b (p s) s t)) ≤ E * B.ε * Real.exp (-(B.α * (t - s))) * (2 * weightNorm B b p s) := by
  have hE := one_pos.trans_le hI.one_le
  have hε := hI.ε_pos
  have h := hI.first s s t h0 le_rfl hst ht (fun x => |b x|) (p s) (p s) fun x => abs_nonneg _
  simp only [sq_abs, ← two_mul] at h
  have h1 : sqNorm (carried B b (p s) s t) ≤ (E * B.ε * Real.exp (-(B.α * (t - s))) * (2 * weightNorm B b p s)) ^ 2 := by
    refine (sum_le_sum fun y _ => le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (MovingWeights.one_le_rho hI.r_pos s (p s) y))).trans (h.trans ?_)
    have h2 : 0 ≤ ∑ x, b x ^ 2 * B.ρ s (p s) x ^ 32 := sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (Even.pow_nonneg (by decide) _)
    have h3 : ∑ x, b x ^ 2 * (2 * B.ρ s (p s) x ^ 32) = 2 * ∑ x, b x ^ 2 * B.ρ s (p s) x ^ 32 := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => mul_left_comm _ _ _
    rw [h3, mul_pow _ (2 * weightNorm B b p s), mul_pow 2, weightNorm, Real.sq_sqrt h2]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  exact Real.sqrt_le_iff.2 ⟨mul_nonneg (by positivity) (mul_nonneg zero_le_two (weightNorm_nonneg _ _ _)), h1⟩

private theorem carried_second_le {τ s t : ℝ} (hτ : 0 ≤ τ) (hτs : τ ≤ s) (hst : s ≤ t) (ht : t ≤ B.last) :
    √(∑ z, (∑ y, carried B b (p s) s t y * |(B.mat (B.symU τ s * B.symHeat τ) * (B.theta τ (p τ) + B.thetaFree τ)) y z|) ^ 2) ≤
      E * B.ε * (E * B.ε * Real.exp (-(B.α * (t - s)))) * (weightNorm B b p s + weightNorm B b p τ) := by
  have hE := one_pos.trans_le hI.one_le
  have hε := hI.ε_pos
  have hc (y : TorusSite B.N) : 0 ≤ carried B b (p s) s t y := sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have h1 := hI.second τ s hτ hτs (hst.trans ht) (carried B b (p s) s t) (p τ) hc
  have h2 := hI.first τ s t hτ hτs hst ht (fun x => |b x|) (p s) (p τ) fun x => abs_nonneg _
  simp only [sq_abs] at h2
  have hW (r : ℝ) : weightNorm B b p r ^ 2 = ∑ x, b x ^ 2 * B.ρ r (p r) x ^ 32 :=
    Real.sq_sqrt (sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (Even.pow_nonneg (by decide) _))
  have h3 : ∑ x, b x ^ 2 * (B.ρ s (p s) x ^ 32 + B.ρ τ (p τ) x ^ 32) ≤ (weightNorm B b p s + weightNorm B b p τ) ^ 2 := by
    simp only [mul_add, sum_add_distrib]
    rw [← hW, ← hW]
    nlinarith [mul_nonneg (weightNorm_nonneg b p s) (weightNorm_nonneg b p τ)]
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by positivity) (add_nonneg (weightNorm_nonneg _ _ _) (weightNorm_nonneg _ _ _)), h1.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))) (sq_nonneg _)).trans_eq ?_
  ring

include hp hU

/-- The difference `U_s d_0⁻¹ D_0 v - v`, paired with `c` (lines 9051–9060). -/
private theorem difference_le {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ B.last) :
    ∑ y, |carried B b (p s) s t y| * |(U s *ᵥ mean B v - v) y| ≤ Real.exp (-(B.α * (t - s))) *
      (2 * E ^ 2 * B.ε * grd B v * weightNorm B b p s + 2 * E ^ 3 * B.ε ^ 2 * √(sqNorm v) * ∫ τ in (0 : ℝ)..s, (weightNorm B b p s + weightNorm B b p τ)) := by
  have hE := one_pos.trans_le hI.one_le
  have hε := hI.ε_pos
  have hα := LowerKernel.alpha_bounds hε hI.ε_le
  obtain ⟨hc, he⟩ := LowerTangent.expansion hε hI.ε_le hI.param hI.r_pos hp hU h0
  set c := carried B b (p s) s t with hcdef
  have hc0 (y : TorusSite B.N) : 0 ≤ c y := sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  set M : ℝ → B.Mat := fun τ => B.mat (B.symU τ s * B.symHeat τ) * (B.theta τ (p τ) + B.thetaFree τ) with hM
  have hs1 : s ∈ Set.Icc 0 B.last := ⟨h0, hst.trans ht⟩
  have hv (y : TorusSite B.N) := mulVec_integral (V := U s) h0 hc he (mean B v) y
  have hWc : ContinuousOn (weightNorm B b p) (Set.Icc 0 s) := continuousOn_weightNorm hI.r_pos (hp.mono Set.Icc_subset_Ici_self) b
  -- the first term
  have h1 : ∑ y, |c y| * |(B.mat (B.symU 0 s) *ᵥ mean B v - v) y| ≤ Real.exp (-(B.α * (t - s))) * (2 * E ^ 2 * B.ε * grd B v * weightNorm B b p s) := by
    refine ((le_abs_self _).trans (abs_sum_mul_le (fun y => |c y|) fun y => |(B.mat (B.symU 0 s) *ᵥ mean B v - v) y|)).trans ?_
    rw [nrm_abs, nrm_abs]
    refine (mul_le_mul (carried_le hI b h0 hst ht) (hI.shift s hs1 v) (Real.sqrt_nonneg _) ?_).trans_eq (by ring)
    exact mul_nonneg (by positivity) (mul_nonneg zero_le_two (weightNorm_nonneg _ _ _))
  -- the second term
  have h2 : ∑ y, |c y| * |∫ τ in (0 : ℝ)..s, ((M τ * U τ) *ᵥ mean B v) y| ≤
      Real.exp (-(B.α * (t - s))) * (E ^ 3 * B.ε ^ 2 * √(sqNorm v) * ∫ τ in (0 : ℝ)..s, (weightNorm B b p s + weightNorm B b p τ)) := by
    have hi (y : TorusSite B.N) : ContinuousOn (fun τ => |c y| * |((M τ * U τ) *ᵥ mean B v) y|) (Set.Icc 0 s) := continuousOn_const.mul (hv y).1.abs
    calc _ ≤ ∑ y, ∫ τ in (0 : ℝ)..s, |c y| * |((M τ * U τ) *ᵥ mean B v) y| := by
          refine sum_le_sum fun y _ => ?_
          rw [intervalIntegral.integral_const_mul]
          exact mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs h0) (abs_nonneg _)
      _ = ∫ τ in (0 : ℝ)..s, ∑ y, |c y| * |((M τ * U τ) *ᵥ mean B v) y| := (intervalIntegral.integral_finsetSum fun y _ => (hi y).intervalIntegrable_of_Icc h0).symm
      _ ≤ ∫ τ in (0 : ℝ)..s, Real.exp (-(B.α * (t - s))) * (E ^ 3 * B.ε ^ 2 * √(sqNorm v)) * (weightNorm B b p s + weightNorm B b p τ) := by
          refine intervalIntegral.integral_mono_on h0 ((continuousOn_finsetSum _ fun y _ => hi y).intervalIntegrable_of_Icc h0)
            ((continuousOn_const.mul (continuousOn_const.add hWc)).intervalIntegrable_of_Icc h0) fun τ hτ => ?_
          rw [← Matrix.mulVec_mulVec]
          have h3 := pairing_le c (U τ *ᵥ mean B v) (M τ)
          simp only [abs_of_nonneg (hc0 _)] at h3 ⊢
          refine h3.trans ((mul_le_mul (carried_second_le hI b hτ.1 hτ.2 hst ht) (hI.flow τ ⟨hτ.1, hτ.2.trans hs1.2⟩ p hp U hU v) (Real.sqrt_nonneg _) ?_).trans_eq (by ring))
          exact mul_nonneg (by positivity) (add_nonneg (weightNorm_nonneg _ _ _) (weightNorm_nonneg _ _ _))
      _ = _ := by rw [intervalIntegral.integral_const_mul]; ring
  have h4 (y : TorusSite B.N) : (U s *ᵥ mean B v - v) y = (B.mat (B.symU 0 s) *ᵥ mean B v - v) y - B.α * ∫ τ in (0 : ℝ)..s, ((M τ * U τ) *ᵥ mean B v) y := by
    rw [Pi.sub_apply, Pi.sub_apply, (hv y).2]
    ring
  calc _ ≤ ∑ y, (|c y| * |(B.mat (B.symU 0 s) *ᵥ mean B v - v) y| + 2 * (|c y| * |∫ τ in (0 : ℝ)..s, ((M τ * U τ) *ᵥ mean B v) y|)) := by
        refine sum_le_sum fun y _ => ?_
        have h5 : |(U s *ᵥ mean B v - v) y| ≤ |(B.mat (B.symU 0 s) *ᵥ mean B v - v) y| + 2 * |∫ τ in (0 : ℝ)..s, ((M τ * U τ) *ᵥ mean B v) y| := by
          rw [h4 y]
          refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
          rw [abs_mul, abs_of_nonneg (by linarith [hα.1])]
          exact mul_le_mul_of_nonneg_right (by linarith [hα.2]) (abs_nonneg _)
        exact (mul_le_mul_of_nonneg_left h5 (abs_nonneg _)).trans_eq (by ring)
    _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum]
        linarith

/-- The integrand of the expansion with `f_t` (lines 9051–9068). -/
private theorem integrand_le {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ B.last) :
    |∑ x, b x * ((B.mat (B.symKer s t) * (B.theta s (p s) + B.thetaFree s) * U s) *ᵥ mean B v) x - ∑ x, b x * (v x * B.responseRow s t (p s) x)| ≤ Real.exp (-(B.α * (t - s))) *
      (3 * E ^ 3 * √B.ε * grd B v * weightNorm B b p s + 2 * E ^ 3 * B.ε ^ 2 * √(sqNorm v) * (t * weightNorm B b p s + ∫ τ in (0 : ℝ)..t, weightNorm B b p τ)) := by
  have hE := hI.one_le
  have hE0 := one_pos.trans_le hE
  have hε := hI.ε_pos
  have hD : 0 ≤ grd B v := mul_nonneg hI.r_pos.le (Real.sqrt_nonneg _)
  have hW := weightNorm_nonneg b p s
  set M : B.Mat := B.mat (B.symKer s t) * (B.theta s (p s) + B.thetaFree s) with hM
  have e : ∑ x, b x * ((M * U s) *ᵥ mean B v) x = ∑ x, b x * (M *ᵥ v) x + ∑ x, b x * (M *ᵥ (U s *ᵥ mean B v - v)) x := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_add, ← Pi.add_apply, ← Matrix.mulVec_add, add_sub_cancel, Matrix.mulVec_mulVec]
  have h1 := hI.site s t h0 hst ht b v (p s)
  have h2 : |∑ x, b x * (M *ᵥ (U s *ᵥ mean B v - v)) x| ≤ ∑ y, |carried B b (p s) s t y| * |(U s *ᵥ mean B v - v) y| := by
    have h3 : ∑ x, b x * (M *ᵥ (U s *ᵥ mean B v - v)) x = ∑ y, (∑ x, b x * M x y) * (U s *ᵥ mean B v - v) y := by
      simp only [Matrix.mulVec, dotProduct, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
    rw [h3]
    refine (abs_pairing_le _ _).trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact ((abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => abs_mul _ _)).trans (le_abs_self _)
  have h4 := difference_le hI hp hU b v h0 hst ht
  have hWc : ContinuousOn (weightNorm B b p) (Set.Icc 0 t) := continuousOn_weightNorm hI.r_pos (hp.mono Set.Icc_subset_Ici_self) b
  have h5 : ∫ τ in (0 : ℝ)..s, (weightNorm B b p s + weightNorm B b p τ) ≤ t * weightNorm B b p s + ∫ τ in (0 : ℝ)..t, weightNorm B b p τ := by
    have h6 : IntervalIntegrable (weightNorm B b p) volume 0 s := (hWc.mono (Set.Icc_subset_Icc le_rfl hst)).intervalIntegrable_of_Icc h0
    rw [intervalIntegral.integral_add intervalIntegrable_const h6, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right hst hW) ?_
    exact intervalIntegral.integral_mono_interval le_rfl h0 hst (Filter.Eventually.of_forall fun τ => weightNorm_nonneg b p τ) (hWc.intervalIntegrable_of_Icc (h0.trans hst))
  have h7 : B.ε ≤ √B.ε := Real.le_sqrt_of_sq_le (by nlinarith [hI.ε_le])
  have h8 : E ≤ E ^ 3 := le_self_pow₀ hE (by norm_num)
  have h9 : E ^ 2 ≤ E ^ 3 := pow_le_pow_right₀ hE (by norm_num)
  have h10 : E * √B.ε * grd B v * weightNorm B b p s ≤ E ^ 3 * √B.ε * grd B v * weightNorm B b p s := by gcongr
  have h11 : E ^ 2 * B.ε * grd B v * weightNorm B b p s ≤ E ^ 3 * √B.ε * grd B v * weightNorm B b p s := by gcongr
  have h12 : E ^ 3 * B.ε ^ 2 * √(sqNorm v) * ∫ τ in (0 : ℝ)..s, (weightNorm B b p s + weightNorm B b p τ) ≤
      E ^ 3 * B.ε ^ 2 * √(sqNorm v) * (t * weightNorm B b p s + ∫ τ in (0 : ℝ)..t, weightNorm B b p τ) := mul_le_mul_of_nonneg_left h5 (by positivity)
  rw [e, add_sub_right_comm]
  calc _ ≤ E * √B.ε * Real.exp (-(B.α * (t - s))) * weightNorm B b p s * grd B v + _ := (abs_add_le _ _).trans (add_le_add h1 (h2.trans h4))
    _ = Real.exp (-(B.α * (t - s))) * (E * √B.ε * grd B v * weightNorm B b p s + 2 * (E ^ 2 * B.ε * grd B v * weightNorm B b p s) +
        2 * (E ^ 3 * B.ε ^ 2 * √(sqNorm v) * ∫ τ in (0 : ℝ)..s, (weightNorm B b p s + weightNorm B b p τ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

omit hU in
private theorem continuousOn_coefficient {t : ℝ} : ContinuousOn (fun s => ∑ x, b x * (v x * B.responseRow s t (p s) x)) (Set.Icc 0 t) :=
  continuousOn_finsetSum _ fun x _ => continuousOn_const.mul (continuousOn_const.mul (continuousOn_responseRow hI.ε_pos hI.ε_le hI.r_pos hI.param (hp.mono Set.Icc_subset_Ici_self) t x))

/-- The formula (line 9051). -/
private theorem formula {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun s => ∑ x, b x * ((B.mat (B.symKer s t) * (B.theta s (p s) + B.thetaFree s) * U s) *ᵥ mean B v) x) (Set.Icc 0 t) ∧
    ∑ x, b x * ((B.mat (B.symF t) * U t) *ᵥ mean B v) x + B.α * ∫ s in (0 : ℝ)..t, ∑ x, b x * (v x * B.responseRow s t (p s) x) =
      ∑ x, b x * (B.mat (B.symF t * B.symU 0 t) *ᵥ mean B v) x - B.α * ∫ s in (0 : ℝ)..t,
        (∑ x, b x * ((B.mat (B.symKer s t) * (B.theta s (p s) + B.thetaFree s) * U s) *ᵥ mean B v) x - ∑ x, b x * (v x * B.responseRow s t (p s) x)) := by
  obtain ⟨hc, he⟩ := expansion_F hI.ε_pos hI.ε_le hI.param hI.r_pos hp hU ht
  have hv (x : TorusSite B.N) := mulVec_integral (V := B.mat (B.symF t) * U t) ht hc he (mean B v) x
  set Q : ℝ → B.Fld := fun τ => (B.mat (B.symKer τ t) * (B.theta τ (p τ) + B.thetaFree τ) * U τ) *ᵥ mean B v with hQ
  have g1 : ContinuousOn (fun s => ∑ x, b x * Q s x) (Set.Icc 0 t) := continuousOn_finsetSum _ fun x _ => continuousOn_const.mul (hv x).1
  refine ⟨g1, ?_⟩
  have e1 : ∫ s in (0 : ℝ)..t, ∑ x, b x * Q s x = ∑ x, b x * ∫ s in (0 : ℝ)..t, Q s x := by
    have e0 : ∫ s in (0 : ℝ)..t, ∑ x, b x * Q s x = ∑ x, ∫ s in (0 : ℝ)..t, b x * Q s x :=
      intervalIntegral.integral_finsetSum fun x _ => ((continuousOn_const (c := b x)).mul (hv x).1).intervalIntegrable_of_Icc ht
    rw [e0]
    exact sum_congr rfl fun x _ => intervalIntegral.integral_const_mul _ _
  have e2 : ∑ x, b x * ((B.mat (B.symF t) * U t) *ᵥ mean B v) x = ∑ x, b x * (B.mat (B.symF t * B.symU 0 t) *ᵥ mean B v) x - B.α * ∑ x, b x * ∫ s in (0 : ℝ)..t, Q s x := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [(hv x).2]
    ring
  rw [e2, intervalIntegral.integral_sub (g1.intervalIntegrable_of_Icc ht) ((continuousOn_coefficient hI hp b v).intervalIntegrable_of_Icc ht), e1]
  ring

omit hI hp hU in
/-- `∫₀ᵗ e^{-a(t-s)} ds ≤ 1` for `a ≥ 1`. -/
theorem integral_decay_le {a t : ℝ} (ha : 1 ≤ a) : ∫ s in (0 : ℝ)..t, Real.exp (-(a * (t - s))) ≤ 1 := by
  have ha0 : a ≠ 0 := by linarith
  have h2 : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun s => a⁻¹ * Real.exp (-(a * (t - s)))) (Real.exp (-(a * (t - s)))) s := by
    intro s _
    have h3 : HasDerivAt (fun s => -(a * (t - s))) (-(a * -1)) s := (((hasDerivAt_id' s).const_sub t).const_mul a).neg
    refine (h3.exp.const_mul a⁻¹).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h2 ((by fun_prop : Continuous fun s => Real.exp (-(a * (t - s)))).intervalIntegrable _ _)]
  have h4 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  have h5 : 0 ≤ a⁻¹ := inv_nonneg.2 (by linarith)
  rw [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
  linarith [mul_nonneg h5 (Real.exp_pos (-(a * (t - 0)))).le]

private theorem integral_le {t : ℝ} (ht : t ∈ Set.Icc 0 B.last) :
    |∫ s in (0 : ℝ)..t, (∑ x, b x * ((B.mat (B.symKer s t) * (B.theta s (p s) + B.thetaFree s) * U s) *ᵥ mean B v) x - ∑ x, b x * (v x * B.responseRow s t (p s) x))| ≤
      (3 * E ^ 3 * √B.ε * grd B v + 2 * E ^ 3 * B.ε ^ 2 * √(sqNorm v) * t) * (∫ s in (0 : ℝ)..t, Real.exp (-(B.α * (t - s))) * weightNorm B b p s) +
        2 * E ^ 3 * B.ε ^ 2 * √(sqNorm v) * ∫ s in (0 : ℝ)..t, weightNorm B b p s := by
  have hE0 := one_pos.trans_le hI.one_le
  have hε := hI.ε_pos
  have g1 := (formula hI hp hU b v ht.1).1
  have g2 := continuousOn_coefficient hI hp b v (t := t)
  have g3 : ContinuousOn (fun s => Real.exp (-(B.α * (t - s)))) (Set.Icc 0 t) := by fun_prop
  have hWc : ContinuousOn (weightNorm B b p) (Set.Icc 0 t) := continuousOn_weightNorm hI.r_pos (hp.mono Set.Icc_subset_Ici_self) b
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ τ in (0 : ℝ)..t, weightNorm B b p τ := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := hJ ▸ intervalIntegral.integral_nonneg ht.1 fun s _ => weightNorm_nonneg b p s
  obtain ⟨a₁, ha₁⟩ : ∃ a : ℝ, a = 3 * E ^ 3 * √B.ε * grd B v + 2 * E ^ 3 * B.ε ^ 2 * √(sqNorm v) * t := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a : ℝ, a = 2 * E ^ 3 * B.ε ^ 2 * √(sqNorm v) * J := ⟨_, rfl⟩
  have ha₂0 : 0 ≤ a₂ := by rw [ha₂]; positivity
  rw [← hJ, ← ha₁, ← ha₂]
  refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
  have h1 : ∀ s ∈ Set.Icc 0 t, |∑ x, b x * ((B.mat (B.symKer s t) * (B.theta s (p s) + B.thetaFree s) * U s) *ᵥ mean B v) x - ∑ x, b x * (v x * B.responseRow s t (p s) x)| ≤
      a₁ * (Real.exp (-(B.α * (t - s))) * weightNorm B b p s) + a₂ * Real.exp (-(B.α * (t - s))) := fun s hs =>
    (integrand_le hI hp hU b v hs.1 hs.2 ht.2).trans_eq (by rw [← hJ, ha₁, ha₂]; ring)
  have i1 : IntervalIntegrable (fun s => a₁ * (Real.exp (-(B.α * (t - s))) * weightNorm B b p s)) volume 0 t := (continuousOn_const.mul (g3.mul hWc)).intervalIntegrable_of_Icc ht.1
  have i2 : IntervalIntegrable (fun s => a₂ * Real.exp (-(B.α * (t - s)))) volume 0 t := (continuousOn_const.mul g3).intervalIntegrable_of_Icc ht.1
  refine (intervalIntegral.integral_mono_on ht.1 ((g1.sub g2).abs.intervalIntegrable_of_Icc ht.1) (i1.add i2) h1).trans ?_
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right ha₂0 (integral_decay_le (by linarith [(LowerKernel.alpha_bounds hε hI.ε_le).1])))

/-- **The expansion along one path** (lines 9046–9068). -/
theorem pathwise_le {t : ℝ} (ht : t ∈ Set.Icc 0 B.last) :
    |∑ x, b x * ((B.mat (B.symF t) * U t) *ᵥ mean B v) x + B.α * ∫ s in (0 : ℝ)..t, ∑ x, b x * (v x * B.responseRow s t (p s) x)| ≤
      E ^ 3 * (Real.exp (-(B.α * t)) * grd B v * weightNorm B b p 0 +
        (6 * √B.ε * grd B v + 4 * B.ε ^ 2 * √(sqNorm v) * t) * (∫ s in (0 : ℝ)..t, Real.exp (-(B.α * (t - s))) * weightNorm B b p s) +
        4 * B.ε ^ 2 * √(sqNorm v) * ∫ s in (0 : ℝ)..t, weightNorm B b p s) := by
  have hE := hI.one_le
  have hr := hI.r_pos
  have hα := LowerKernel.alpha_bounds hI.ε_pos hI.ε_le
  have hD : 0 ≤ grd B v := mul_nonneg hr.le (Real.sqrt_nonneg _)
  -- the first term
  have h1 : |∑ x, b x * (B.mat (B.symF t * B.symU 0 t) *ᵥ mean B v) x| ≤ E ^ 3 * (Real.exp (-(B.α * t)) * grd B v * weightNorm B b p 0) := by
    have h2 : √(sqNorm b) ≤ weightNorm B b p 0 :=
      Real.sqrt_le_sqrt (sum_le_sum fun x _ => le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (MovingWeights.one_le_rho hr 0 (p 0) x)))
    have h4 := weightNorm_nonneg b p 0
    refine (abs_sum_mul_le _ _).trans ((mul_le_mul h2 (hI.smooth t ht v) (Real.sqrt_nonneg _) h4).trans ?_)
    calc _ = E * (Real.exp (-(B.α * t)) * grd B v * weightNorm B b p 0) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀ hE (by norm_num)) (by positivity)
  have h2 := integral_le hI hp hU b v ht
  rw [(formula hI hp hU b v ht.1).2]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ B.α by linarith [hα.1])]
  refine (add_le_add h1 (mul_le_mul (show B.α ≤ 2 by linarith [hα.2]) h2 (abs_nonneg _) zero_le_two)).trans_eq ?_
  ring

end Step

end Phi44Eps.Proofs.LowerReduction
