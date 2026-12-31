module

public import Phi44Eps.Proofs.S20.Reduction.Inputs
import Phi44Eps.Proofs.S20.Identity.PsiBar
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Tangent.Push
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# The gradient of `ψ̄`

Paper `paper/phi44eps.tex`, Step 1 of the proof of Lemma 20.11, line 9048: by e.lower.push,
`⟨v, ∑ₓ a(x) ∂ψ̄(x)⟩ = -∫₀^{K-1} E[∑ₓ a(x) σ_t u_t(x)² (f_t 𝒰_{0,t} d_0⁻¹ D_0 v)(x) | h_0] dt`.

The derivative of `ψ̄(x)` along a line is taken under the integral over `t`: the means of `u_t(x)³` are Lipschitz with a constant that does not depend on `t` (`LowerIdentity.exists_cube_bounds`), and they are differentiable by e.lower.push.
-/

public section

open MeasureTheory Set Filter
open scoped Interval Matrix Topology

namespace Phi44Eps.Proofs.LowerReduction

variable {B : LowerBlock}

/-- `E[σ_t u_t(x)³ | h_0 = k]`. -/
private noncomputable def cubeMean (B : LowerBlock) (x : TorusSite B.N) (t : ℝ) (k : B.Fld) : ℝ := ∫ k', B.σ t * B.u t k' x ^ 3 ∂B.stepLaw 0 t k

private theorem cubeMean_eq (x : TorusSite B.N) (t : ℝ) (k : B.Fld) : cubeMean B x t k = B.σ t * ∫ k', B.u t k' x ^ 3 ∂B.stepLaw 0 t k := integral_const_mul _ _

variable (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (hg : IsFerroParam B.g (-B.lam))
include hε hε1 hr hg

/-- The derivative of `ψ̄(x)` in the direction `q`. -/
private theorem lineDeriv_psiBar (x : TorusSite B.N) (hd : ∀ t ∈ Icc 0 B.last, Differentiable ℝ (cubeMean B x t)) (k q : B.Fld) :
    IntervalIntegrable (fun t => fderiv ℝ (cubeMean B x t) k q) volume 0 B.last ∧
      lineDeriv ℝ (fun k' => B.psiBar k' x) k q = -(1 / 3) * ∫ t in (0 : ℝ)..B.last, fderiv ℝ (cubeMean B x t) k q := by
  have hl := LowerIdentity.last_nonneg (B := B) hε
  have hI : Ι 0 B.last = Ioc 0 B.last := uIoc_of_le hl
  obtain ⟨A, m, hA, hb⟩ := LowerIdentity.exists_cube_bounds hε hε1 hg hr x
  obtain ⟨y, hy, hye⟩ := LowerIdentity.exists_measurable_cube hε hε1 hg hr x
  have hσ := LowerIdentity.continuous_sigma (B := B) hε hr
  -- measurability in `t`
  have hm (k' : B.Fld) : AEStronglyMeasurable (fun t => cubeMean B x t k') (volume.restrict (Ι 0 B.last)) := by
    have h1 : Measurable fun t => B.σ t * y t k' := hσ.measurable.mul (hy.comp measurable_prodMk_right)
    refine h1.aestronglyMeasurable.congr ?_
    rw [hI]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
      change B.σ t * y t k' = cubeMean B x t k'
      rw [cubeMean_eq, hye t (Ioc_subset_Icc_self ht)]
  have hder (t : ℝ) (ht : t ∈ Icc 0 B.last) : HasDerivAt (fun r : ℝ => cubeMean B x t (k + r • q)) (fderiv ℝ (cubeMean B x t) k q) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => k + r • q) q 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add k
    have h2 : HasFDerivAt (cubeMean B x t) (fderiv ℝ (cubeMean B x t) k) (k + (0 : ℝ) • q) := by
      rw [zero_smul, add_zero]
      exact (hd t ht k).hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  set K : ℝ := A * (1 + 2 * (‖k‖ + ‖q‖)) ^ m * ‖q‖ with hK
  have hK0 : 0 ≤ K := by positivity
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ) (μ := volume) (a := 0) (b := B.last) (F := fun (r : ℝ) t => cubeMean B x t (k + r • q))
    (F' := fun t => fderiv ℝ (cubeMean B x t) k q) (x₀ := 0) (s := Metric.ball 0 1) (bound := fun t => |B.σ t| * K) (Metric.ball_mem_nhds _ one_pos)
    (.of_forall fun r => hm _) ?_ ?_ (.of_forall fun t ht => ?_) ((hσ.abs.mul continuous_const).intervalIntegrable _ _) (.of_forall fun t ht => hder t (Ioc_subset_Icc_self (hI ▸ ht)))
  · refine ⟨h.1, ?_⟩
    have h1 : HasDerivAt (fun r : ℝ => B.psiBar (k + r • q) x) (-(1 / 3) * ∫ t in (0 : ℝ)..B.last, fderiv ℝ (cubeMean B x t) k q) 0 := by
      refine (h.2.const_mul (-(1 / 3))).congr_of_eventuallyEq (.of_forall fun r => ?_)
      simp only [LowerBlock.psiBar, cubeMean_eq]
    exact h1.deriv
  · rw [intervalIntegrable_iff]
    refine (((hσ.abs.mul continuous_const).intervalIntegrable 0 B.last).def' : IntegrableOn (fun t => |B.σ t| * (A * (1 + ‖k + (0 : ℝ) • q‖) ^ m)) _ _).mono' (hm _) ?_
    rw [hI]
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
    rw [cubeMean_eq, norm_mul]
    exact mul_le_mul_of_nonneg_left ((hb t (Ioc_subset_Icc_self ht)).1 _) (abs_nonneg _)
  · -- the derivative is a limit of difference quotients
    have hn : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ), .of_forall fun n => by simp only [mem_compl_iff, mem_singleton_iff]; positivity⟩
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (n : ℕ) t => ((n : ℝ) + 1)⁻¹⁻¹ * (cubeMean B x t (k + ((n : ℝ) + 1)⁻¹ • q) - cubeMean B x t k))
      (fun n => ((hm _).sub (hm _)).const_mul _) ?_
    rw [hI]
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
    have h1 := (hder t (Ioc_subset_Icc_self ht)).tendsto_slope_zero.comp hn
    simpa only [Function.comp_def, zero_add, zero_smul, add_zero, smul_eq_mul] using h1
  · have ht' := Ioc_subset_Icc_self (hI ▸ ht)
    refine LipschitzOnWith.of_dist_le_mul fun r hr' r' hr'' => ?_
    have h1 (r : ℝ) (h : r ∈ Metric.ball (0 : ℝ) 1) : ‖k + r • q‖ ≤ ‖k‖ + ‖q‖ := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul]
      have h' : ‖r‖ < 1 := by simpa using h
      exact mul_le_of_le_one_left (norm_nonneg _) h'.le
    have h2 := (hb t ht').2 (k + r • q) (k + r' • q)
    have h3 : k + r • q - (k + r' • q) = (r - r') • q := by rw [add_sub_add_left_eq_sub, sub_smul]
    rw [h3, norm_smul] at h2
    rw [dist_eq_norm, dist_eq_norm, cubeMean_eq, cubeMean_eq, ← mul_sub, norm_mul, Real.coe_nnabs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hK0), mul_assoc]
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) (abs_nonneg _)
    calc _ ≤ A * (1 + 2 * (‖k‖ + ‖q‖)) ^ m * (‖r - r'‖ * ‖q‖) := by
          have h4 : 1 + ‖k + r • q‖ + ‖k + r' • q‖ ≤ 1 + 2 * (‖k‖ + ‖q‖) := by linarith [h1 r hr', h1 r' hr'']
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4 m) hA) (by positivity)
      _ = _ := by rw [hK]; ring

/-- **The gradient of `ψ̄`, paired with `v`** (line 9048). -/
theorem gradient_formula {k : B.Fld} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : B.IsChainFrom 0 k φ H P)
    {T : Ω → ℝ → B.Mat} (hT : ∀ᵐ ω ∂P, B.IsTangentFlow (B.path H ω) 0 (T ω)) (a v : B.Fld) :
    (∀ t ∈ Icc 0 B.last, Integrable (fun ω => ∑ x, a x * (B.σ t * B.u t (B.path H ω t) x ^ 2) * ((B.mat (B.symF t) * T ω t) *ᵥ mean B v) x) P) ∧
    IntervalIntegrable (fun t => ∫ ω, ∑ x, a x * (B.σ t * B.u t (B.path H ω t) x ^ 2) * ((B.mat (B.symF t) * T ω t) *ᵥ mean B v) x ∂P) volume 0 B.last ∧
    v ⬝ᵥ (fun y => ∑ x, a x * B.grad 0 (fun k' => B.psiBar k' x) k y) =
      -∫ t in (0 : ℝ)..B.last, ∫ ω, ∑ x, a x * (B.σ t * B.u t (B.path H ω t) x ^ 2) * ((B.mat (B.symF t) * T ω t) *ᵥ mean B v) x ∂P := by
  have hl := LowerIdentity.last_nonneg (B := B) hε
  set q : B.Fld := Matrix.circulant (torusCutKernel B.N B.ε (B.len 0)) *ᵥ v with hq
  have hpush (t : ℝ) (ht : t ∈ Icc 0 B.last) (x : TorusSite B.N) := pushFormula B hε hε1 hg hr 0 t ht.1 k Ω P φ H hch T hT x q
  have hd (x : TorusSite B.N) (t : ℝ) (ht : t ∈ Icc 0 B.last) : Differentiable ℝ (cubeMean B x t) := (hpush t ht x).1
  have hline (x : TorusSite B.N) (q : B.Fld) := lineDeriv_psiBar hε hε1 hr hg x (hd x) k q
  set Y : TorusSite B.N → ℝ → Ω → ℝ := fun x t ω => B.σ t * B.u t (B.path H ω t) x ^ 2 * ((B.mat (B.symF t) * T ω t) *ᵥ mean B v) x with hY
  have hYi (x : TorusSite B.N) (t : ℝ) (ht : t ∈ Icc 0 B.last) : Integrable (Y x t) P := (hpush t ht x).2.1
  have hYe (x : TorusSite B.N) (t : ℝ) (ht : t ∈ Icc 0 B.last) : fderiv ℝ (cubeMean B x t) k q = 3 * ∫ ω, Y x t ω ∂P := (hpush t ht x).2.2
  have hYs (t : ℝ) (ω : Ω) : ∑ x, a x * (B.σ t * B.u t (B.path H ω t) x ^ 2) * ((B.mat (B.symF t) * T ω t) *ᵥ mean B v) x = ∑ x, a x * Y x t ω :=
    Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
  simp only [hYs]
  have hsum (t : ℝ) (ht : t ∈ Icc 0 B.last) : ∫ ω, ∑ x, a x * Y x t ω ∂P = ∑ x, a x * ((1 / 3) * fderiv ℝ (cubeMean B x t) k q) := by
    rw [integral_finsetSum _ fun x _ => (hYi x t ht).const_mul _]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_const_mul, hYe x t ht]
    ring
  have hi (x : TorusSite B.N) : IntervalIntegrable (fun t => a x * ((1 / 3) * fderiv ℝ (cubeMean B x t) k q)) volume 0 B.last := ((hline x q).1.const_mul _).const_mul _
  refine ⟨fun t ht => integrable_finsetSum _ fun x _ => (hYi x t ht).const_mul _, ?_, ?_⟩
  · refine IntervalIntegrable.congr (fun t ht => (hsum t (Ioc_subset_Icc_self (uIoc_of_le hl ▸ ht))).symm) ?_
    have h1 := IntervalIntegrable.sum Finset.univ fun x _ => hi x
    exact h1.congr fun t _ => Finset.sum_apply _ _ _
  · have e1 : ∫ t in (0 : ℝ)..B.last, ∫ ω, ∑ x, a x * Y x t ω ∂P = ∑ x, a x * ((1 / 3) * ∫ t in (0 : ℝ)..B.last, fderiv ℝ (cubeMean B x t) k q) := by
      have h1 : ∫ t in (0 : ℝ)..B.last, ∫ ω, ∑ x, a x * Y x t ω ∂P = ∫ t in (0 : ℝ)..B.last, ∑ x, a x * ((1 / 3) * fderiv ℝ (cubeMean B x t) k q) :=
        intervalIntegral.integral_congr fun t ht => hsum t (uIcc_of_le hl ▸ ht)
      rw [h1, intervalIntegral.integral_finsetSum fun x _ => hi x]
      simp only [intervalIntegral.integral_const_mul]
    have e2 : q = ∑ y, v y • cutColumn B.N B.ε (B.len 0) y := by
      funext z
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun y _ => mul_comm _ _
    have e3 (x : TorusSite B.N) : ∑ y, v y * B.grad 0 (fun k' => B.psiBar k' x) k y = -(1 / 3) * ∫ t in (0 : ℝ)..B.last, fderiv ℝ (cubeMean B x t) k q := by
      have h1 (y : TorusSite B.N) := hline x (cutColumn B.N B.ε (B.len 0) y)
      have h2 : ∫ t in (0 : ℝ)..B.last, fderiv ℝ (cubeMean B x t) k q = ∑ y, v y * ∫ t in (0 : ℝ)..B.last, fderiv ℝ (cubeMean B x t) k (cutColumn B.N B.ε (B.len 0) y) := by
        rw [e2]
        simp only [map_sum, map_smul, smul_eq_mul]
        rw [intervalIntegral.integral_finsetSum fun y _ => (h1 y).1.const_mul _]
        simp only [intervalIntegral.integral_const_mul]
      rw [h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [LowerBlock.grad, obsGradient, (h1 y).2]
      ring
    rw [e1, ← Finset.sum_neg_distrib]
    simp only [dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc _ = a x * ∑ y, v y * B.grad 0 (fun k' => B.psiBar k' x) k y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _
      _ = _ := by rw [e3]; ring

end Phi44Eps.Proofs.LowerReduction
