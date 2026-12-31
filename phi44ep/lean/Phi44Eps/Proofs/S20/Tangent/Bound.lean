module

public import Phi44Eps.Statements.S20.ChainStatements
import Phi44Eps.Proofs.S15.GoodBounds.Main
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Kernels.Periodic
import Phi44Eps.Proofs.S20.Smoothing.Translation
import Phi44Eps.Proofs.S20.Tangent.Flow
import Phi44Eps.Proofs.S20.Weights.Setting
import Phi44Eps.Proofs.S9.Tangent.Kernel
import Phi44Eps.Proofs.S9.Tangent.Response
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bounds for the tangent flow

Paper `paper/phi44eps.tex`, line 8917. The target is `tangentFlowBound`. The kernel is `q(x) = e^{-α(t-s)} Π_{r_t,r_s}(x,0)`. On a good torus `d_u χ_u ≤ 1 + C g_u ≤ 1 + C ε` for the lengths `u` of the block, so
`∑ₓ Π(x,0) ≤ e^{α(1+Cε)(t-s)}`, and `ε(t-s) ≤ ε K ≤ 2`. The exponential weight of e.src.kernel bounds all moments.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace LowerTangent

open MovingWeights

variable {B : LowerBlock} {S : StaticConstants} {G : GoodTorusConstants}

/-- `d_u χ_u ≤ 1 + C ε` for the lengths of the block, in addition to `Facts`. -/
private theorem eventually_mass : ForLowerConstants fun S G => ∃ c C C₂ ε₁ : ℝ, 0 < c ∧ 0 < C ∧ 0 < C₂ ∧ 0 < ε₁ ∧ ∀ (B : LowerBlock) (R : ℝ), B.Setting S G ε₁ R →
    Facts S G c C B R ∧ ∀ t ∈ Icc (-1) B.last, |B.d t * ∑ x, twoPoint (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) x - 1| ≤ C₂ * B.ε := by
  filter_upwards [goodTorusBounds, eventually_facts] with Cw h1 h2 G
  obtain ⟨c₁, C₁, _, hC₁, h1⟩ := h1 G
  refine (h1.and (h2 G)).mono ?_
  rintro S - ⟨⟨ε₁, hε₁, h1⟩, -, c, C, ε₂, hc, hC, hε₂, h2⟩
  refine ⟨c, C, C₁ * C, min ε₁ ε₂, hc, hC, by positivity, by positivity, fun B R hB => ?_⟩
  have hF := h2 B R (hB.mono (min_le_right _ _))
  refine ⟨hF, fun t ht => ?_⟩
  have h3 := (h1 B.ε hB.ε_pos (hB.ε_lt.trans_le (min_le_left _ _)) B.g hB.good.ferroParam.1 B.lam B.N R hB.good).1 _ (hF.mem ht)
  exact h3.2.2.2.2.2.2.trans ((mul_le_mul_of_nonneg_left (hF.coupling_le t ht) hC₁.le).trans_eq (mul_assoc _ _ _).symm)

/-- `ε K ≤ 2` (line 8917). -/
private theorem mul_K_le (h0 : 0 < B.ε) (h1 : B.ε ≤ 1 / 5) : B.ε * B.K ≤ 2 := by
  have hp : 0 ≤ B.ε ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg h0.le _
  have h2 : (B.K : ℝ) ≤ B.ε ^ (-(1 / 2) : ℝ) + 1 := (Nat.ceil_lt_add_one hp).le
  have h3 : B.ε * B.ε ^ (-(1 / 2) : ℝ) ≤ 1 := by
    nth_rewrite 1 [← Real.rpow_one B.ε]
    rw [← Real.rpow_add h0]
    exact Real.rpow_le_one h0.le (by linarith) (by norm_num)
  calc _ ≤ B.ε * (B.ε ^ (-(1 / 2) : ℝ) + 1) := mul_le_mul_of_nonneg_left h2 h0.le
    _ ≤ 2 := by linarith

/-- Every length in `[r_t, r_s]` is the length of a level in `[s,t]`. -/
private theorem exists_level (hr : 0 < B.r₀) {s t u : ℝ} (hu : u ∈ Icc (B.len t) (B.len s)) : ∃ τ ∈ Icc s t, B.len τ = u := by
  have hu0 := (B.len_pos hr t).trans_le hu.1
  have h1 : B.len (Real.log (B.r₀ / u)) = u := by rw [LowerBlock.len, Real.exp_neg, Real.exp_log (div_pos hr hu0), inv_div, mul_div_cancel₀ _ hr.ne']
  refine ⟨Real.log (B.r₀ / u), ⟨?_, ?_⟩, h1⟩
  · have h2 := hu.2
    rw [← h1] at h2
    exact neg_le_neg_iff.1 (Real.exp_le_exp.1 (le_of_mul_le_mul_left h2 hr))
  · have h2 := hu.1
    rw [← h1] at h2
    exact neg_le_neg_iff.1 (Real.exp_le_exp.1 (le_of_mul_le_mul_left h2 hr))

/-- `∫ α d_u χ_u du/u ≤ α (1 + Cε)(t - s)` over `[r_t, r_s]`. -/
private theorem integral_mass_le {c C C₂ R : ℝ} (hF : Facts S G c C B R)
    (hχ : ∀ t ∈ Icc (-1) B.last, |B.d t * ∑ x, twoPoint (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) x - 1| ≤ C₂ * B.ε) {s t : ℝ} (hs : -1 ≤ s) (hst : s ≤ t) (ht : t ≤ B.last) :
    ∫ u in B.len t..B.len s, alphaExp B.ε * cutMass B.ε u * (∑ x, twoPoint (torusCutLaw B.N B.ε B.g B.lam u 0) x) / u ≤ B.α * (1 + C₂ * B.ε) * (t - s) := by
  have hr := hF.r_pos
  have hle := LowerKernel.len_anti hr hst
  have hα := (LowerKernel.alpha_bounds hF.ε_pos hF.ε_le).1
  have h0 := B.len_pos hr t
  have h1 : ∫ u in B.len t..B.len s, B.α * (1 + C₂ * B.ε) * (1 / u) = B.α * (1 + C₂ * B.ε) * (t - s) := by
    rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos h0 (B.len_pos hr s), LowerKernel.len_eq_mul B s t, mul_div_cancel_left₀ _ h0.ne', Real.log_exp]
  rw [← h1]
  refine (Real.le_norm_self _).trans (intervalIntegral.norm_integral_le_of_norm_le hle (ae_of_all _ fun u hu => ?_) ?_)
  · obtain ⟨τ, hτ, rfl⟩ := exists_level hr ⟨hu.1.le, hu.2⟩
    have h2 := abs_le.1 (hχ τ ⟨hs.trans hτ.1, hτ.2.trans ht⟩)
    have h3 : 0 ≤ B.d τ * ∑ x, twoPoint (torusCutLaw B.N B.ε B.g B.lam (B.len τ) 0) x :=
      mul_nonneg (hF.d_pos τ).le (Finset.sum_nonneg fun x _ => SourceTangent.twoPoint_nonneg hF.ε_pos.le hF.ε_le hF.param (B.len_pos hr τ) x)
    have h4 := B.len_pos hr τ
    have h5 : alphaExp B.ε * cutMass B.ε (B.len τ) * (∑ x, twoPoint (torusCutLaw B.N B.ε B.g B.lam (B.len τ) 0) x) / B.len τ =
        B.α * (B.d τ * ∑ x, twoPoint (torusCutLaw B.N B.ε B.g B.lam (B.len τ) 0) x) * (1 / B.len τ) := by
      rw [LowerBlock.α, LowerBlock.d]
      ring
    rw [h5, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [h2.2]) (by linarith)) (by positivity)
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hle]
    exact continuousOn_const.mul (continuousOn_const.div continuousOn_id fun u hu => (h0.trans_le hu.1).ne')

/-- A matrix that is bounded by a convolution is bounded in `ℓ²`. -/
private theorem norm_mulVec_le {U : B.Mat} {q : B.Fld} (h : ∀ x y, 0 ≤ U x y ∧ U x y ≤ q (x - y)) (v : B.Fld) : √(sqNorm (U *ᵥ v)) ≤ (∑ x, |q x|) * √(sqNorm v) := by
  have h1 : sqNorm (fun x => |v x|) = sqNorm v := by simp only [sqNorm, sq_abs]
  rw [← h1]
  refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)) (LowerSmoothing.conv_norm_le q fun x => |v x|)
  refine sq_le_sq.2 ?_
  have h2 : |(U *ᵥ v) x| ≤ (Matrix.circulant q *ᵥ fun x => |v x|) x := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_of_nonneg (h x y).1]
    exact mul_le_mul_of_nonneg_right (h x y).2 (abs_nonneg _)
  exact h2.trans (le_abs_self _)

end LowerTangent

open LowerTangent MovingWeights

/-- **Bounds for the tangent flow** (`Phi44Eps.TangentFlowBound.Stmt`, line 8917). -/
theorem tangentFlowBound : Phi44Eps.TangentFlowBound.Stmt := by
  refine eventually_mass.mono fun Cw hCw G => (hCw G).mono fun S _ ⟨c, C, C₂, ε₁, hc, hC, hC₂, hε₁, hF⟩ m => ?_
  obtain ⟨c', hc', C', hker⟩ := chainTangentKernel c hc C
  set Km : ℝ := m.factorial * (c'⁻¹ ^ m * Real.exp c') with hKm
  have hKm0 : 0 < Km := by positivity
  refine ⟨Km * ((|C'| + 1) * Real.exp (4 * C₂)), by positivity, fun cΞ _ => ⟨ε₁, hε₁, fun B R _ hB s t hs hst ht => ?_⟩⟩
  obtain ⟨hF, hχ⟩ := hF B R hB
  have hr := hF.r_pos
  have hls := B.len_pos hr s
  have hle := LowerKernel.len_anti hr hst
  have hα := LowerKernel.alpha_bounds hF.ε_pos hF.ε_le
  obtain ⟨hT, hT1, hT2⟩ := hker B.N B.ε B.g B.lam (B.len t) (B.len s) hF.ε_pos.le hF.ε_le hF.param (hF.one_le t ⟨hs.trans hst, ht⟩) hle fun u hu => by
    obtain ⟨τ, hτ, rfl⟩ := exists_level hr hu
    exact hF.row τ ⟨hs.trans hτ.1, hτ.2.trans ht⟩
  set T := chainPropagator B.N B.ε B.g B.lam (B.len t) (B.len s)
  let q : B.Fld := fun x => Real.exp (-B.α * (t - s)) * T x 0
  have hq (x : TorusSite B.N) : 0 ≤ q x := mul_nonneg (Real.exp_pos _).le (hT x 0).1
  have hts : 0 ≤ t - s := sub_nonneg.2 hst
  -- the growth of the sum
  have hexp : Real.exp (-B.α * (t - s)) * ∑ x, T x 0 ≤ Real.exp (4 * C₂) := by
    rw [hT2, ← Real.exp_add, Real.exp_le_exp]
    have h1 := integral_mass_le hF hχ hs hst ht
    have h2 : B.ε * (t - s) ≤ 2 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hF.ε_pos.le) (mul_K_le hF.ε_pos hF.ε_le)
      rw [LowerBlock.last] at ht
      linarith
    have h3 : B.α * C₂ * (B.ε * (t - s)) ≤ 2 * C₂ * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hC₂.le) h2 (mul_nonneg hF.ε_pos.le hts) (by positivity)
    linarith
  have hsum : ∑ x, q x * (1 + torusNorm x / B.len s) ^ m ≤ Km * ((|C'| + 1) * Real.exp (4 * C₂)) := by
    have hTs : 0 ≤ ∑ x, T x 0 := Finset.sum_nonneg fun x _ => (hT x 0).1
    calc _ ≤ ∑ x, Km * (Real.exp (-B.α * (t - s)) * (Real.exp (c' * torusNorm x / B.len s) * T x 0)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have h1 := LowerKernel.one_add_pow_le_exp m hc' (div_nonneg (LowerKernel.torusNorm_nonneg x) hls.le)
          rw [← mul_div_assoc] at h1
          exact (mul_le_mul_of_nonneg_left h1 (hq x)).trans_eq (by ring)
      _ = Km * (Real.exp (-B.α * (t - s)) * ∑ x, Real.exp (c' * torusNorm x / B.len s) * T x 0) := by rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ Km * (Real.exp (-B.α * (t - s)) * ((|C'| + 1) * ∑ x, T x 0)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hT1.trans ?_) (Real.exp_pos _).le) hKm0.le
          exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by linarith)) hTs
      _ = Km * ((|C'| + 1) * (Real.exp (-B.α * (t - s)) * ∑ x, T x 0)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) hKm0.le
  refine ⟨q, hsum, fun p hp U hU => ?_⟩
  have hUq (x y : TorusSite B.N) : 0 ≤ U t x y ∧ U t x y ≤ q (x - y) := by
    have h1 : 0 ≤ U t x y ∧ U t x y ≤ Real.exp (-B.α * (t - s)) * T x y := flow_bounds hF.ε_pos.le hF.ε_le hF.param hr hp hU hst x y
    rw [(hT x y).2] at h1
    exact h1
  refine ⟨hUq, fun v => (norm_mulVec_le hUq v).trans (mul_le_mul_of_nonneg_right (le_trans ?_ hsum) (Real.sqrt_nonneg _))⟩
  refine Finset.sum_le_sum fun x _ => ?_
  rw [abs_of_nonneg (hq x)]
  exact le_mul_of_one_le_right (hq x) (one_le_pow₀ (le_add_of_nonneg_right (div_nonneg (LowerKernel.torusNorm_nonneg x) hls.le)))

end Phi44Eps.Proofs
