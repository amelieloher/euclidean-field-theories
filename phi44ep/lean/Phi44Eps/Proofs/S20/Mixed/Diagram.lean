module

public import Phi44Eps.Proofs.S20.Mixed.Bounds
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.S20.Constants.Riemann
import Phi44Eps.Proofs.S20.Diagram.Relations
import Phi44Eps.Proofs.S20.Free.Solution
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Levels
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The integrals over the levels of the main term

Paper `paper/phi44eps.tex`, lines 9113–9120, Step 4 of the proof of Lemma 20.11. By e.lower.exact, `α ∫₀ᵗ ∑ (G_s⁰𝒦_{s,t})(G_s⁰𝒞_{s,t})² ds = ⅓ ∑ Ψ_{t,t}³` (`integral_cubicSum`), so the main term of the time integral is `𝓘₁` (`integral_main`).
The integral of the error over the levels is bounded because `ε^{1/2} K` is (`integral_error_le`).
-/

public section

open MeasureTheory Finset

namespace Phi44Eps.Proofs.LongWave

variable {B : LowerBlock}

section

variable (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀)
include hε hε1 hr

/-- `∂_s ∑ Ψ_{s,t}³ = 3 α ∑ (G_s⁰𝒦_{s,t}) (G_s⁰𝒞_{s,t})²`. -/
private theorem hasDerivAt_sum_psi (s t : ℝ) : HasDerivAt (fun s' => ∑ z, B.op (B.symPsi s' t) z ^ 3) (3 * (B.α * cubicSum B s t)) s := by
  have h1 (z : TorusSite B.N) : HasDerivAt (fun s' => B.op (B.symPsi s' t) z) (B.α * B.op (B.symG s * B.symKer s t) z) s :=
    (LowerKernel.hasDerivAt_torusLaplaceKernel (S := fun s' => B.symPsi s' t) (fun X hX => (psiRelations B hε.le hε1 hr s t X hX).1) z).congr_deriv
      (LowerKernel.torusLaplaceKernel_const_mul _ _ _)
  have h2 : B.op (B.symG s * B.symCov s t) = B.op (B.symPsi s t) := LowerKernel.torusLaplaceKernel_congr fun X hX => (psiRelations B hε.le hε1 hr s t X hX).2
  refine (HasDerivAt.fun_sum fun z _ => (h1 z).pow 3).congr_deriv ?_
  rw [cubicSum, h2, mul_sum, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  push_cast
  ring

/-- The cubic sum is continuous in the lower level. -/
theorem continuous_cubicSum (t : ℝ) : Continuous fun s => cubicSum B s t := by
  have hD {X : ℝ} (hX : 0 ≤ X) : Continuous fun s => B.symD s X := continuous_iff_continuousAt.2 fun s => (LowerKernel.hasDerivAt_symD hε hε1 hr s hX).continuousAt
  have hG {X : ℝ} (hX : 0 ≤ X) : Continuous fun s => B.symG s X := LowerFree.continuous_symG hε hε1 hr hX
  have hK {X : ℝ} (hX : 0 ≤ X) : Continuous fun s => (B.symG s * B.symKer s t) X := by
    have h1 := hG hX
    have h2 := LowerFree.continuous_symHeat B X
    simp only [Pi.mul_apply, LowerBlock.symKer, LowerBlock.symU]
    fun_prop
  have hC {X : ℝ} (hX : 0 ≤ X) : Continuous fun s => (B.symG s * B.symCov s t) X := by
    have h1 := hG hX
    have h2 := hD hX
    simp only [Pi.mul_apply, LowerBlock.symCov]
    fun_prop
  have hop {S : ℝ → ℝ → ℝ} (h : ∀ X, 0 ≤ X → Continuous fun s => S s X) (z : TorusSite B.N) : Continuous fun s => B.op (S s) z :=
    continuous_const.mul (continuous_finsetSum _ fun k _ => (h _ (Fourier.lapSymbol_nonneg _)).mul continuous_const)
  exact continuous_finsetSum _ fun z _ => (hop (fun _ hX => hK hX) z).mul ((hop (fun _ hX => hC hX) z).pow 2)

/-- **Step 4** (line 9115): `α ∫₀ᵗ ∑ (G_s⁰𝒦_{s,t}) (G_s⁰𝒞_{s,t})² ds = ⅓ ∑ Ψ_{t,t}³`. -/
theorem integral_cubicSum (t : ℝ) : B.α * ∫ s in (0 : ℝ)..t, cubicSum B s t = 1 / 3 * ∑ z, B.op (B.symPsi t t) z ^ 3 := by
  have hc := continuous_cubicSum hε hε1 hr t
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => hasDerivAt_sum_psi hε hε1 hr s t) ((by fun_prop : Continuous fun s => 3 * (B.α * cubicSum B s t)).intervalIntegrable _ _)
  have h2 (z : TorusSite B.N) : B.op (B.symPsi 0 t) z = 0 := by
    rw [B.symPsi_zero]
    simp [LowerBlock.op, torusLaplaceKernel]
  simp only [h2, intervalIntegral.integral_const_mul] at h1
  simp only [zero_pow three_ne_zero, sum_const_zero, sub_zero] at h1
  linarith

/-- The main term of the inner integral, continuous in the upper level. -/
theorem continuous_main : Continuous fun t => 2 * B.gStar * (B.σ t * B.len t ^ (-B.ε) * ∑ z, B.op (B.symPsi t t) z ^ 3) :=
  continuous_const.mul (((LowerIdentity.continuous_sigma hε hr).mul ((LowerIdentity.continuous_len B).rpow_const fun t => Or.inl (B.len_pos hr t).ne')).mul (LowerConst.continuous_sum_psi hε hε1 hr))

end

/-! ### The error -/

/-- `∫₀ᵗ e^{-a(t-s)} ds ≤ 1/a`. -/
private theorem integral_exp_le {a : ℝ} (ha : 0 < a) (t : ℝ) : ∫ s in (0 : ℝ)..t, Real.exp (-(a * (t - s))) ≤ a⁻¹ := by
  have h1 (s : ℝ) : HasDerivAt (fun s => a⁻¹ * Real.exp (-(a * (t - s)))) (Real.exp (-(a * (t - s)))) s := by
    have h2 : HasDerivAt (fun s => -(a * (t - s))) a s := ((((hasDerivAt_id s).const_sub t).const_mul a).neg).congr_deriv (by ring)
    refine (h2.exp.const_mul a⁻¹).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h1 s) ((by fun_prop : Continuous fun s => Real.exp (-(a * (t - s)))).intervalIntegrable _ _), sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
  exact sub_le_self _ (by positivity)

/-- `∫₀ᵀ e^{-t/2} dt ≤ 2`. -/
private theorem integral_exp_half_le (T : ℝ) : ∫ t in (0 : ℝ)..T, Real.exp (-(t / 2)) ≤ 2 := by
  have h1 (s : ℝ) : HasDerivAt (fun s => -2 * Real.exp (-(s / 2))) (Real.exp (-(s / 2))) s := by
    have h2 : HasDerivAt (fun s : ℝ => -(s / 2)) (-(1 / 2)) s := ((hasDerivAt_id s).div_const 2).neg
    refine (h2.exp.const_mul (-2)).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h1 s) ((by fun_prop : Continuous fun s => Real.exp (-(s / 2))).intervalIntegrable _ _), zero_div, neg_zero, Real.exp_zero]
  linarith [Real.exp_pos (-(T / 2))]

/-- The inner integral of the error (line 9114). -/
theorem inner_error_le {ε a t : ℝ} (hε : 0 ≤ ε) (ha : 1 ≤ a) (ht : 0 ≤ t) : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * (ε + Real.exp (-(a * s / 2))) ≤ ε + 2 * Real.exp (-(t / 2)) := by
  have c1 : Continuous fun s => ε * Real.exp (-(1 * (t - s))) := by fun_prop
  have c2 : Continuous fun s => Real.exp (-(t / 2)) * Real.exp (-(1 / 2 * (t - s))) := by fun_prop
  refine (intervalIntegral.integral_mono_on ht ((by fun_prop : Continuous fun s => Real.exp (-(t - s)) * (ε + Real.exp (-(a * s / 2)))).intervalIntegrable _ _) ((c1.add c2).intervalIntegrable _ _) fun s hs => ?_).trans ?_
  · have h1 : Real.exp (-(t - s)) * Real.exp (-(a * s / 2)) ≤ Real.exp (-(t / 2)) * Real.exp (-(1 / 2 * (t - s))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith only [hs.1, ha])
    simp only [Pi.add_apply]
    rw [one_mul, mul_add]
    linarith
  · simp only [Pi.add_apply]
    rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h1 := integral_exp_le one_pos t
    have h2 := integral_exp_le (show (0 : ℝ) < 1 / 2 by norm_num) t
    rw [inv_one] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 hε
    have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(t / 2))).le
    rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h4
    linarith

/-- The integral of the error over all levels (line 9114): `ε K` is bounded. -/
theorem outer_error_le (hε : 0 < B.ε) (hε1 : B.ε ≤ 1) : ∫ t in (0 : ℝ)..B.last, (B.ε + 2 * Real.exp (-(t / 2))) ≤ 5 := by
  have h1 : B.last ≤ B.ε ^ (-(1 / 2) : ℝ) := by
    have h := (Nat.ceil_lt_add_one (Real.rpow_nonneg hε.le (-(1 / 2) : ℝ))).le
    rw [LowerBlock.last]
    exact sub_le_iff_le_add.2 h
  have h2 : B.last * B.ε ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right h1 hε.le).trans ?_
    nth_rewrite 2 [← Real.rpow_one B.ε]
    rw [← Real.rpow_add hε]
    exact Real.rpow_le_one hε.le hε1 (by norm_num)
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) ((by fun_prop : Continuous fun t : ℝ => 2 * Real.exp (-(t / 2))).intervalIntegrable _ _), intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul]
  linarith [integral_exp_half_le B.last]

end Phi44Eps.Proofs.LongWave
