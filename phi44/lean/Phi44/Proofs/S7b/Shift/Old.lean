module

public import Phi44.Proofs.S7b.Shift.OldEnvelope
public import Phi44.Proofs.S7b.Shift.OldIntegral
public import Phi44.Proofs.S7b.Shift.OldSplit
import Phi44.Proofs.S7b.Shift.Mean

/-! The old transported difference at one step (paper lines 1622–1631),
using the column and growth bounds for the conditional law. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n] {μ : Measure (TorusField (b * n))}
variable [IsProbabilityMeasure μ]

private theorem shift_envGrowth_rate {N : ℕ} [NeZero N] {r t : ℝ} (hrt : r ≤ t)
    {w : TorusField N} (hw : ∀ a, 0 ≤ w a) {k : ℕ} (xs : Fin k → TorusSite N)
    (z : TorusField N) : envGrowth t w xs z ≤ envGrowth r w xs z := by
  unfold envGrowth
  apply Finset.sum_le_sum
  intro a _
  have hn : ∀ i, 0 ≤ torusDist a (xs i) := fun i => coercive_dist_nonneg _ _
  have h₁ : -t * (∑ i, torusDist a (xs i)) ≤ -r * (∑ i, torusDist a (xs i)) :=
    mul_le_mul_of_nonneg_right (neg_le_neg hrt) (Finset.sum_nonneg fun i _ => hn i)
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₁) (hw a)
  · apply Finset.sum_le_sum
    intro u _
    exact Real.exp_le_exp.mpr (add_le_add_left
      (mul_le_mul_of_nonneg_right (neg_le_neg hrt) (coercive_dist_nonneg _ _)) _)
  · exact Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
  · exact mul_nonneg (hw a) (Real.exp_nonneg _)

private theorem shift_envGrowth_swap {N : ℕ} [NeZero N] (r : ℝ)
    (w z : TorusField N) (x y : TorusSite N) :
    envGrowth r w ![x, y] z = envGrowth r w ![y, x] z := by
  simp only [envGrowth, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_comm]

/-- An old difference dominated by the inductive envelope contracts with
two deterministic columns, with a linear error in the column fluctuation. -/
theorem shift_old_estimate (hb : Odd b) {r t D C V E L B A M₄ : ℝ} (hr : 0 < r)
    (htr : r + r ≤ t) (ht : t ≤ (r * (b : ℝ) / 3) / 2)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hV : 0 ≤ V) (hE : 0 < E) (hB : 0 ≤ B)
    (hA : 0 ≤ A) (hM₄ : 0 ≤ M₄) (hL : 0 ≤ L)
    (w : TorusField (b * n)) (hw : ∀ a, 0 ≤ w a) (wbar : TorusField n)
    (hwb : ∀ a, ∑ x ∈ Finset.univ.filter (inBlock b a), w x ≤ D * wbar a)
    (z' : TorusField n) (zbar : TorusField (b * n))
    (J : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite n) ℝ)
    (v : Matrix (TorusSite (b * n)) (TorusSite n) ℝ)
    (F : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ)
    (hF : ∀ x x', AEStronglyMeasurable (fun φ => F φ x x') μ)
    (hdom : ∀ φ x x', |F φ x x'| ≤ B * envGrowth t (fun a => √(w a)) ![x, x'] φ)
    (U : TorusField (b * n)) (hU : ∀ s, 0 ≤ U s)
    (hJ : ∀ x y, MemLp (fun φ => J φ x y) 4 μ)
    (hJn : ∀ x y, lpNorm (fun φ => J φ x y) 4 μ ≤ C * shiftKernel (r + r) x (scaleSite b y))
    (hv : ∀ x y, |v x y| ≤ V * shiftKernel (r + r) x (scaleSite b y))
    (hδ : ∀ x y, MemLp (fun φ => J φ x y - v x y) 4 μ)
    (hδn : ∀ x y, lpNorm (fun φ => J φ x y - v x y) 4 μ ≤ A * ∑ s,
      shiftKernel (r + r) x s * shiftKernel (r + r) s (scaleSite b y) * U s)
    (hExp : ∀ x, MemLp (fun φ => Real.exp |φ x|) 2 μ)
    (hExpn : ∀ x, lpNorm (fun φ => Real.exp |φ x|) 2 μ ≤ U x)
    (hmean : ∀ x, (∫ φ, Real.exp |φ x| ∂μ) ≤ E * Real.exp |zbar x|)
    (hUn : ∀ s u, U s * U u ≤ M₄ *
      ((∑ h, shiftKernel (r + r) s (scaleSite b h) * Real.exp |z' h|) +
       (∑ h, shiftKernel (r + r) u (scaleSite b h) * Real.exp |z' h|)))
    (hcontract : ∀ f : (Fin 2 → TorusSite (b * n)) → ℝ,
      (∀ xs, |f xs| ≤ envGrowth t (fun a => √(w a)) xs zbar) → ∀ y : Fin 2 → TorusSite n,
        |contract (fun _ => v) f y| ≤ L * envGrowth (4 * t) (fun a => √(wbar a)) y z')
    (y z : TorusSite n) :
    |∫ φ, ((J φ)ᵀ * F φ * J φ) y z ∂μ| ≤
      (B * (E * L + A * (C + V) * M₄ * 2 *
        (coerciveExpMass r ^ 4 * ((b : ℝ) ^ 2 * √D * Real.exp (r * (b : ℝ) / 3) ^ 3)))) *
        envGrowth t (fun a => √(wbar a)) ![y, z] z' := by
  let G := fun a => √(wbar a)
  let d := fun φ x y => J φ x y - v x y
  let M := coerciveExpMass r ^ 4 * ((b : ℝ) ^ 2 * √D * Real.exp (r * (b : ℝ) / 3) ^ 3)
  let env' := envGrowth t G ![y, z] z'
  have hf (x x') := shift_old_envelope_lp (μ := μ) (p := 2) (by norm_num) hB
    (fun a => √(w a)) U (fun _ => Real.sqrt_nonneg _) hExp hExpn x x' (hF x x')
    (fun φ => (hdom φ x x').trans (mul_le_mul_of_nonneg_left
      (shift_envGrowth_rate htr (fun _ => Real.sqrt_nonneg _) ![x, x'] φ) hB))
  have hleft := shift_old_error_integral hb hr ht hD hA hC hB hM₄ w wbar
    hw hwb y z z' (fun φ x => d φ x y) (fun φ x' => J φ x' z)
    (fun φ x x' => F φ x x') (fun x => hδ x y) (fun x' => hJ x' z)
    (fun x x' => (hf x x').1) U hU (fun x => hδn x y) (fun x' => hJn x' z)
    (fun x x' => (hf x x').2) hUn
  have hvLp (x : TorusSite (b * n)) (y : TorusSite n) :
      MemLp (fun _ : TorusField (b * n) => v x y) 4 μ := memLp_const _
  have hvnorm (x : TorusSite (b * n)) (y : TorusSite n) :
      lpNorm (fun _ : TorusField (b * n) => v x y) 4 μ ≤ V * shiftKernel (r + r) x (scaleSite b y) := by
    simpa only [lpNorm_const (by norm_num : (4 : ℝ≥0∞) ≠ 0) (MeasureTheory.IsProbabilityMeasure.ne_zero μ),
      Measure.real, measure_univ, ENNReal.toReal_one, Real.one_rpow, mul_one, Real.norm_eq_abs] using hv x y
  have hf' (x x' : TorusSite (b * n)) :
      lpNorm (fun φ => F φ x' x) 2 μ ≤ B *
        ∑ a, √(w a) * shiftKernel (r + r) a x * shiftKernel (r + r) a x' *
          ∑ u, shiftKernel (r + r) a u * U u := by
    simpa only [mul_right_comm (√(w _) )] using (hf x' x).2
  have hright := shift_old_error_integral hb hr ht hD hA hV hB hM₄ w wbar
    hw hwb z y z' (fun φ x => d φ x z) (fun _ x' => v x' y)
    (fun φ x x' => F φ x' x) (fun x => hδ x z) (fun x' => hvLp x' y)
    (fun x x' => (hf x' x).1) U hU (fun x => hδn x z) (fun x' => hvnorm x' y) hf' hUn
  have hleftM : Integrable (fun φ => ((J φ - v)ᵀ * F φ * J φ) y z) μ ∧
      |∫ φ, ((J φ - v)ᵀ * F φ * J φ) y z ∂μ| ≤ (A * C * B * M₄ * 2 * M) * env' := by
    simpa only [shift_matrix_contraction, d, Matrix.sub_apply, M, env', G] using hleft
  have hrightM : Integrable (fun φ => (vᵀ * F φ * (J φ - v)) y z) μ ∧
      |∫ φ, (vᵀ * F φ * (J φ - v)) y z ∂μ| ≤ (A * V * B * M₄ * 2 * M) * env' := by
    have heq (φ : TorusField (b * n)) :
        (vᵀ * F φ * (J φ - v)) y z =
          ∑ x, ∑ x', d φ x z * v x' y * F φ x' x := by
      rw [shift_matrix_contraction, Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by
        simp only [d, Matrix.sub_apply, mul_comm (v x' y)]
    have he := shift_envGrowth_swap t (fun a => √(wbar a)) z' z y
    simpa only [heq, he, M, env', G] using hright
  have hmain : Integrable (fun φ => (vᵀ * F φ * v) y z) μ := by
    simp only [shift_matrix_contraction]
    exact integrable_finsetSum _ (fun x _ => integrable_finsetSum _ (fun x' _ =>
      (shift_old_holder (hvLp x y) (hvLp x' z) (hf x x').1).1))
  have hs (xs : Fin 2 → TorusSite (b * n)) : ![xs 0, xs 1] = xs := by
    funext j
    fin_cases j <;> rfl
  have havg := shift_old_deterministic (μ := μ) hB hE (fun a => Real.sqrt_nonneg (w a)) G zbar z' v
    (fun φ xs => F φ (xs 0) (xs 1)) (fun xs => memLp_one_iff_integrable.mp
      ((hf (xs 0) (xs 1)).1.mono_exponent (by norm_num))) (fun φ xs => by
        simpa only [hs] using hdom φ (xs 0) (xs 1))
    (fun x => memLp_one_iff_integrable.mp ((hExp x).mono_exponent (by norm_num))) hmean hcontract ![y, z]
  simp only [shift_contract_two] at havg
  have hm : |∫ φ, (vᵀ * F φ * v) y z ∂μ| ≤ E * B * L * env' :=
    havg.trans (mul_le_mul_of_nonneg_left (shift_envGrowth_rate
      (by linarith only [htr, hr] : t ≤ 4 * t) (fun a => Real.sqrt_nonneg (wbar a)) ![y, z] z')
      (mul_nonneg (mul_nonneg hE.le hB) hL))
  rw [shift_old_integral_split J v F y z hleftM.1 hrightM.1 hmain]
  calc
    _ ≤ (|∫ φ, ((J φ - v)ᵀ * F φ * J φ) y z ∂μ| +
        |∫ φ, (vᵀ * F φ * (J φ - v)) y z ∂μ|) + |∫ φ, (vᵀ * F φ * v) y z ∂μ| :=
      (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ ((A * C * B * M₄ * 2 * M) * env' + (A * V * B * M₄ * 2 * M) * env') + E * B * L * env' :=
      add_le_add (add_le_add hleftM.2 hrightM.2) hm
    _ = _ := by unfold M env' G; ring

end Phi44.Proofs
