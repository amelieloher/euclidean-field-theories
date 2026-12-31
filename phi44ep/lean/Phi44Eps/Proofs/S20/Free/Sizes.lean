module

public import Phi44Eps.Statements.S20.GainStatements
public import Phi44Eps.Proofs.S20.Free.Pathwise
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S20.Free.Solution
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Free
import Phi44Eps.Proofs.S20.Kernels.Heat
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Tangent.Expansion
import Phi44Eps.Proofs.S20.Tangent.Flow
import Phi44Eps.Proofs.S20.Tangent.Linear
import Phi44Eps.Proofs.S20.Weights.Covariance

/-!
# The means and the variances of the free chain

Paper `paper/phi44eps.tex`, the last sentences of the proof of Lemma 20.9 (lines 8986–8990). All bounds are on kernels.

* `mean_le`: `(d_t/d_0) |𝒰⁰_{0,t} k| ≤ C e^{-(3-α)t/2} r_t^{-(3+α)/2} ρ_0`; `mean_u_le`: `d_0⁻¹ |f_t 𝒰⁰_{0,t} k| ≤ C E e^{-αt} r_t^{-(3-α)/2} ρ_0` if `∑ |f_t 𝒰⁰_{0,t}| (1+|x|/r_0) ≤ E e^{-αt}`.
* `variance_le`: the kernel of `(D_t - D_0)(A + D_t) G_0⁰` at `0` is at most `C r_t^{-(3+α)}`. Its symbol is `∫₀ᵗ α d_t e^{α(t-s)} (𝒰⁰_{s,t})² e^{-r_s²X} ds`, the kernel of `𝒰⁰_{s,t}` is a probability density and
  that of `e^{r_s²Δ}` is at most `C r_s⁻³`. The paper treats the zero wave and the other waves separately; here this is not necessary.
* `variance_u_le`: the kernel `𝒞ᵘ_{t,t} = d_t⁻¹ f_t 𝒞_{t,t}` at `0`.
-/

public section

open Finset
open scoped Matrix

namespace Phi44Eps.Proofs.LowerFree

open LowerKernel MovingWeights LowerTangent

variable {B : LowerBlock}

/-! ### The mass `d_t` -/

/-- `d_t` and `r_t^{-α}` are comparable. -/
theorem exists_d_bounds : ∃ M : ℝ, 0 < M ∧ ∀ B : LowerBlock, 0 < B.ε → B.ε ≤ 1 / 5 → 0 < B.r₀ → ∀ t, (B.d t)⁻¹ ≤ M * B.len t ^ B.α ∧ B.d t ≤ M * B.len t ^ (-B.α) := by
  obtain ⟨m, hm, M, hM, h⟩ := KernelBounds.exists_Gamma_bounds
  refine ⟨max M m⁻¹, lt_max_of_lt_left hM, fun B hε hε1 hr t => ?_⟩
  have hl := B.len_pos hr t
  have hα := alpha_bounds hε hε1
  obtain ⟨h1, h2⟩ := h (1 - B.α / 2) ⟨by linarith, by linarith⟩
  have hd : B.d t = (Real.Gamma (1 - B.α / 2))⁻¹ * B.len t ^ (-B.α) := by
    unfold LowerBlock.d cutMass LowerBlock.α
    rw [div_eq_mul_inv, mul_comm]
  have hd' : (B.d t)⁻¹ = Real.Gamma (1 - B.α / 2) * B.len t ^ B.α := by rw [hd, mul_inv, inv_inv, Real.rpow_neg hl.le, inv_inv]
  constructor
  · rw [hd']
    exact mul_le_mul_of_nonneg_right (h2.trans (le_max_left _ _)) (Real.rpow_nonneg hl.le _)
  · rw [hd]
    exact mul_le_mul_of_nonneg_right ((inv_anti₀ hm h1).trans (le_max_right _ _)) (Real.rpow_nonneg hl.le _)

/-! ### The means -/

/-- A convolution with a value `k` of `h_0`. -/
theorem abs_mulVec_value_le (hr : 0 < B.r₀) {E : ℝ} (S : ℝ → ℝ) (hE : wsum (B.len 0) 1 (B.op S) ≤ E) (k : B.Fld) (x : TorusSite B.N) :
    |(B.mat S *ᵥ k) x| ≤ E * (B.len 0 ^ (-((3 + B.α) / 2)) * B.ρ 0 k x) := by
  have hl := B.len_pos hr 0
  have hs : 0 ≤ B.len 0 ^ (-((3 + B.α) / 2)) * B.ρ 0 k x := mul_nonneg (Real.rpow_nonneg hl.le _) (zero_le_one.trans (one_le_rho hr 0 k x))
  rw [Matrix.mulVec, dotProduct]
  calc _ ≤ ∑ y, |B.op S (x - y)| * wt (B.len 0) (x - y) ^ 1 * (B.len 0 ^ (-((3 + B.α) / 2)) * B.ρ 0 k x) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
        rw [abs_mul, mat_apply]
        exact (mul_le_mul_of_nonneg_left (abs_value_le hr 0 k x y) (abs_nonneg _)).trans_eq (by ring)
    _ = wsum (B.len 0) 1 (B.op S) * (B.len 0 ^ (-((3 + B.α) / 2)) * B.ρ 0 k x) := by
        rw [← sum_mul, wsum, ← (Equiv.subLeft x).sum_comp fun y => |B.op S y| * wt (B.len 0) y ^ 1]
        rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right hE hs

/-- **The mean of `h⁰_t`** given `h_0 = k`. -/
theorem mean_le (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) {t E : ℝ} (hE : wsum (B.len 0) 9 (B.op (B.symU 0 t)) ≤ E) (k : B.Fld) (x : TorusSite B.N) :
    |B.d t / B.d 0 * (B.mat (B.symU 0 t) *ᵥ k) x| ≤ E * Real.exp (-((3 - B.α) * t / 2)) * B.len t ^ (-((3 + B.α) / 2)) * B.ρ 0 k x := by
  have h1 := abs_mulVec_value_le hr _ ((wsum_mono_pow (B.len_pos hr 0) (by norm_num : 1 ≤ 9) _).trans hE) k x
  have h2 := exp_mul_len_rpow hr (0 : ℝ) t
  rw [sub_zero] at h2
  rw [d_div_d hε1 hr, sub_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq ?_
  rw [show -((3 - B.α) * t / 2) = -((3 - B.α) / 2 * t) by ring]
  linear_combination E * B.ρ 0 k x * h2

/-- **The mean of `u⁰_t`** given `h_0 = k`. -/
theorem mean_u_le (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) {t E M : ℝ} (ht : 0 ≤ t) (hE0 : 0 ≤ E) (hM : 0 ≤ M) (hd : (B.d 0)⁻¹ ≤ M * B.len 0 ^ B.α)
    (hE : wsum (B.len 0) 1 (B.op (B.symF t * B.symU 0 t)) ≤ E * Real.exp (-(B.α * t))) (k : B.Fld) (x : TorusSite B.N) :
    |B.u t (fun y => B.d t / B.d 0 * (B.mat (B.symU 0 t) *ᵥ k) y) x| ≤ M * E * Real.exp (-(B.α * t)) * B.len t ^ (-((3 - B.α) / 2)) * B.ρ 0 k x := by
  have hα := alpha_bounds hε hε1
  have hdt := d_pos hε hε1 hr t
  have hd0 := d_pos hε hε1 hr 0
  have hl := B.len_pos hr 0
  have hρ := zero_le_one.trans (one_le_rho hr 0 k x)
  have h1 := abs_mulVec_value_le hr _ hE k x
  have h2 : B.u t (fun y => B.d t / B.d 0 * (B.mat (B.symU 0 t) *ᵥ k) y) x = (B.d 0)⁻¹ * (B.mat (B.symF t * B.symU 0 t) *ᵥ k) x := by
    change (B.d t)⁻¹ * (B.mat (B.symF t) *ᵥ ((B.d t / B.d 0) • (B.mat (B.symU 0 t) *ᵥ k))) x = _
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mat_mulVec_mulVec]
    field_simp
  have h3 : B.len 0 ^ B.α * B.len 0 ^ (-((3 + B.α) / 2)) = B.len 0 ^ (-((3 - B.α) / 2)) := by
    rw [← Real.rpow_add hl]
    congr 1
    ring
  have h4 : B.len 0 ^ (-((3 - B.α) / 2)) ≤ B.len t ^ (-((3 - B.α) / 2)) := Real.rpow_le_rpow_of_nonpos (B.len_pos hr t) (len_anti hr ht) (by linarith)
  have hs := Real.rpow_nonneg hl.le (-((3 + B.α) / 2))
  have he := Real.exp_pos (-(B.α * t))
  rw [h2, abs_mul, abs_of_pos (inv_pos.2 hd0)]
  calc _ ≤ M * B.len 0 ^ B.α * (E * Real.exp (-(B.α * t)) * (B.len 0 ^ (-((3 + B.α) / 2)) * B.ρ 0 k x)) :=
        mul_le_mul hd h1 (abs_nonneg _) (mul_nonneg hM (Real.rpow_nonneg hl.le _))
    _ = M * E * Real.exp (-(B.α * t)) * B.len 0 ^ (-((3 - B.α) / 2)) * B.ρ 0 k x := by rw [← h3]; ring
    _ ≤ _ := by gcongr

/-! ### The variances -/

private theorem op_mul_abs_le (S T : ℝ → ℝ) {b : ℝ} (hT : ∀ y, |B.op T y| ≤ b) (x : TorusSite B.N) : |B.op (fun X => S X * T X) x| ≤ (∑ y, |B.op S y|) * b := by
  rw [LowerBlock.op, torusLaplaceKernel_mul, ← (Equiv.subLeft x).sum_comp fun y => |B.op S y|, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hT y) (abs_nonneg _)

private theorem heat_sup : ∃ C : ℝ, 0 < C ∧ ∀ (B : LowerBlock) (s : ℝ), 1 ≤ B.len s → B.len s ≤ B.N → ∀ y, |B.op (B.symHeat s) y| ≤ C * (B.len s ^ 3)⁻¹ := by
  obtain ⟨C, hC, h⟩ := heatPower_le 0 0 0
  refine ⟨C, hC, fun B s h1 h2 y => ?_⟩
  have h3 := h B.N (B.len s) h1 h2 [] rfl y
  simp only [diffs_nil, pow_zero, one_mul, add_zero, inv_one, mul_one] at h3
  exact h3

/-- **The variance of `h⁰_t`** given `h_0`. -/
theorem variance_le : ∃ C : ℝ, 0 < C ∧ ∀ B : LowerBlock, 0 < B.ε → B.ε ≤ 1 / 5 → 0 < B.r₀ → B.len 0 ≤ B.N → ∀ t, 0 ≤ t → 1 ≤ B.len t →
    |B.op (fun X => (B.symD t X - B.symD 0 X) * (B.symA X + B.symD t X) * B.symG 0 X) 0| ≤ C * B.len t ^ (-(3 + B.α)) := by
  obtain ⟨Ch, hCh, hheat⟩ := heat_sup
  obtain ⟨M, hM, hd⟩ := exists_d_bounds
  obtain ⟨_, _, hU⟩ := freePropagator 0
  refine ⟨2 * M * Ch, by positivity, fun B hε hε1 hr hN t ht hlt => ?_⟩
  have hα := alpha_bounds hε hε1
  have hl := B.len_pos hr t
  have hdt := d_pos hε hε1 hr t
  set A : ℝ := 2 * B.d t * Ch * (B.len t ^ 3)⁻¹ with hA
  have hA0 : 0 ≤ A := by positivity
  -- the symbol along `s`
  let S : ℝ → ℝ → ℝ := fun s X => symW B t X * symW B t X * (B.symG 0 X - B.symG s X)
  let S' : ℝ → ℝ → ℝ := fun s X => B.α * B.d s * Real.exp (B.α * (t - s)) ^ 2 * (B.symU s t X * (B.symU s t X * B.symHeat s X))
  have hS (s : ℝ) (X : ℝ) (hX : 0 ≤ X) : HasDerivAt (fun s => S s X) (S' s X) s := by
    refine (((hasDerivAt_symG hε hε1 hr s hX).const_sub (B.symG 0 X)).const_mul (symW B t X * symW B t X)).congr_deriv ?_
    have he : Real.exp (B.α * (t - s)) * Real.exp (-(B.α * (t - s))) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simp only [S', LowerBlock.symU, symW]
    linear_combination (-(B.α * B.d s * (B.symA X + B.symD t X) ^ 2 * B.symG s X ^ 2 * B.symHeat s X) * (Real.exp (B.α * (t - s)) * Real.exp (-(B.α * (t - s))) + 1)) * he
  have h0 : B.op (S 0) 0 = 0 := by
    have h : S 0 = fun X => 0 * S 0 X := by funext X; simp [S]
    rw [h, op_const_mul]
    exact zero_mul _
  have ht' : B.op (fun X => (B.symD t X - B.symD 0 X) * (B.symA X + B.symD t X) * B.symG 0 X) = B.op (S t) := by
    refine op_congr B fun X hX => ?_
    have h1 := symG_mul_den hε hε1 hr t hX
    have h2 := symG_mul_den hε hε1 hr 0 hX
    simp only [S, symW]
    linear_combination (B.symA X + B.symD t X) * h1 - (B.symA X + B.symD t X) * h2
  have hbound (s : ℝ) (hs : s ∈ Set.Icc 0 t) : |B.op (S' s) 0| ≤ A * Real.exp (s - t) := by
    have hls := len_anti hr hs.2
    have hls0 := B.len_pos hr s
    obtain ⟨-, -, hp, hsum, -⟩ := hU B hε hε1 hr s t hs.2 hlt
    have h1 : ∑ y, |B.op (B.symU s t) y| = 1 := (sum_congr rfl fun y _ => abs_of_nonneg (hp y).2.2).trans hsum
    have h2 := op_mul_abs_le (B.symU s t) (B.symHeat s) (hheat B s (hlt.trans hls) ((len_anti hr hs.1).trans hN))
    have h3 := op_mul_abs_le (B.symU s t) (fun X => B.symU s t X * B.symHeat s X) h2 0
    rw [h1, one_mul, one_mul] at h3
    have hds := d_pos hε hε1 hr s
    simp only [S']
    rw [op_const_mul, abs_mul, abs_of_nonneg (by have := hα.1; positivity)]
    have h4 : B.d s * Real.exp (B.α * (t - s)) ^ 2 * (B.len s ^ 3)⁻¹ = B.d t * (B.len t ^ 3)⁻¹ * Real.exp ((3 - B.α) * (s - t)) := by
      rw [d_eq_mul hr s t, len_eq_mul B s t, mul_pow, mul_inv, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_neg]
      have h5 : Real.exp ((3 - B.α) * (s - t)) = Real.exp (-(B.α * (t - s))) * Real.exp ((2 : ℕ) * (B.α * (t - s))) * Real.exp (-((3 : ℕ) * (t - s))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [h5]
      ring
    have h6 : Real.exp ((3 - B.α) * (s - t)) ≤ Real.exp (s - t) := Real.exp_le_exp.2 (by nlinarith [hs.2])
    calc _ ≤ B.α * B.d s * Real.exp (B.α * (t - s)) ^ 2 * (Ch * (B.len s ^ 3)⁻¹) := mul_le_mul_of_nonneg_left h3 (by have := hα.1; positivity)
      _ = B.α * Ch * (B.d s * Real.exp (B.α * (t - s)) ^ 2 * (B.len s ^ 3)⁻¹) := by ring
      _ = B.α * Ch * (B.d t * (B.len t ^ 3)⁻¹) * Real.exp ((3 - B.α) * (s - t)) := by rw [h4]; ring
      _ ≤ 2 * Ch * (B.d t * (B.len t ^ 3)⁻¹) * Real.exp (s - t) := by
          gcongr
          linarith
      _ = _ := by rw [hA]; ring
  have hB (s : ℝ) : HasDerivAt (fun s => A * Real.exp (s - t)) (A * Real.exp (s - t)) s := by
    have h : HasDerivAt (fun s => s - t) 1 s := (hasDerivAt_id s).sub_const t
    exact (h.exp.const_mul A).congr_deriv (by ring)
  have h := abs_sub_le_of_deriv ht (fun s _ => hasDerivAt_torusLaplaceKernel (N := B.N) (fun X hX => hS s X hX) 0) (fun s _ => hB s) hbound
  change |B.op (S t) 0 - B.op (S 0) 0| ≤ _ at h
  rw [h0, sub_zero, sub_self, Real.exp_zero, mul_one] at h
  rw [ht']
  refine (h.trans (sub_le_self _ (by positivity))).trans ?_
  have h7 : B.len t ^ (-(3 + B.α)) = (B.len t ^ 3)⁻¹ * B.len t ^ (-B.α) := by
    rw [neg_add, Real.rpow_add hl, Real.rpow_neg hl.le 3, Real.rpow_ofNat]
  calc A = 2 * Ch * (B.len t ^ 3)⁻¹ * B.d t := by rw [hA]; ring
    _ ≤ 2 * Ch * (B.len t ^ 3)⁻¹ * (M * B.len t ^ (-B.α)) := mul_le_mul_of_nonneg_left (hd B hε hε1 hr t).2 (by positivity)
    _ = _ := by rw [h7]; ring

/-- **The variance of `u⁰_t`** given `h_0`. -/
theorem variance_u_le (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) {t M E A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hd : (B.d t)⁻¹ ≤ M * B.len t ^ B.α)
    (hE : wsum (B.len t) 9 (B.fKer t) ≤ E) (hC : ∀ x, |B.op (B.symCov t t) x| ≤ A * B.len t ^ (-3 : ℝ)) :
    |B.op (B.symCovU t t) 0| ≤ M * E * A * B.len t ^ (-(3 - B.α)) := by
  have hl := B.len_pos hr t
  have hdt := d_pos hε hε1 hr t
  have h1 : B.symCovU t t = fun X => (B.d t)⁻¹ * (B.symF t X * B.symCov t t X) := by
    funext X
    simp only [LowerBlock.symCovU, min_self, max_self]
    ring
  have h2 : ∑ y, |B.op (B.symF t) y| ≤ E := by
    refine le_trans (le_of_eq ?_) ((wsum_mono_pow hl (Nat.zero_le 9) (B.fKer t)).trans hE)
    simp only [wsum, pow_zero, mul_one]
    rfl
  have h3 := op_mul_abs_le (B.symF t) (B.symCov t t) hC 0
  have h4 : B.len t ^ (-(3 - B.α)) = B.len t ^ B.α * B.len t ^ (-3 : ℝ) := by
    rw [← Real.rpow_add hl]
    congr 1
    ring
  have h5 := Real.rpow_nonneg hl.le (-3)
  rw [h1, op_const_mul, abs_mul, abs_of_pos (inv_pos.2 hdt)]
  calc _ ≤ M * B.len t ^ B.α * (E * (A * B.len t ^ (-3 : ℝ))) :=
        mul_le_mul hd (h3.trans (mul_le_mul_of_nonneg_right h2 (by positivity))) (abs_nonneg _) (mul_nonneg hM (Real.rpow_nonneg hl.le _))
    _ = _ := by rw [h4]; ring

end Phi44Eps.Proofs.LowerFree
