module

public import Phi44Eps.Proofs.Foundations.Fourier.TorusCharacter
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The operation `K ↦ K + (1-𝒮) ∫₀^∞ e^{-t𝒮} K e^{-t𝒮} dt` on kernels, and its norm

Paper `paper/phi44eps.tex`, lines 8457–8489. The same operation acts on the kernel of the linear part of `Ψ` (index set `J = 𝕋`) and on that of the quadratic part (`J = 𝕋 × 𝕋`), so it is treated once, for a finite set `J` on which the torus
acts by shifts, with joint eigenvectors `χ κ` of the matrices `E t` (`Model`). All kernels are nonnegative and invariant, so the Cauchy–Schwarz inequality compares every vector `f` with the constant one (e.upper.positive),
and for the constant one the mode `κ` is multiplied by `1 + (1-σ)/(σ+τ) = (1+τ)/(σ+τ)`, where `σ` belongs to the total momentum of `κ` and `τ` to `E`. This is `Model.schur`.
-/

public section

open MeasureTheory Finset Set
open scoped ComplexConjugate

namespace Phi44Eps.Proofs.Chaos

open Fourier

/-- The matrices `W t = (1-𝒮) e^{-t𝒮}` on the torus and `E t` on `J`, the covariance `P` on `J`, and their joint eigenvectors. -/
structure Model (N : ℕ) [NeZero N] (J I : Type) [Fintype J] [Fintype I] where
  shift : TorusSite N → J ≃ J
  χ : I → J → ℂ
  mom : I → TorusSite N
  W : ℝ → TorusSite N → TorusSite N → ℝ
  E : ℝ → J → J → ℝ
  P : J → J → ℝ
  σ : TorusSite N → ℝ
  τ : I → ℝ
  c : I → ℝ
  W_nonneg : ∀ t, 0 < t → ∀ x y, 0 ≤ W t x y
  E_nonneg : ∀ t, 0 < t → ∀ i j, 0 ≤ E t i j
  P_nonneg : ∀ i j, 0 ≤ P i j
  P_symm : ∀ i j, P i j = P j i
  W_shift : ∀ t a x y, W t (x + a) (y + a) = W t x y
  E_shift : ∀ t a i j, E t (shift a i) (shift a j) = E t i j
  P_shift : ∀ a i j, P (shift a i) (shift a j) = P i j
  integrable : ∀ x a i j, IntegrableOn (fun t => W t x a * E t i j) (Ioi 0)
  W_char : ∀ t k x, ∑ a, (W t x a : ℂ) * torusChar k a = (((1 - σ k) * Real.exp (-(t * σ k)) : ℝ) : ℂ) * torusChar k x
  E_char : ∀ t κ i, ∑ j, (E t i j : ℂ) * χ κ j = (Real.exp (-(t * τ κ)) : ℂ) * χ κ i
  σ_pos : ∀ k, 0 < σ k
  σ_le : ∀ k, σ k ≤ 1
  τ_pos : ∀ κ, 0 < τ κ
  c_nonneg : ∀ κ, 0 ≤ c κ
  χ_shift : ∀ κ a j, χ κ (shift a j) = torusChar (mom κ) a * χ κ j
  χ_norm : ∀ κ j, ‖χ κ j‖ ≤ 1
  P_eq : ∀ i j, (P i j : ℂ) = ∑ κ, (c κ : ℂ) * (χ κ i * conj (χ κ j))

namespace Model

variable {N : ℕ} [NeZero N] {J I : Type} [Fintype J] [Fintype I] (M : Model N J I)

/-- `∫₀^∞ W_t(x,a) E_t(i,j) dt`. -/
noncomputable def green (x a : TorusSite N) (i j : J) : ℝ := ∫ t in Ioi (0 : ℝ), M.W t x a * M.E t i j

/-- The operation on kernels. -/
noncomputable def op (K : TorusSite N → J → ℝ) (x : TorusSite N) (j : J) : ℝ := K x j + ∑ a, ∑ i, M.green x a i j * K a i

theorem green_nonneg (x a : TorusSite N) (i j : J) : 0 ≤ M.green x a i j :=
  setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (M.W_nonneg t ht x a) (M.E_nonneg t ht i j)

/-- The operation as an integral over `t`. -/
theorem op_eq (K : TorusSite N → J → ℝ) (x : TorusSite N) (j : J) : M.op K x j = K x j + ∫ t in Ioi (0 : ℝ), ∑ a, ∑ i, M.W t x a * M.E t i j * K a i := by
  rw [op, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => (M.integrable x a i j).mul_const _]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun i _ => (M.integrable x a i j).mul_const _]
  exact sum_congr rfl fun i _ => (integral_mul_const _ _).symm

theorem op_nonneg {K : TorusSite N → J → ℝ} (hK : ∀ x j, 0 ≤ K x j) (x : TorusSite N) (j : J) : 0 ≤ M.op K x j :=
  add_nonneg (hK x j) (sum_nonneg fun a _ => sum_nonneg fun i _ => mul_nonneg (M.green_nonneg x a i j) (hK a i))

theorem abs_op_le {K K' : TorusSite N → J → ℝ} (hK : ∀ x j, |K x j| ≤ K' x j) (x : TorusSite N) (j : J) : |M.op K x j| ≤ M.op K' x j := by
  refine (abs_add_le _ _).trans (add_le_add (hK x j) ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_))))
  rw [abs_mul, abs_of_nonneg (M.green_nonneg x a i j)]
  exact mul_le_mul_of_nonneg_left (hK a i) (M.green_nonneg x a i j)

theorem op_sum (f : TorusSite N → ℝ) (U : TorusSite N → TorusSite N → J → ℝ) (x : TorusSite N) (j : J) :
    M.op (fun x j => ∑ y, f y * U x y j) x j = ∑ y, f y * M.op (fun x j => U x y j) x j := by
  simp only [op, mul_add, sum_add_distrib, mul_sum]
  congr 1
  rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => by ring

theorem op_shift (K : TorusSite N → J → ℝ) (b x : TorusSite N) (j : J) : M.op K (x + b) (M.shift b j) = M.op (fun x j => K (x + b) (M.shift b j)) x j := by
  rw [op, op, ← Equiv.sum_comp (Equiv.addRight b)]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (M.shift b)]
  refine sum_congr rfl fun i _ => ?_
  simp only [Equiv.coe_addRight, green, M.W_shift, M.E_shift]

/-! ### The modes -/

private theorem integral_exp_real {b : ℝ} (hb : 0 < b) : ∫ t in Ioi (0 : ℝ), Real.exp (-(t * b)) = b⁻¹ := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.2 hb) 0
  have h2 : (fun t : ℝ => Real.exp (-(t * b))) = fun t => Real.exp (-b * t) := funext fun t => by congr 1; ring
  rw [h2, h, mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

/-- The mode `κ` of the image of an invariant kernel. -/
private theorem op_char {u : TorusSite N → J → ℝ} (hu : ∀ a x j, u (x + a) (M.shift a j) = u x j) (κ : I) :
    ∑ j, (M.op u 0 j : ℂ) * M.χ κ j = (((1 + M.τ κ) / (M.σ (M.mom κ) + M.τ κ) : ℝ) : ℂ) * ∑ j, (u 0 j : ℂ) * M.χ κ j := by
  set σ := M.σ (M.mom κ) with hσ
  set τ := M.τ κ with hτ
  have h0 : 0 < σ + τ := add_pos (M.σ_pos _) (M.τ_pos _)
  set v := ∑ j, (u 0 j : ℂ) * M.χ κ j with hv
  have h1 (a : TorusSite N) : ∑ i, (u a i : ℂ) * M.χ κ i = torusChar (M.mom κ) a * v := by
    rw [← Equiv.sum_comp (M.shift a), hv, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have h2 := hu a 0 j
    rw [zero_add] at h2
    rw [h2, M.χ_shift]
    ring
  have hi (x a : TorusSite N) (i j : J) : Integrable (fun t => (M.W t x a : ℂ) * (M.E t i j : ℂ)) (volume.restrict (Ioi 0)) := by
    have h : Integrable (fun t => ((M.W t x a * M.E t i j : ℝ) : ℂ)) (volume.restrict (Ioi 0)) := Integrable.ofReal (M.integrable x a i j)
    simpa only [Complex.ofReal_mul] using h
  have hg (x a : TorusSite N) (i j : J) : (M.green x a i j : ℂ) = ∫ t in Ioi (0 : ℝ), (M.W t x a : ℂ) * (M.E t i j : ℂ) := by
    rw [green, ← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
  have h3 : ∑ j, ((∑ a, ∑ i, M.green 0 a i j * u a i : ℝ) : ℂ) * M.χ κ j = ∫ t in Ioi (0 : ℝ), ∑ j, ∑ a, ∑ i, (M.W t 0 a : ℂ) * (M.E t i j : ℂ) * ((u a i : ℂ) * M.χ κ j) := by
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => (hi 0 a i j).mul_const _]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => (hi 0 a i j).mul_const _]
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun i _ => (hi 0 a i j).mul_const _, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_mul_const, hg, mul_assoc]
  have h4 (t : ℝ) : ∑ j, ∑ a, ∑ i, (M.W t 0 a : ℂ) * (M.E t i j : ℂ) * ((u a i : ℂ) * M.χ κ j) = ((((1 - σ) * Real.exp (-(t * (σ + τ))) : ℝ)) : ℂ) * v := by
    calc _ = ∑ a, (M.W t 0 a : ℂ) * ∑ i, (u a i : ℂ) * ∑ j, (M.E t i j : ℂ) * M.χ κ j := by
          rw [sum_comm]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun j _ => by ring
      _ = ∑ a, (M.W t 0 a : ℂ) * torusChar (M.mom κ) a * ((Real.exp (-(t * τ)) : ℂ) * v) := by
          refine sum_congr rfl fun a _ => ?_
          simp only [M.E_char, mul_left_comm _ (Real.exp _ : ℂ), ← mul_sum, h1]
          ring
      _ = _ := by
          rw [← sum_mul, M.W_char, torusChar_zero_right, mul_add, neg_add, Real.exp_add]
          push_cast
          ring
  have h5 : ∫ t in Ioi (0 : ℝ), ((((1 - σ) * Real.exp (-(t * (σ + τ))) : ℝ)) : ℂ) * v = (((1 - σ) / (σ + τ) : ℝ) : ℂ) * v := by
    rw [integral_mul_const, integral_complex_ofReal, integral_const_mul, integral_exp_real h0, div_eq_mul_inv]
  have h6 : (1 + τ) / (σ + τ) = 1 + (1 - σ) / (σ + τ) := by
    field_simp
    ring
  simp only [op, Complex.ofReal_add, add_mul, sum_add_distrib]
  rw [h3]
  simp only [h4]
  rw [h5, h6]
  push_cast
  ring

/-- A quadratic form of `P` is a sum over the modes. -/
private theorem form_eq (γ : J → ℝ) : ∑ i, ∑ j, γ i * γ j * M.P i j = ∑ κ, M.c κ * ‖∑ j, (γ j : ℂ) * M.χ κ j‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have h (κ : I) : (‖∑ j, (γ j : ℂ) * M.χ κ j‖ : ℂ) ^ 2 = ∑ i, ∑ j, (γ i : ℂ) * γ j * (M.χ κ i * conj (M.χ κ j)) := by
    rw [← Complex.mul_conj', map_sum, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    ring
  simp only [h, M.P_eq, mul_sum]
  calc _ = ∑ i, ∑ κ, ∑ j, (γ i : ℂ) * γ j * ((M.c κ : ℂ) * (M.χ κ i * conj (M.χ κ j))) := sum_congr rfl fun i _ => sum_comm
    _ = ∑ κ, ∑ i, ∑ j, (γ i : ℂ) * γ j * ((M.c κ : ℂ) * (M.χ κ i * conj (M.χ κ j))) := sum_comm
    _ = _ := sum_congr rfl fun κ _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-! ### The norm -/

/-- **The norm of the operation** (e.upper.positive and the products of the waves). -/
theorem schur {U : TorusSite N → TorusSite N → J → ℝ} (hU0 : ∀ x y j, 0 ≤ U x y j) (hU : ∀ a x y j, U (x + a) (y + a) (M.shift a j) = U x y j) (f : TorusSite N → ℝ) :
    ∑ x, ∑ i, ∑ j, (∑ y, f y * M.op (fun x j => U x y j) x i) * (∑ y, f y * M.op (fun x j => U x y j) x j) * M.P i j ≤
      (∑ y, f y ^ 2) * ((∑ y, ∑ j, U 0 y j) ^ 2 * ∑ κ, M.c κ * ((1 + M.τ κ) / (M.σ (M.mom κ) + M.τ κ)) ^ 2) := by
  let Γ (x y : TorusSite N) (j : J) : ℝ := M.op (fun x j => U x y j) x j
  have hΓ0 (x y : TorusSite N) (j : J) : 0 ≤ Γ x y j := M.op_nonneg (fun x j => hU0 x y j) x j
  have hΓ (a x y : TorusSite N) (j : J) : Γ (x + a) (y + a) (M.shift a j) = Γ x y j := by
    change M.op _ _ _ = _
    rw [M.op_shift]
    simp only [hU, Γ]
  let γ (x : TorusSite N) (j : J) : ℝ := ∑ y, Γ x y j
  have hγ (a : TorusSite N) (j : J) : γ a (M.shift a j) = γ 0 j := by
    change ∑ y, Γ a y (M.shift a j) = ∑ y, Γ 0 y j
    rw [← Equiv.sum_comp (Equiv.addRight a)]
    refine sum_congr rfl fun y _ => ?_
    rw [Equiv.coe_addRight, ← hΓ a 0 y j, zero_add]
  -- the row sum
  set Z := ∑ i, ∑ j, γ 0 i * γ 0 j * M.P i j with hZ
  have hrow (y : TorusSite N) : ∑ x, ∑ i, ∑ j, Γ x y i * γ x j * M.P i j = Z := by
    have h1 (x : TorusSite N) : ∑ i, ∑ j, Γ x y i * γ x j * M.P i j = ∑ i, ∑ j, Γ 0 (y - x) i * γ 0 j * M.P i j := by
      rw [← Equiv.sum_comp (M.shift x)]
      refine sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp (M.shift x)]
      refine sum_congr rfl fun j _ => ?_
      rw [hγ, M.P_shift, ← hΓ x 0 (y - x) i, zero_add, sub_add_cancel]
    simp only [h1]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [mul_assoc]
    rw [← sum_mul]
    congr 1
    exact (Equiv.subLeft y).sum_comp fun z => Γ 0 z i
  have hsplit : ∑ x, ∑ i, ∑ j, (∑ y, f y * Γ x y i) * (∑ y, f y * Γ x y j) * M.P i j ≤ (∑ y, f y ^ 2) * Z := by
    have h1 (x : TorusSite N) (i j : J) : (∑ y, f y * Γ x y i) * (∑ y, f y * Γ x y j) * M.P i j ≤
        1 / 2 * ((∑ y, f y ^ 2 * Γ x y i) * γ x j * M.P i j) + 1 / 2 * ((∑ y, f y ^ 2 * Γ x y j) * γ x i * M.P j i) := by
      rw [M.P_symm j i]
      have h2 : (∑ y, f y * Γ x y i) * (∑ y, f y * Γ x y j) ≤ 1 / 2 * ((∑ y, f y ^ 2 * Γ x y i) * γ x j) + 1 / 2 * ((∑ y, f y ^ 2 * Γ x y j) * γ x i) := by
        have e3 : (∑ y, f y ^ 2 * Γ x y j) * γ x i = ∑ y, ∑ y', f y' ^ 2 * Γ x y' j * Γ x y i := by
          rw [mul_comm]
          refine (sum_mul_sum _ _ _ _).trans ?_
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
        have e1 : (∑ y, f y ^ 2 * Γ x y i) * γ x j = ∑ y, ∑ y', f y ^ 2 * Γ x y i * Γ x y' j := sum_mul_sum _ _ _ _
        rw [e1, e3, sum_mul_sum]
        simp only [mul_sum]
        rw [← sum_add_distrib]
        refine sum_le_sum fun y _ => ?_
        rw [← sum_add_distrib]
        refine sum_le_sum fun y' _ => ?_
        have h3 := mul_nonneg (hΓ0 x y i) (hΓ0 x y' j)
        nlinarith [mul_nonneg h3 (sq_nonneg (f y - f y'))]
      have := mul_le_mul_of_nonneg_right h2 (M.P_nonneg i j)
      linarith
    have h4 : ∑ x, ∑ i, ∑ j, (∑ y, f y ^ 2 * Γ x y i) * γ x j * M.P i j = (∑ y, f y ^ 2) * Z := by
      calc _ = ∑ x, ∑ i, ∑ j, ∑ y, f y ^ 2 * (Γ x y i * γ x j * M.P i j) := by
            refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
            rw [sum_mul, sum_mul]
            exact sum_congr rfl fun y _ => by ring
        _ = ∑ x, ∑ i, ∑ y, ∑ j, f y ^ 2 * (Γ x y i * γ x j * M.P i j) := sum_congr rfl fun x _ => sum_congr rfl fun i _ => sum_comm
        _ = ∑ x, ∑ y, ∑ i, ∑ j, f y ^ 2 * (Γ x y i * γ x j * M.P i j) := sum_congr rfl fun x _ => sum_comm
        _ = ∑ y, ∑ x, ∑ i, ∑ j, f y ^ 2 * (Γ x y i * γ x j * M.P i j) := sum_comm
        _ = ∑ y, f y ^ 2 * ∑ x, ∑ i, ∑ j, Γ x y i * γ x j * M.P i j := by simp only [mul_sum]
        _ = _ := by simp only [hrow, sum_mul]
    have h5 (x : TorusSite N) : ∑ i, ∑ j, (∑ y, f y ^ 2 * Γ x y j) * γ x i * M.P j i = ∑ i, ∑ j, (∑ y, f y ^ 2 * Γ x y i) * γ x j * M.P i j := sum_comm
    calc _ ≤ ∑ x, ∑ i, ∑ j, (1 / 2 * ((∑ y, f y ^ 2 * Γ x y i) * γ x j * M.P i j) + 1 / 2 * ((∑ y, f y ^ 2 * Γ x y j) * γ x i * M.P j i)) :=
          sum_le_sum fun x _ => sum_le_sum fun i _ => sum_le_sum fun j _ => h1 x i j
      _ = 1 / 2 * ((∑ y, f y ^ 2) * Z) + 1 / 2 * ((∑ y, f y ^ 2) * Z) := by
          simp only [sum_add_distrib, ← mul_sum, h5, h4]
      _ = _ := by ring
  -- the constant vector
  let u (x : TorusSite N) (j : J) : ℝ := ∑ y, U x y j
  have hu (a x : TorusSite N) (j : J) : u (x + a) (M.shift a j) = u x j := by
    change ∑ y, U (x + a) y (M.shift a j) = ∑ y, U x y j
    rw [← Equiv.sum_comp (Equiv.addRight a)]
    exact sum_congr rfl fun y _ => hU a x y j
  have hγu (j : J) : γ 0 j = M.op u 0 j := by
    have h := M.op_sum (fun _ => 1) U 0 j
    simp only [one_mul] at h
    exact h.symm
  have hZle : Z ≤ (∑ y, ∑ j, U 0 y j) ^ 2 * ∑ κ, M.c κ * ((1 + M.τ κ) / (M.σ (M.mom κ) + M.τ κ)) ^ 2 := by
    rw [hZ, M.form_eq, mul_sum]
    refine sum_le_sum fun κ _ => ?_
    simp only [hγu]
    rw [M.op_char hu, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h1 : ‖∑ j, (u 0 j : ℂ) * M.χ κ j‖ ≤ ∑ y, ∑ j, U 0 y j := by
      rw [sum_comm]
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      have h2 : 0 ≤ u 0 j := sum_nonneg fun y _ => hU0 0 y j
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h2]
      exact mul_le_of_le_one_right h2 (M.χ_norm κ j)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : 0 ≤ M.c κ * ((1 + M.τ κ) / (M.σ (M.mom κ) + M.τ κ)) ^ 2 := mul_nonneg (M.c_nonneg κ) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  exact hsplit.trans (mul_le_mul_of_nonneg_left hZle (sum_nonneg fun y _ => sq_nonneg _))

end Model

end Phi44Eps.Proofs.Chaos
