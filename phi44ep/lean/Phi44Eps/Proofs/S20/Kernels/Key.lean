module

public import Phi44Eps.Defs.S20.Operators
public import Phi44Eps.Proofs.S20.Kernels.Heat
public import Phi44Eps.Proofs.S20.Kernels.Tame
public import Phi44Eps.Proofs.S20.Kernels.Weight
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Kernels.Multiplier

/-!
# Multipliers with the support of `f_t`

For a tame function `g` the symbol `ann g B t = f̂((Ξr_t)²X) g(r_t²X)` has a kernel with weighted sums at most `Ξ^C` at the length `r_t` (`wsum_ann_le`). Since it vanishes for `r_t²X ≤ Ξ⁻³`, one
can divide it by any power of `r_t²X` (`ann_eq_pow`). In a product with `e^{r_s²Δ}`, `s ≤ t`, this gives the factor `(r_t/r_s)^{2i}` for every `i` (`ann_mul_heat`), which replaces the count of
derivatives in `paper/phi44eps.tex`, line 8849.

`wsum_ann_gauss_le`: the product with `G_s⁰`, `s ≤ t`, has weighted sums at most `Ξ^C d_t⁻¹` at the *shorter* length `r_t`. This follows from the equation `∂_τ G_τ⁰ = -α d_τ G_τ⁰ e^{r_τ²Δ} G_τ⁰`,
integrated from `s` to `t`; no derivative of the symbol of `G_s⁰` occurs.
-/

public section

open Finset

namespace Phi44Eps.Proofs.LowerKernel

/-- The conditions on the block under which the operators are controlled. -/
structure Valid (B : LowerBlock) : Prop where
  ε_pos : 0 < B.ε
  ε_le : B.ε ≤ 1 / 5
  two_le : 2 ≤ B.Ξ
  r_pos : 0 < B.r₀

/-- A multiplier with the support of `f_t`. -/
@[expose] noncomputable def ann (g : ℝ → ℝ → ℝ → ℝ) (B : LowerBlock) (t X : ℝ) : ℝ :=
  cutSym B.ε B.Ξ (B.len t ^ 2 * X) * g B.ε B.Ξ (B.len t ^ 2 * X)

/-- `g(u) u^{-i}`. -/
@[expose] noncomputable def divPow (g : ℝ → ℝ → ℝ → ℝ) (i : ℕ) : ℝ → ℝ → ℝ → ℝ := fun ε Ξ u => g ε Ξ u * u⁻¹ ^ i

theorem tame_divPow {g : ℝ → ℝ → ℝ → ℝ} (hg : Tame g) (i : ℕ) : Tame (divPow g i) := hg.mul (tame_inv.pow i)

/-- A factor and a second exponent are absorbed by the exponent. -/
theorem absorb (K a : ℝ) (ha : 0 ≤ a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Ξ : ℝ, 2 ≤ Ξ → K * Ξ ^ a ≤ Ξ ^ C := by
  obtain ⟨C, hC, h⟩ := exists_le_rpow K
  refine ⟨C + a, by positivity, fun Ξ hΞ => ?_⟩
  have h0 : 0 < Ξ := by linarith
  rw [Real.rpow_add h0]
  exact mul_le_mul_of_nonneg_right (h Ξ hΞ) (Real.rpow_nonneg h0.le _)

theorem wsum_ann_le {g : ℝ → ℝ → ℝ → ℝ} (hg : Tame g) (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ B : LowerBlock, Valid B → ∀ t, 1 ≤ B.len t → B.len t ≤ B.N →
    wsum (B.len t) M (B.op (ann g B t)) ≤ B.Ξ ^ C := by
  obtain ⟨n, K, hK, h⟩ := wsum_multiplier_le M
  obtain ⟨hs, hb⟩ := annular_multiplier hg
  obtain ⟨C, hC, hb⟩ := hb n
  obtain ⟨C', hC', h'⟩ := absorb K C hC
  refine ⟨C', hC', fun B hB t ht htN => ?_⟩
  refine le_trans ?_ (h' _ hB.two_le)
  exact h B.N (fun u => cutSym B.ε B.Ξ u * g B.ε B.Ξ u) (B.len t) (B.Ξ ^ C) (hs _ _ hB.ε_pos hB.ε_le hB.two_le)
    (fun u hu => by rw [cutSym_eq_zero_of_ge hB.two_le (by linarith), zero_mul]) ht htN (hb _ _ hB.ε_pos hB.ε_le hB.two_le)

/-- Division by a power of `r_t²X`. -/
theorem ann_eq_pow (g : ℝ → ℝ → ℝ → ℝ) (B : LowerBlock) (hr : 0 < B.r₀) (t : ℝ) (i : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    ann g B t X = ann (divPow g i) B t X * (B.len t ^ 2 * X) ^ i := by
  rcases hX.eq_or_lt with rfl | hX
  · have h : cutSym B.ε B.Ξ (B.len t ^ 2 * 0) = 0 := cutSym_eq_zero_of_le (by simp)
    rw [ann, ann, h, zero_mul, zero_mul, zero_mul]
  · have hu : B.len t ^ 2 * X ≠ 0 := (mul_pos (pow_pos (B.len_pos hr t) 2) hX).ne'
    rw [ann, ann, divPow, mul_assoc, mul_assoc, ← mul_pow, inv_mul_cancel₀ hu, one_pow, mul_one]

/-- The powers of the Laplacian with the heat kernel at the level `s`. -/
@[expose] noncomputable def heatPow (B : LowerBlock) (i : ℕ) (s X : ℝ) : ℝ := (B.len s ^ 2 * X) ^ i * Real.exp (-(B.len s ^ 2 * X))

/-- Against a heat kernel at a larger length every power of `r_t/r_s` is gained. -/
theorem ann_mul_heat (g : ℝ → ℝ → ℝ → ℝ) (B : LowerBlock) (hr : 0 < B.r₀) (s t : ℝ) (i : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    ann g B t X * B.symHeat s X = Real.exp (-(2 * i * (t - s))) * (ann (divPow g i) B t X * heatPow B i s X) := by
  have h : (B.len t ^ 2 * X) ^ i = Real.exp (-(2 * i * (t - s))) * (B.len s ^ 2 * X) ^ i := by
    have he : Real.exp (-(2 * i * (t - s))) = (Real.exp (s - t) ^ 2) ^ i := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [he, len_eq_mul B t s]
    ring
  rw [ann_eq_pow g B hr t i hX, h, heatPow, LowerBlock.symHeat]
  ring

/-! ### Convolutions -/

theorem diffs_conv {N : ℕ} [NeZero N] (dirs : List (Fin 3)) (a b : TorusField N) :
    diffs dirs (fun x => ∑ y, a y * b (x - y)) = fun x => ∑ y, a y * diffs dirs b (x - y) := by
  induction dirs with
  | nil => rfl
  | cons j l ih =>
    funext x
    rw [diffs_cons, ih, torusDiff_conv]
    rfl

/-- A pointwise bound for the differences of a product. -/
theorem abs_diffs_op_mul_le (B : LowerBlock) {r : ℝ} (hr : 0 < r) (M : ℕ) (S T : ℝ → ℝ) (dirs : List (Fin 3)) {K : ℝ}
    (h : ∀ x, |diffs dirs (B.op T) x| ≤ K * (wt r x ^ M)⁻¹) (x : TorusSite B.N) :
    |diffs dirs (B.op fun X => S X * T X) x| ≤ wsum r M (B.op S) * K * (wt r x ^ M)⁻¹ := by
  have he : B.op (fun X => S X * T X) = fun x => ∑ y, B.op S y * B.op T (x - y) := funext fun x => by
    rw [LowerBlock.op, torusLaplaceKernel_mul, conv_comm]
    rfl
  rw [he, diffs_conv]
  exact abs_conv_le hr M _ _ h x

theorem diffs_const_mul {N : ℕ} (dirs : List (Fin 3)) (c : ℝ) (f : TorusField N) : diffs dirs (fun x => c * f x) = fun x => c * diffs dirs f x := by
  induction dirs with
  | nil => rfl
  | cons j l ih =>
    funext x
    simp only [diffs_cons, ih, torusDiff]
    ring

theorem hasDerivAt_diffs {N : ℕ} {f : ℝ → TorusField N} {f' : TorusField N} {t : ℝ} (h : ∀ x, HasDerivAt (fun τ => f τ x) (f' x) t) (dirs : List (Fin 3))
    (x : TorusSite N) : HasDerivAt (fun τ => diffs dirs (f τ) x) (diffs dirs f' x) t := by
  induction dirs generalizing x with
  | nil => exact h x
  | cons j l ih => exact (ih _).sub (ih _)

/-! ### The product with `G_s⁰` -/

/-- The products of the heat kernel with powers of the Laplacian and two factors `G_τ⁰`. -/
private theorem wsum_heat_gauss_le (i M : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ B : LowerBlock, Valid B → ∀ τ, 1 ≤ B.len τ → B.len τ ≤ B.N →
    wsum (B.len τ) M (B.op fun X => heatPow B i τ X * (B.symG τ X * B.symG τ X)) ≤ K * ((B.d τ)⁻¹ * (B.d τ)⁻¹) := by
  obtain ⟨C₁, hC₁, h₁⟩ := wsum_heatPower_le i M
  obtain ⟨C₂, hC₂, h₂⟩ := symG_moments M
  refine ⟨C₁ * (C₂ * C₂), by positivity, fun B hB τ hτ hτN => ?_⟩
  have h0 : 0 < B.len τ := one_pos.trans_le hτ
  have hd := inv_pos.mpr (d_pos hB.ε_pos hB.ε_le hB.r_pos τ)
  have h3 := (h₂ B hB.ε_pos hB.ε_le τ hτ).2
  refine (wsum_op_mul_le B h0 M _ _).trans ?_
  calc _ ≤ C₁ * (C₂ * (B.d τ)⁻¹ * (C₂ * (B.d τ)⁻¹)) :=
        mul_le_mul (h₁ B.N (B.len τ) hτ hτN) ((wsum_op_mul_le B h0 M _ _).trans (mul_le_mul h3 h3 (wsum_nonneg h0 M _) (by positivity)))
          (wsum_nonneg h0 M _) hC₁.le
    _ = _ := by ring

theorem wsum_ann_gauss_le {g : ℝ → ℝ → ℝ → ℝ} (hg : Tame g) (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ B : LowerBlock, Valid B → ∀ s t, s ≤ t → 1 ≤ B.len t → B.len s ≤ B.N →
    wsum (B.len t) M (B.op fun X => ann g B t X * B.symG s X) ≤ B.Ξ ^ C * (B.d t)⁻¹ := by
  set i : ℕ := M + 2 with hi
  obtain ⟨C₁, hC₁, h₁⟩ := wsum_ann_le hg M
  obtain ⟨C₂, hC₂, h₂⟩ := wsum_ann_le (tame_divPow hg i) M
  obtain ⟨K₁, hK₁, h₃⟩ := symG_moments M
  obtain ⟨K₂, hK₂, h₄⟩ := wsum_heat_gauss_le i M
  obtain ⟨C, hC, h₅⟩ := absorb (K₁ + 2 * K₂) (C₁ + C₂) (by positivity)
  refine ⟨C, hC, fun B hB s t hst ht hsN => ?_⟩
  obtain ⟨hα, hα1⟩ := alpha_bounds hB.ε_pos hB.ε_le
  have hr := hB.r_pos
  have ht0 := B.len_pos hr t
  have hdt := inv_pos.mpr (d_pos hB.ε_pos hB.ε_le hr t)
  have hΞ0 : 0 < B.Ξ := by linarith [hB.two_le]
  have htN : B.len t ≤ B.N := (len_anti hr hst).trans hsN
  have hP₂ : 0 < B.Ξ ^ C₂ := Real.rpow_pos_of_pos hΞ0 _
  set K : ℝ := 2 * K₂ * B.Ξ ^ C₂ * (B.d t)⁻¹ with hK
  have hK0 : 0 < K := by positivity
  -- the derivative in the level of `G`
  have hderiv (τ : ℝ) (x : TorusSite B.N) : HasDerivAt (fun τ => B.op (fun X => ann g B t X * B.symG τ X) x)
      (-(B.α * B.d τ) * Real.exp (-(2 * i * (t - τ))) * B.op (fun X => ann (divPow g i) B t X * (heatPow B i τ X * (B.symG τ X * B.symG τ X))) x) τ := by
    refine (hasDerivAt_torusLaplaceKernel (fun X hX => (hasDerivAt_symG hB.ε_pos hB.ε_le hr τ hX).const_mul (ann g B t X)) x).congr_deriv ?_
    refine Eq.trans ?_ (congrFun (op_const_mul B (-(B.α * B.d τ) * Real.exp (-(2 * i * (t - τ)))) _) x)
    refine congrFun (op_congr B fun X hX => ?_) x
    have h := ann_mul_heat g B hr τ t i hX
    linear_combination (-(B.α * B.d τ) * (B.symG τ X * B.symG τ X)) * h
  have hbound (τ : ℝ) (hτ : τ ∈ Set.Icc s t) : wsum (B.len t) M
      (fun x => -(B.α * B.d τ) * Real.exp (-(2 * i * (t - τ))) * B.op (fun X => ann (divPow g i) B t X * (heatPow B i τ X * (B.symG τ X * B.symG τ X))) x) ≤
      K * Real.exp (-(t - τ)) := by
    have hτt := len_anti hr hτ.2
    have hτ1 : 1 ≤ B.len τ := ht.trans hτt
    have hτN : B.len τ ≤ B.N := (len_anti hr hτ.1).trans hsN
    have hdτ := d_pos hB.ε_pos hB.ε_le hr τ
    have h6 : wsum (B.len t) M (B.op fun X => ann (divPow g i) B t X * (heatPow B i τ X * (B.symG τ X * B.symG τ X))) ≤
        B.Ξ ^ C₂ * (Real.exp (M * (t - τ)) * (K₂ * ((B.d τ)⁻¹ * (B.d τ)⁻¹))) := by
      refine (wsum_op_mul_le B ht0 M _ _).trans (mul_le_mul (h₂ B hB t ht htN) ?_ (wsum_nonneg ht0 M _) hP₂.le)
      refine (wsum_le_mul ht0 hτt M _).trans ?_
      have h7 : (B.len τ / B.len t) ^ M = Real.exp (M * (t - τ)) := by
        rw [len_eq_mul B τ t, mul_div_cancel_left₀ _ ht0.ne', ← Real.exp_nat_mul]
      rw [h7]
      exact mul_le_mul_of_nonneg_left (h₄ B hB τ hτ1 hτN) (Real.exp_pos _).le
    rw [wsum_const_mul, abs_mul, abs_neg, abs_of_pos (mul_pos (by linarith) hdτ), abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans ?_
    have h8 : (B.d τ)⁻¹ = (B.d t)⁻¹ * Real.exp (B.α * (t - τ)) := by
      rw [d_eq_mul hr τ t, mul_inv, ← Real.exp_neg, neg_neg]
    have h9 : Real.exp (-(2 * i * (t - τ))) * Real.exp (M * (t - τ)) * Real.exp (B.α * (t - τ)) ≤ Real.exp (-(t - τ)) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have h10 : 0 ≤ t - τ := sub_nonneg.mpr hτ.2
      rw [hi]
      push_cast
      nlinarith [mul_nonneg hM h10]
    calc _ = B.α * K₂ * B.Ξ ^ C₂ * (B.d τ * (B.d τ)⁻¹) * (Real.exp (-(2 * i * (t - τ))) * Real.exp (M * (t - τ)) * (B.d τ)⁻¹) := by ring
      _ = B.α * K₂ * B.Ξ ^ C₂ * (B.d t)⁻¹ * (Real.exp (-(2 * i * (t - τ))) * Real.exp (M * (t - τ)) * Real.exp (B.α * (t - τ))) := by
          rw [mul_inv_cancel₀ hdτ.ne', h8]
          ring
      _ ≤ 2 * K₂ * B.Ξ ^ C₂ * (B.d t)⁻¹ * Real.exp (-(t - τ)) := by
          gcongr
          linarith
      _ = _ := by rw [hK]
  have hint := wsum_sub_le_of_deriv ht0 M (B := fun τ => K * Real.exp (-(t - τ))) (B' := fun τ => K * Real.exp (-(t - τ))) hst
    (fun τ _ x => hderiv τ x) (fun τ _ => by
      have h1 : HasDerivAt (fun τ => Real.exp (-(t - τ))) (Real.exp (-(t - τ)) * 1) τ := by
        have h2 : HasDerivAt (fun τ => -(t - τ)) 1 τ :=
          ((hasDerivAt_id τ).sub_const t).congr_of_eventuallyEq (.of_forall fun x => by simp)
        exact h2.exp
      simpa using h1.const_mul K) hbound
  have hend : wsum (B.len t) M (B.op fun X => ann g B t X * B.symG t X) ≤ B.Ξ ^ C₁ * (K₁ * (B.d t)⁻¹) :=
    (wsum_op_mul_le B ht0 M _ _).trans (mul_le_mul (h₁ B hB t ht htN) (h₃ B hB.ε_pos hB.ε_le t ht).2 (wsum_nonneg ht0 M _) (Real.rpow_nonneg hΞ0.le _))
  have hsplit : wsum (B.len t) M (B.op fun X => ann g B t X * B.symG s X) ≤ B.Ξ ^ C₁ * (K₁ * (B.d t)⁻¹) + K := by
    have h1 := wsum_add_le ht0 M (B.op fun X => ann g B t X * B.symG t X)
      fun x => (-1) * (B.op (fun X => ann g B t X * B.symG t X) x - B.op (fun X => ann g B t X * B.symG s X) x)
    rw [wsum_const_mul, abs_neg, abs_one, one_mul] at h1
    have h2 : (fun x => B.op (fun X => ann g B t X * B.symG t X) x + (-1) * (B.op (fun X => ann g B t X * B.symG t X) x - B.op (fun X => ann g B t X * B.symG s X) x)) =
        B.op fun X => ann g B t X * B.symG s X := by
      funext x
      ring
    rw [h2] at h1
    refine h1.trans (add_le_add hend (hint.trans ?_))
    rw [sub_self, neg_zero, Real.exp_zero, mul_one, sub_le_self_iff]
    positivity
  refine hsplit.trans ?_
  have h1 : B.Ξ ^ C₁ ≤ B.Ξ ^ (C₁ + C₂) := rpow_mono_exp hB.two_le (by linarith)
  have h2 : B.Ξ ^ C₂ ≤ B.Ξ ^ (C₁ + C₂) := rpow_mono_exp hB.two_le (by linarith)
  calc _ = (K₁ * B.Ξ ^ C₁ + 2 * K₂ * B.Ξ ^ C₂) * (B.d t)⁻¹ := by rw [hK]; ring
    _ ≤ (K₁ * B.Ξ ^ (C₁ + C₂) + 2 * K₂ * B.Ξ ^ (C₁ + C₂)) * (B.d t)⁻¹ := by gcongr
    _ = (K₁ + 2 * K₂) * B.Ξ ^ (C₁ + C₂) * (B.d t)⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h₅ _ hB.two_le) hdt.le

end Phi44Eps.Proofs.LowerKernel
