module

public import Phi44Eps.Statements.S20.WeightStatements
public import Phi44Eps.Proofs.S20.Kernels.Weight
import Phi44Eps.Proofs.S9.Size.TorusHeat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-!
# Moving the weights: the inequalities on one torus

Paper `paper/phi44eps.tex`, proof of Lemma 20.6(ii) (line 8888) and line 8895. `ρ` and `σ` are positive functions on the torus that vary slowly at the length `r` (`SlowlyVarying`). A matrix `Θ ≥ 0` whose rows and columns, with the weight
`(1+|x-y|/r)^60`, have sums at most `δ ρ⁸`, moves `σ^m`, `m ≤ 40`, to the site of the coefficient at the price of `δ² ρ^16` (`transfer_le`). A matrix that is dominated by a convolution kernel of weighted sum `≤ δ` moves it at the price of `δ²` (`transfer_conv_le`).
-/

public section

open Finset
open scoped Matrix

namespace Phi44Eps.Proofs.MovingWeights

open LowerKernel

variable {N : ℕ} [NeZero N] {r : ℝ}

theorem wt_neg (r : ℝ) (x : TorusSite N) : wt r (-x) = wt r x := by rw [wt, wt, ObsSize.torusNorm_neg]

theorem wt_sub_comm (r : ℝ) (x y : TorusSite N) : wt r (x - y) = wt r (y - x) := by rw [← wt_neg, neg_sub]

/-- `ρ > 0` and `ρ(x) ≤ ρ(y) (1 + |x-y|/r)`, the property (e.lower.move). -/
structure SlowlyVarying (r : ℝ) (ρ : TorusSite N → ℝ) : Prop where
  pos : ∀ x, 0 < ρ x
  le : ∀ x y, ρ x ≤ ρ y * wt r (x - y)

omit [NeZero N] in
theorem SlowlyVarying.pow_le {ρ : TorusSite N → ℝ} (h : SlowlyVarying r ρ) (m : ℕ) (x y : TorusSite N) : ρ x ^ m ≤ ρ y ^ m * wt r (x - y) ^ m := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (h.pos x).le (h.le x y) m

/-- `(∑ a k)² ≤ (∑ a² k u) (∑ k/u)` for `k ≥ 0`, `u > 0`. -/
private theorem sq_sum_le {ι : Type*} [Fintype ι] {a k u : ι → ℝ} (hk : ∀ i, 0 ≤ k i) (hu : ∀ i, 0 < u i) :
    (∑ i, a i * k i) ^ 2 ≤ (∑ i, a i ^ 2 * k i * u i) * ∑ i, k i * (u i)⁻¹ :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => mul_nonneg (mul_nonneg (sq_nonneg _) (hk i)) (hu i).le) (fun i _ => mul_nonneg (hk i) (inv_pos.2 (hu i)).le)
    fun i _ => le_of_eq (by have := (hu i).ne'; field_simp)

theorem transfer_le {q ρ σ a : TorusSite N → ℝ} {Θ : Matrix (TorusSite N) (TorusSite N) ℝ} {δ : ℝ} (hr : 0 < r) (hρ : SlowlyVarying r ρ) (hσ : SlowlyVarying r σ)
    (hq : ∀ z, 0 ≤ q z) (hq1 : ∑ z, q z * wt r z ^ 60 ≤ 1) (hΘ : ∀ x y, 0 ≤ Θ x y) (hδ : 0 ≤ δ) (hrow : ∀ x, ∑ y, wt r (x - y) ^ 60 * Θ x y ≤ δ * ρ x ^ 8)
    (hcol : ∀ y, ∑ x, wt r (x - y) ^ 60 * Θ x y ≤ δ * ρ y ^ 8) {m : ℕ} (hm : m ≤ 40) :
    ∑ y, (∑ x, a x * (Matrix.circulant q * Θ) x y) ^ 2 * σ y ^ m ≤ δ ^ 2 * ∑ x, a x ^ 2 * ρ x ^ 16 * σ x ^ m := by
  have hw (x : TorusSite N) : 1 ≤ wt r x := one_le_wt hr x
  have hw0 (x : TorusSite N) : 0 < wt r x := wt_pos hr x
  have hq2 (z : TorusSite N) : ∑ x, q (x - z) ≤ 1 := by
    refine ((Equiv.subRight z).sum_comp q).trans_le ?_
    exact (sum_le_sum fun x _ => le_mul_of_one_le_right (hq x) (one_le_pow₀ (hw x))).trans hq1
  have hb (y : TorusSite N) : (∑ x, a x * (Matrix.circulant q * Θ) x y) ^ 2 ≤ (∑ x, ∑ z, a x ^ 2 * (q (x - z) * Θ z y) * ρ z ^ 8) * δ := by
    have e1 : ∑ x, a x * (Matrix.circulant q * Θ) x y = ∑ p : TorusSite N × TorusSite N, a p.1 * (q (p.1 - p.2) * Θ p.2 y) := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun x _ => by simp only [Matrix.mul_apply, Matrix.circulant_apply, mul_sum]
    rw [e1]
    refine (sq_sum_le (k := fun p : TorusSite N × TorusSite N => q (p.1 - p.2) * Θ p.2 y) (u := fun p => ρ p.2 ^ 8) (fun p => mul_nonneg (hq _) (hΘ _ _)) fun p => pow_pos (hρ.pos _) 8).trans ?_
    rw [Fintype.sum_prod_type]
    refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun x _ => sum_nonneg fun z _ => mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (hq _) (hΘ _ _))) (pow_pos (hρ.pos _) 8).le)
    rw [Fintype.sum_prod_type_right]
    have h1 (z : TorusSite N) : ∑ x, q (x - z) * Θ z y * (ρ z ^ 8)⁻¹ ≤ (ρ y ^ 8)⁻¹ * (wt r (z - y) ^ 60 * Θ z y) := by
      rw [← sum_mul, ← sum_mul]
      have h2 : (ρ z ^ 8)⁻¹ ≤ (ρ y ^ 8)⁻¹ * wt r (z - y) ^ 60 := by
        have h3 := hρ.pow_le 8 y z
        have h4 : wt r (y - z) ^ 8 ≤ wt r (z - y) ^ 60 := by rw [wt_sub_comm]; exact pow_le_pow_right₀ (hw _) (by norm_num)
        have h5 := pow_pos (hρ.pos z) 8
        have h6 := pow_pos (hρ.pos y) 8
        rw [inv_le_iff_one_le_mul₀ h5, mul_assoc, inv_mul_eq_div, one_le_div h6, mul_comm]
        exact h3.trans (mul_le_mul_of_nonneg_left h4 h5.le)
      calc (∑ x, q (x - z)) * Θ z y * (ρ z ^ 8)⁻¹ ≤ 1 * Θ z y * ((ρ y ^ 8)⁻¹ * wt r (z - y) ^ 60) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (hq2 z) (hΘ _ _)) h2 (inv_pos.2 (pow_pos (hρ.pos z) 8)).le (by rw [one_mul]; exact hΘ _ _)
        _ = _ := by ring
    refine (sum_le_sum fun z _ => h1 z).trans ?_
    rw [← mul_sum, inv_mul_le_iff₀ (pow_pos (hρ.pos y) 8), mul_comm]
    exact hcol y
  -- the sum over `y` for fixed `x` and `z`
  have hy (x z : TorusSite N) : ∑ y, Θ z y * σ y ^ m ≤ σ x ^ m * wt r (x - z) ^ m * (δ * ρ z ^ 8) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hrow z) (mul_nonneg (pow_pos (hσ.pos x) m).le (pow_pos (hw0 _) m).le))
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    have h1 := hσ.pow_le m y z
    have h2 := hσ.pow_le m z x
    have h3 : wt r (y - z) ^ m ≤ wt r (z - y) ^ 60 := by rw [wt_sub_comm]; exact pow_le_pow_right₀ (hw _) (by omega)
    rw [wt_sub_comm] at h2
    calc Θ z y * σ y ^ m ≤ Θ z y * (σ x ^ m * wt r (x - z) ^ m * wt r (z - y) ^ 60) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (hΘ _ _)
          exact mul_le_mul h2 h3 (pow_pos (hw0 _) m).le (mul_nonneg (pow_pos (hσ.pos x) m).le (pow_pos (hw0 _) m).le)
      _ = _ := by ring
  have hxz (x z : TorusSite N) : a x ^ 2 * q (x - z) * ρ z ^ 8 * (σ x ^ m * wt r (x - z) ^ m * (δ * ρ z ^ 8)) ≤
      δ * (a x ^ 2 * ρ x ^ 16 * σ x ^ m) * (q (x - z) * wt r (x - z) ^ 60) := by
    have h1 := hρ.pow_le 16 z x
    rw [wt_sub_comm] at h1
    have h2 : wt r (x - z) ^ 16 * wt r (x - z) ^ m ≤ wt r (x - z) ^ 60 := by rw [← pow_add]; exact pow_le_pow_right₀ (hw _) (by omega)
    have h3 : 0 ≤ δ * a x ^ 2 * σ x ^ m * q (x - z) := mul_nonneg (mul_nonneg (mul_nonneg hδ (sq_nonneg _)) (pow_pos (hσ.pos x) m).le) (hq _)
    calc _ = δ * a x ^ 2 * σ x ^ m * q (x - z) * (ρ z ^ 16 * wt r (x - z) ^ m) := by ring
      _ ≤ δ * a x ^ 2 * σ x ^ m * q (x - z) * (ρ x ^ 16 * wt r (x - z) ^ 60) := by
          refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h1 (pow_pos (hw0 _) m).le).trans ?_) h3
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h2 (pow_pos (hρ.pos x) 16).le
      _ = _ := by ring
  calc ∑ y, (∑ x, a x * (Matrix.circulant q * Θ) x y) ^ 2 * σ y ^ m
      ≤ ∑ y, (∑ x, ∑ z, a x ^ 2 * (q (x - z) * Θ z y) * ρ z ^ 8) * δ * σ y ^ m := sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hb y) (pow_pos (hσ.pos y) m).le
    _ = δ * ∑ x, ∑ z, a x ^ 2 * q (x - z) * ρ z ^ 8 * ∑ y, Θ z y * σ y ^ m := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
    _ ≤ δ * ∑ x, ∑ z, δ * (a x ^ 2 * ρ x ^ 16 * σ x ^ m) * (q (x - z) * wt r (x - z) ^ 60) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum fun z _ => le_trans ?_ (hxz x z)) hδ
        exact mul_le_mul_of_nonneg_left (hy x z) (mul_nonneg (mul_nonneg (sq_nonneg _) (hq _)) (pow_pos (hρ.pos z) 8).le)
    _ ≤ δ * ∑ x, δ * (a x ^ 2 * ρ x ^ 16 * σ x ^ m) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) hδ
        rw [← mul_sum]
        refine mul_le_of_le_one_right (mul_nonneg hδ (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_pos (hρ.pos x) 16).le) (pow_pos (hσ.pos x) m).le)) ?_
        exact ((Equiv.subLeft x).sum_comp fun z => q z * wt r z ^ 60).trans_le hq1
    _ = _ := by rw [← mul_sum]; ring

theorem transfer_conv_le {p σ a : TorusSite N → ℝ} {M : Matrix (TorusSite N) (TorusSite N) ℝ} {δ : ℝ} (hr : 0 < r) (hσ : SlowlyVarying r σ) (ha : ∀ x, 0 ≤ a x)
    (hM : ∀ x y, 0 ≤ M x y ∧ M x y ≤ p (x - y)) (hp1 : ∑ z, p z * wt r z ^ 60 ≤ δ) {m : ℕ} (hm : m ≤ 60) :
    ∑ y, (∑ x, a x * M x y) ^ 2 * σ y ^ m ≤ δ ^ 2 * ∑ x, a x ^ 2 * σ x ^ m := by
  have hw (x : TorusSite N) : 1 ≤ wt r x := one_le_wt hr x
  have hp (z : TorusSite N) : 0 ≤ p z := by
    have h := hM z 0
    rw [sub_zero] at h
    exact h.1.trans h.2
  have hδ : 0 ≤ δ := (sum_nonneg fun z _ => mul_nonneg (hp z) (pow_pos (wt_pos hr z) 60).le).trans hp1
  have hb (y : TorusSite N) : (∑ x, a x * M x y) ^ 2 ≤ (∑ x, a x ^ 2 * p (x - y)) * δ := by
    have h1 : ∑ x, a x * M x y ≤ ∑ x, a x * p (x - y) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hM x y).2 (ha x)
    have h2 := sq_sum_le (a := a) (k := fun x => p (x - y)) (u := fun _ => 1) (fun x => hp _) fun _ => one_pos
    simp only [mul_one, inv_one] at h2
    refine (pow_le_pow_left₀ (sum_nonneg fun x _ => mul_nonneg (ha x) (hM x y).1) h1 2).trans (h2.trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hp _))
    refine ((Equiv.subRight y).sum_comp p).trans_le ?_
    exact (sum_le_sum fun x _ => le_mul_of_one_le_right (hp x) (one_le_pow₀ (hw x))).trans hp1
  calc _ ≤ ∑ y, (∑ x, a x ^ 2 * p (x - y)) * δ * σ y ^ m := sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hb y) (pow_pos (hσ.pos y) m).le
    _ = δ * ∑ x, a x ^ 2 * ∑ y, p (x - y) * σ y ^ m := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ ≤ δ * ∑ x, a x ^ 2 * (σ x ^ m * δ) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hδ
        have h0 : ∑ y, p (x - y) * wt r (x - y) ^ 60 ≤ δ := ((Equiv.subLeft x).sum_comp fun z => p z * wt r z ^ 60).trans_le hp1
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h0 (pow_pos (hσ.pos x) m).le)
        rw [mul_sum]
        refine sum_le_sum fun y _ => ?_
        · have h1 := hσ.pow_le m y x
          rw [wt_sub_comm] at h1
          calc p (x - y) * σ y ^ m ≤ p (x - y) * (σ x ^ m * wt r (x - y) ^ 60) :=
                mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hw _) hm) (pow_pos (hσ.pos x) m).le)) (hp _)
            _ = _ := by ring
    _ = _ := by
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun x _ => by ring

end Phi44Eps.Proofs.MovingWeights
