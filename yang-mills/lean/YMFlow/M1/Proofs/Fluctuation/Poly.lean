module

public import YMFlow.M1.Proofs.Fluctuation.PartVb
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.SUChart.SUChart11

/-!
# Polynomial weights and kernels vanishing on gradients (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

/-- The polynomial weight `(1 + |x|)^q`. -/
def pw (q : ℕ) (x : Pt ℤ) : ℝ := (1 + (pdist x 0 : ℝ)) ^ q

theorem pw_pos (q : ℕ) (x : Pt ℤ) : 0 < pw q x := by unfold pw; positivity

theorem pw_shift (q : ℕ) (x y : Pt ℤ) : pw q y ≤ pw q x * (1 + (pdist x y : ℝ)) ^ q := by
  unfold pw
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ q
  have h : pdist y 0 ≤ pdist x y + pdist x 0 := by
    rw [Lib.LatticeSym.pdist_comm' x y]; exact pdist_triangle _ _ _
  have h' : (pdist y 0 : ℝ) ≤ pdist x y + pdist x 0 := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ pdist x 0 := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ pdist x y := Nat.cast_nonneg _
  nlinarith

theorem pw_le_of {q : ℕ} {x y : Pt ℤ} {R : ℕ} (h : pdist y 0 ≤ pdist x 0 + R) :
    pw q y ≤ (1 + (R : ℝ)) ^ q * pw q x := by
  unfold pw
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ q
  have h' : (pdist y 0 : ℝ) ≤ pdist x 0 + R := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ pdist x 0 := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  nlinarith

/-- The constant of `(1 + d)^q ≤ P e^{βd}`. -/
def Pq (q : ℕ) (β : ℝ) : ℝ := (Nat.factorial q : ℝ) * β⁻¹ ^ q * Real.exp β

theorem Pq_nonneg (q : ℕ) {β : ℝ} (hβ : 0 < β) : 0 ≤ Pq q β := by unfold Pq; positivity

theorem one_add_pow_le (q : ℕ) {β d : ℝ} (hβ : 0 < β) (hd : 0 ≤ d) :
    (1 + d) ^ q ≤ Pq q β * Real.exp (β * d) := by
  have h := Real.pow_div_factorial_le_exp (β * (1 + d)) (by positivity) q
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  unfold Pq
  have e1 : Real.exp β * Real.exp (β * d) = Real.exp (β * (1 + d)) := by
    rw [← Real.exp_add]; ring_nf
  have hb : β ^ q * β⁻¹ ^ q = 1 := by rw [← mul_pow, mul_inv_cancel₀ hβ.ne', one_pow]
  calc (1 + d) ^ q = β⁻¹ ^ q * (β ^ q * (1 + d) ^ q) := by
        rw [← mul_assoc, mul_comm (β⁻¹ ^ q), hb, one_mul]
    _ ≤ β⁻¹ ^ q * (Real.exp (β * (1 + d)) * (Nat.factorial q : ℝ)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [← e1]; ring

/-- A kernel with weighted row sums `≤ S` at rate `β` maps the polynomial weight to a multiple. -/
theorem poly_row {X : Kern} {β S : ℝ} (q : ℕ) (hβ : 0 < β)
    (hX : ∀ e, Summable (fun e' => Real.exp (β * ldist e e') * |X e e'|) ∧
      ∑' e', Real.exp (β * ldist e e') * |X e e'| ≤ S) (e : Link ℤ) :
    Summable (fun e' => |X e e'| * pw q e'.1) ∧
      ∑' e', |X e e'| * pw q e'.1 ≤ S * Pq q β * pw q e.1 := by
  have hpt : ∀ e', |X e e'| * pw q e'.1 ≤
      (Pq q β * pw q e.1) * (Real.exp (β * ldist e e') * |X e e'|) := fun e' => by
    have h1 := pw_shift q e.1 e'.1
    have h2 := one_add_pow_le q hβ (Nat.cast_nonneg (ldist e e'))
    have hp := pw_pos q e.1
    calc |X e e'| * pw q e'.1 ≤ |X e e'| * (pw q e.1 * (1 + (ldist e e' : ℝ)) ^ q) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ |X e e'| * (pw q e.1 * (Pq q β * Real.exp (β * ldist e e'))) := by
          gcongr
      _ = _ := by ring
  have hs := (hX e).1.mul_left (Pq q β * pw q e.1)
  have h1 : Summable (fun e' => |X e e'| * pw q e'.1) :=
    Summable.of_nonneg_of_le (fun e' => mul_nonneg (abs_nonneg _) (pw_pos q _).le) hpt hs
  refine ⟨h1, (Summable.tsum_le_tsum hpt h1 hs).trans ?_⟩
  rw [tsum_mul_left]
  have := mul_le_mul_of_nonneg_left (hX e).2
    (mul_nonneg (Pq_nonneg q hβ) (pw_pos q e.1).le)
  linarith

/-- Weighted rows of a kernel with exponential decay. -/
theorem wrow_of_decay {X : Kern} {B α : ℝ} (hα : 0 < α)
    (hX : ∀ e e', |X e e'| ≤ B * Real.exp (-(α * ldist e e'))) (e : Link ℤ) :
    Summable (fun e' => Real.exp (α / 2 * ldist e e') * |X e e'|) ∧
      ∑' e', Real.exp (α / 2 * ldist e e') * |X e e'| ≤ B * (4 * Lib.SUChart.expSum (α / 2)) := by
  obtain ⟨hs, he⟩ := Lib.SUChart.link_exp_sum (α / 2) (by positivity) e
  have hpt : ∀ e', Real.exp (α / 2 * ldist e e') * |X e e'| ≤
      B * Real.exp (-(α / 2) * ldist e e') := fun e' => by
    have h := mul_le_mul_of_nonneg_left (hX e e') (Real.exp_pos (α / 2 * ldist e e')).le
    refine h.trans (le_of_eq ?_)
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hs2 := hs.mul_left B
  have h1 : Summable (fun e' => Real.exp (α / 2 * ldist e e') * |X e e'|) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hpt hs2
  refine ⟨h1, (Summable.tsum_le_tsum hpt h1 hs2).trans (le_of_eq ?_)⟩
  rw [tsum_mul_left, he]

/-! ## Kernels of the class vanish on gradients -/

end YMFlow.M1.Fluctuation
