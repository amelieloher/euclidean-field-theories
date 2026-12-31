module

public import Phi44Eps.Proofs.S20.Square.Conditional
public import Phi44Eps.Proofs.S20.Square.TimeSquare
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Square.Covariances
import Phi44Eps.Proofs.S20.Square.Spatial
import Phi44Eps.Proofs.S20.Square.WeightedError
import Phi44Eps.Proofs.S20.Weights.Covariance

/-!
# The sum over the sites for one value of `h_0`

Paper `paper/phi44eps.tex`, lines 9010–9024, at two levels `t`, `s` and for one value of `h_0`. The error of the conditional mean is summed with the weights. The product of the two variances gives `⟨k_t w̄, k_s w̄⟩`, which is at
most `Ξ^C r_t r_s |∇w̄|²`; so this term needs no integral over the levels. In the last term `w̄(x) w̄(y)` is replaced by `w̄(x)²`.
-/

public section

open Finset
open scoped Matrix

namespace Phi44Eps.Proofs.LowerSquare

variable {B : LowerBlock} {E : ℝ}

/-- The coefficient of `|w̄|²` at the levels `(t,s)`; its integral is `𝓘₂`. -/
@[expose] noncomputable def coeff (B : LowerBlock) (t s : ℝ) : ℝ := 2 * (B.σ t * B.σ s * ∑ x, B.op (B.symCovU t s) x ^ 2 * B.op (B.symk t * B.symk s) x)

private theorem sqGrad_nonneg (v : B.Fld) : 0 ≤ B.sqGrad v := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

private theorem sum_product (t s : ℝ) (v : B.Fld) :
    ∑ x, ∑ y, v x * v y * B.op (B.symk t * B.symk s) (x - y) = (B.mat (B.symk t) *ᵥ v) ⬝ᵥ (B.mat (B.symk s) *ᵥ v) := by
  have hm : B.mat (B.symk t) * B.mat (B.symk s) = B.mat (B.symk t * B.symk s) := (torusFunctionalCalculus B.N).1 _ _
  have ht : (B.mat (B.symk t)).transpose = B.mat (B.symk t) := by
    ext x y
    have h := ((torusFunctionalCalculus B.N).2.2.1 (B.symk t)).2 (x - y)
    rw [neg_sub] at h
    exact h
  have h1 : (B.mat (B.symk t) *ᵥ v) ⬝ᵥ (B.mat (B.symk s) *ᵥ v) = v ⬝ᵥ (B.mat (B.symk t * B.symk s) *ᵥ v) := by
    rw [← hm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v, ← Matrix.mulVec_transpose, ht]
  rw [h1]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.mulVec, dotProduct, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [LowerBlock.mat, Matrix.circulant_apply]
  ring

private theorem abs_dot_le (u v : B.Fld) : |u ⬝ᵥ v| ≤ √(sqNorm u) * √(sqNorm v) := by
  rw [← Real.sqrt_mul (show 0 ≤ sqNorm u from sum_nonneg fun _ _ => sq_nonneg _)]
  refine Real.abs_le_sqrt ?_
  exact sum_mul_sq_le_sq_mul_sq univ u v

/-- The term with the two variances (line 9016): a pointwise bound in the levels. -/
private theorem disconnected_le (h : Bounds B E) {t s : ℝ} (ht : t ∈ Set.Icc 0 B.last) (hs : s ∈ Set.Icc 0 B.last) (v : B.Fld) :
    |B.σ t * B.σ s * (B.op (B.symCovU t t) 0 * B.op (B.symCovU s s) 0) * ∑ x, ∑ y, v x * v y * B.op (B.symk t * B.symk s) (x - y)| ≤
      E ^ 6 * B.ε ^ 2 * (B.len t * B.len s * B.sqGrad v) := by
  have hE : 0 < E := one_pos.trans_le h.one_le
  have hε := h.ε_pos
  have hlt := B.len_pos h.r_pos t
  have hls := B.len_pos h.r_pos s
  obtain ⟨a0, a1, -⟩ := cov_bounds h ht ht 0
  obtain ⟨b0, b1, -⟩ := cov_bounds h hs hs 0
  have c1 : |(B.mat (B.symk t) *ᵥ v) ⬝ᵥ (B.mat (B.symk s) *ᵥ v)| ≤ E ^ 2 * (B.len t * B.len s * B.sqGrad v) := by
    refine (abs_dot_le _ _).trans ((mul_le_mul (h.smooth t ht v) (h.smooth s hs v) (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_)
    calc _ = E ^ 2 * (B.len t * B.len s * (√(B.sqGrad v) * √(B.sqGrad v))) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (sqGrad_nonneg v)]
  have e : B.σ t * B.σ s * (B.op (B.symCovU t t) 0 * B.op (B.symCovU s s) 0) = (B.σ t * B.op (B.symCovU t t) 0) * (B.σ s * B.op (B.symCovU s s) 0) := by ring
  have a2 := mul_nonneg (h.coef t ht).1 a0
  have b2 := mul_nonneg (h.coef s hs).1 b0
  rw [sum_product, e, abs_mul, abs_of_nonneg (mul_nonneg a2 b2)]
  calc _ ≤ ((E ^ 2 * B.ε) * (E ^ 2 * B.ε)) * (E ^ 2 * (B.len t * B.len s * B.sqGrad v)) :=
        mul_le_mul (mul_le_mul a1 b1 b2 (by positivity)) c1 (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- The term with the square of the covariance (lines 9018–9022). -/
private theorem connected_le (h : Bounds B E) {t s : ℝ} (ht : t ∈ Set.Icc 0 B.last) (hs : s ∈ Set.Icc 0 B.last) (v : B.Fld) :
    |(∑ x, ∑ y, v x * v y * (2 * (B.σ t * B.σ s * B.op (B.symCovU t s) (x - y) ^ 2) * B.op (B.symk t * B.symk s) (x - y))) - coeff B t s * sqNorm v| ≤
      9 * E ^ 5 * B.ε ^ 2 * (B.len t * B.len s * B.sqGrad v) := by
  have hE : 0 < E := one_pos.trans_le h.one_le
  have hε := h.ε_pos
  have hσ := mul_nonneg (h.coef t ht).1 (h.coef s hs).1
  have h1 := polarization_error v fun z => 2 * (B.σ t * B.σ s * B.op (B.symCovU t s) z ^ 2) * B.op (B.symk t * B.symk s) z
  have h2 : ∑ z, 2 * (B.σ t * B.σ s * B.op (B.symCovU t s) z ^ 2) * B.op (B.symk t * B.symk s) z = coeff B t s := by
    rw [coeff, mul_sum, mul_sum]
    exact sum_congr rfl fun z _ => by ring
  rw [h2] at h1
  refine h1.trans ?_
  have h3 : ∑ z, |2 * (B.σ t * B.σ s * B.op (B.symCovU t s) z ^ 2) * B.op (B.symk t * B.symk s) z| * torusNorm z ^ 2 ≤ 2 * (E ^ 4 * B.ε ^ 2) * (E * (B.len t * B.len s)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.prod t ht s hs).2 (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    have h4 := (cov_bounds h ht hs z).2.2
    have h5 : 0 ≤ B.σ t * B.σ s * B.op (B.symCovU t s) z ^ 2 := mul_nonneg hσ (sq_nonneg _)
    rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two h5), mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  calc _ ≤ 9 / 2 * (2 * (E ^ 4 * B.ε ^ 2) * (E * (B.len t * B.len s))) * B.sqGrad v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) (sqGrad_nonneg v)
    _ = _ := by ring

/-- The size of the coefficient for one value of `h_0`. -/
@[expose] noncomputable def size (B : LowerBlock) (v k : B.Fld) : ℝ := (∑ x, v x ^ 2 * B.ρ 0 k x ^ 36) + B.r₀ ^ 2 * B.sqGrad v

/-- **The sum over the sites at two levels.** -/
theorem fixed_le (h : Bounds B E) {t s : ℝ} (ht : t ∈ Set.Icc 0 B.last) (hs : s ∈ Set.Icc 0 B.last) (v k : B.Fld) {m : TorusSite B.N → TorusSite B.N → ℝ}
    (hm : ∀ x y, |m x y - freeMean B t s (x - y)| ≤ 5950 * E ^ 6 * B.ε ^ 2 * (B.ε + Real.exp (-(B.α * t)) + Real.exp (-(B.α * s))) * B.ρ 0 k x ^ 18 * B.ρ 0 k y ^ 18) :
    |(∑ x, ∑ y, v x * v y * B.op (B.symk t * B.symk s) (x - y) * m x y) - coeff B t s * sqNorm v| ≤ 5960 * E ^ 7 * B.ε ^ 2 * errRate B.ε t s * size B v k := by
  have hE : 0 < E := one_pos.trans_le h.one_le
  have hε := h.ε_pos
  have hα := (LowerKernel.alpha_bounds hε h.ε_le).1
  have hex (r : ℝ) (hr : 0 ≤ r) : Real.exp (-(B.α * r)) ≤ Real.exp (-r) := Real.exp_le_exp.2 (by nlinarith only [hα, hr])
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ x, v x ^ 2 * B.ρ 0 k x ^ 36 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = B.r₀ ^ 2 * B.sqGrad v := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; exact sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Even.pow_nonneg (by decide) _)
  have hJ0 : 0 ≤ J := by rw [hJ]; exact mul_nonneg (sq_nonneg _) (sqGrad_nonneg v)
  have hlen : B.len t * B.len s * B.sqGrad v = Real.exp (-t) * Real.exp (-s) * J := by rw [hJ, LowerBlock.len, LowerBlock.len]; ring
  have t1 : |∑ x, ∑ y, v x * v y * B.op (B.symk t * B.symk s) (x - y) * (m x y - freeMean B t s (x - y))| ≤
      5950 * E ^ 7 * B.ε ^ 2 * ((B.ε + Real.exp (-t) + Real.exp (-s)) * Real.exp (-|t - s|)) * W := by
    refine (weighted_error v _ (fun x => B.ρ 0 k x ^ 18) (fun x y => m x y - freeMean B t s (x - y)) (by positivity) (fun x => Even.pow_nonneg (by decide) _) hm).trans ?_
    have h1 : ∑ x, v x ^ 2 * (B.ρ 0 k x ^ 18) ^ 2 = W := by rw [hW]; exact sum_congr rfl fun x _ => by rw [← pow_mul]
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ hW0
    calc _ ≤ 5950 * E ^ 6 * B.ε ^ 2 * (B.ε + Real.exp (-t) + Real.exp (-s)) * (E * Real.exp (-|t - s|)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by positivity)) (h.prod t ht s hs).1 (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
          linarith [hex t ht.1, hex s hs.1]
      _ = _ := by ring
  have t2 := disconnected_le h ht hs v
  have t3 := connected_le h ht hs v
  rw [hlen] at t2 t3
  have e : (∑ x, ∑ y, v x * v y * B.op (B.symk t * B.symk s) (x - y) * m x y) - coeff B t s * sqNorm v =
      (∑ x, ∑ y, v x * v y * B.op (B.symk t * B.symk s) (x - y) * (m x y - freeMean B t s (x - y))) +
      B.σ t * B.σ s * (B.op (B.symCovU t t) 0 * B.op (B.symCovU s s) 0) * (∑ x, ∑ y, v x * v y * B.op (B.symk t * B.symk s) (x - y)) +
      ((∑ x, ∑ y, v x * v y * (2 * (B.σ t * B.σ s * B.op (B.symCovU t s) (x - y) ^ 2) * B.op (B.symk t * B.symk s) (x - y))) - coeff B t s * sqNorm v) := by
    rw [← add_sub_assoc, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [freeMean]
    ring
  rw [e]
  have p6 : E ^ 6 ≤ E ^ 7 := pow_le_pow_right₀ h.one_le (by norm_num)
  have p5 : E ^ 5 ≤ E ^ 7 := pow_le_pow_right₀ h.one_le (by norm_num)
  set X := Real.exp (-t) * Real.exp (-s) with hX
  set Y := (B.ε + Real.exp (-t) + Real.exp (-s)) * Real.exp (-|t - s|) with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  calc _ ≤ 5950 * E ^ 7 * B.ε ^ 2 * Y * W + E ^ 6 * B.ε ^ 2 * (X * J) + 9 * E ^ 5 * B.ε ^ 2 * (X * J) :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)
    _ ≤ 5950 * E ^ 7 * B.ε ^ 2 * Y * W + E ^ 7 * B.ε ^ 2 * (X * J) + 9 * E ^ 7 * B.ε ^ 2 * (X * J) := by gcongr
    _ ≤ 5960 * E ^ 7 * B.ε ^ 2 * (Y + X) * (W + J) := by
        have q := mul_nonneg (show 0 ≤ E ^ 7 * B.ε ^ 2 by positivity) (mul_nonneg hY0 hW0)
        have q1 := mul_nonneg (show 0 ≤ E ^ 7 * B.ε ^ 2 by positivity) (mul_nonneg hX0 hJ0)
        have q2 := mul_nonneg (show 0 ≤ E ^ 7 * B.ε ^ 2 by positivity) (mul_nonneg hY0 hJ0)
        have q3 := mul_nonneg (show 0 ≤ E ^ 7 * B.ε ^ 2 by positivity) (mul_nonneg hX0 hW0)
        nlinarith only [q, q1, q2, q3]
    _ = _ := by rw [size, errRate, ← hW, ← hJ]

end Phi44Eps.Proofs.LowerSquare
