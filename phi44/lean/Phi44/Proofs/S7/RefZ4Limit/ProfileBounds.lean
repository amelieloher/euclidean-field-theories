module

public import Phi44.Proofs.S7.RefZ4Limit.Geometry
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Decay of the quartic profiles on `ℤ⁴` (paper lines 720, 787)

For a kernel with `|J(x, y)| ≤ A e^{-a|x - S y|}` (`e.profile` at `i = 0`, with `S = ℓ_m`, `a = c/ℓ_m`), the product
`∏_i J(x, y_i)` is summable in `x`, and the profile `P(y) = ∑_x ∏_i J(x, y_i)` decays in the distances `|y_1 - y_i|`
(paper line 787: "as `∑_i |x - s y_i| ≥ (s/3) ∑_{i ≥ 2} |y_1 - y_i|`, both profiles are at most `C exp(-ϱ' ∑_{i≥2}|y_1 - y_i|/2)`").
-/

namespace Phi44.Proofs

/-- `D(y) = |y_1 - y_2| + |y_1 - y_3| + |y_1 - y_4|`. -/
@[expose] public noncomputable def refZ4Spread (ys : Fin 4 → Site) : ℝ :=
  siteNorm (ys 0 - ys 1) + siteNorm (ys 0 - ys 2) + siteNorm (ys 0 - ys 3)

/-- `∑_i |x - S y_i| ≥ |x - S y_1|/2 + (S/6) D(y)`. -/
private theorem spread_le (S : ℕ) (x : Site) (ys : Fin 4 → Site) :
    siteNorm (x - (S : ℤ) • ys 0) / 2 + S / 6 * refZ4Spread ys ≤ ∑ i, siteNorm (x - (S : ℤ) • ys i) := by
  have htri : ∀ i, S * siteNorm (ys 0 - ys i) ≤ siteNorm (x - (S : ℤ) • ys 0) + siteNorm (x - (S : ℤ) • ys i) := by
    intro i
    rw [← refZ4_siteNorm_smul, smul_sub, refZ4_siteNorm_sub_comm x]
    exact refZ4_siteNorm_sub_le _ x _
  have h1 := htri 1
  have h2 := htri 2
  have h3 := htri 3
  have h0 := refZ4_siteNorm_nonneg (x - (S : ℤ) • ys 0)
  have h1' := refZ4_siteNorm_nonneg (x - (S : ℤ) • ys 1)
  have h2' := refZ4_siteNorm_nonneg (x - (S : ℤ) • ys 2)
  have h3' := refZ4_siteNorm_nonneg (x - (S : ℤ) • ys 3)
  rw [Fin.sum_univ_four]
  unfold refZ4Spread
  nlinarith

variable {J : Site → Site → ℝ} {A a : ℝ} {S : ℕ}

/-- The product of four kernels is bounded by `A⁴ e^{-a|x - S y_1|}`. -/
public theorem refZ4_profile_term_le (hA : 0 ≤ A) (ha : 0 ≤ a)
    (hJ : ∀ x y, |J x y| ≤ A * Real.exp (-a * siteNorm (x - (S : ℤ) • y))) (x : Site) (ys : Fin 4 → Site) :
    |∏ i, J x (ys i)| ≤ A ^ 4 * Real.exp (-a * siteNorm (x - (S : ℤ) • ys 0)) := by
  rw [Finset.abs_prod, Fin.prod_univ_four]
  have hle : ∀ i, |J x (ys i)| ≤ A := fun i =>
    (hJ x (ys i)).trans (mul_le_of_le_one_right hA (Real.exp_le_one_iff.mpr
      (by nlinarith [refZ4_siteNorm_nonneg (x - (S : ℤ) • ys i)])))
  have h0 := hJ x (ys 0)
  calc |J x (ys 0)| * |J x (ys 1)| * |J x (ys 2)| * |J x (ys 3)|
      ≤ (A * Real.exp (-a * siteNorm (x - (S : ℤ) • ys 0))) * A * A * A := by
        gcongr
        · exact hle 1
        · exact hle 2
        · exact hle 3
    _ = A ^ 4 * Real.exp (-a * siteNorm (x - (S : ℤ) • ys 0)) := by ring

/-- The product of four kernels is summable in `x`. -/
public theorem refZ4_profile_summable (hA : 0 ≤ A) (ha : 0 < a)
    (hJ : ∀ x y, |J x y| ≤ A * Real.exp (-a * siteNorm (x - (S : ℤ) • y))) (ys : Fin 4 → Site) :
    Summable fun x => ∏ i, J x (ys i) :=
  ((refZ4_exp_summable ha ((S : ℤ) • ys 0)).mul_left (A ^ 4)).of_norm_bounded fun x => by
    rw [Real.norm_eq_abs]; exact refZ4_profile_term_le hA ha.le hJ x ys

/-- `|P(y)| ≤ A⁴ E e^{-(aS/6) D(y)}` with `E = ∑_x e^{-a|x|/2}`. -/
public theorem refZ4_profile_abs_le (hA : 0 ≤ A) (ha : 0 < a)
    (hJ : ∀ x y, |J x y| ≤ A * Real.exp (-a * siteNorm (x - (S : ℤ) • y))) (ys : Fin 4 → Site) :
    |∑' x, ∏ i, J x (ys i)| ≤
      A ^ 4 * (∑' x : Site, Real.exp (-(a / 2) * siteNorm (x - 0))) * Real.exp (-(a * S / 6) * refZ4Spread ys) := by
  have hE : Summable fun x : Site => Real.exp (-(a / 2) * siteNorm (x - (S : ℤ) • ys 0)) :=
    refZ4_exp_summable (half_pos ha) _
  have hterm : ∀ x, |∏ i, J x (ys i)| ≤
      A ^ 4 * Real.exp (-(a * S / 6) * refZ4Spread ys) * Real.exp (-(a / 2) * siteNorm (x - (S : ℤ) • ys 0)) := by
    intro x
    rw [Finset.abs_prod]
    calc ∏ i, |J x (ys i)| ≤ ∏ i, A * Real.exp (-a * siteNorm (x - (S : ℤ) • ys i)) := by
          gcongr with i; exact hJ x (ys i)
      _ = A ^ 4 * Real.exp (-a * ∑ i, siteNorm (x - (S : ℤ) • ys i)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
            Finset.mul_sum]
      _ ≤ A ^ 4 * Real.exp (-(a * S / 6) * refZ4Spread ys - (a / 2) * siteNorm (x - (S : ℤ) • ys 0)) := by
          gcongr
          have := spread_le S x ys
          nlinarith
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]; simp only [neg_mul]
  have hS : Summable fun x => ∏ i, J x (ys i) := refZ4_profile_summable hA ha hJ ys
  calc |∑' x, ∏ i, J x (ys i)| ≤ ∑' x, ‖∏ i, J x (ys i)‖ := norm_tsum_le_tsum_norm hS.norm
    _ ≤ ∑' x, A ^ 4 * Real.exp (-(a * S / 6) * refZ4Spread ys) *
          Real.exp (-(a / 2) * siteNorm (x - (S : ℤ) • ys 0)) :=
        hS.norm.tsum_le_tsum (fun x => by rw [Real.norm_eq_abs]; exact hterm x) (hE.mul_left _)
    _ = A ^ 4 * Real.exp (-(a * S / 6) * refZ4Spread ys) * ∑' x : Site, Real.exp (-(a / 2) * siteNorm (x - 0)) := by
        rw [tsum_mul_left]
        congr 1
        have := (Equiv.subRight ((S : ℤ) • ys 0)).tsum_eq (fun x : Site => Real.exp (-(a / 2) * siteNorm x))
        simpa only [Equiv.subRight_apply, sub_zero] using this
    _ = _ := by ring

/-- `e^{-κ(|x_1 - z_1| + |x_1 - z_2| + |x_1 - z_3|)}` is summable over `(z_1, z_2, z_3)`. -/
public theorem refZ4_spread_summable {κ : ℝ} (hκ : 0 < κ) (x₁ : Site) :
    Summable fun zs : Site × Site × Site =>
      Real.exp (-κ * (siteNorm (x₁ - zs.1) + siteNorm (x₁ - zs.2.1) + siteNorm (x₁ - zs.2.2))) := by
  have h1 : Summable fun z : Site => Real.exp (-κ * siteNorm (x₁ - z)) :=
    (refZ4_exp_summable hκ x₁).congr fun z => by rw [refZ4_siteNorm_sub_comm]
  have h0 : ∀ z : Site, 0 ≤ Real.exp (-κ * siteNorm (x₁ - z)) := fun _ => (Real.exp_pos _).le
  have h23 := h1.mul_of_nonneg h1 h0 h0
  have h := h1.mul_of_nonneg h23 h0 fun _ => mul_nonneg (h0 _) (h0 _)
  refine h.congr fun zs => ?_
  simp only [mul_add, neg_mul, Real.exp_add]
  ring

end Phi44.Proofs
