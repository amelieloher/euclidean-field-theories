module

public import Phi44Eps.Defs.S16.Sizes
public import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.Foundations.PacketWave.LatticeSums
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weighted sums for the tail of the flux

Paper `paper/phi44eps.tex`, lines 6606–6616. The sum of `(1+|x-x₀|/R)ⁿ e^{-a|x-x₀|/R}` over the torus is `O(R³)`; a convolution operator with a nonnegative kernel is bounded in the norm with the weight
`e^{a|x-x₀|}` by its weighted mass; and the tail of second moments `m` is bounded by first moments `e` and a bound `L` of the fourth moments. The interpolation between `L¹` and `L⁴` is used at each site in the
form `m ≤ t e + t⁻² L` with `t = τ e^{c|x-x₀|/(4R)}`, so that no decomposition into shells is needed.
-/

public section

open Finset
open scoped Matrix

namespace Phi44Eps.Proofs.FluxBounds

open MobilityBounds

variable {N : ℕ} [NeZero N]

/-- `∑_y e^{-6|y|/r} ≤ 512 r³` on the torus, for `r ≥ 1`. -/
private theorem sum_exp_le {r : ℝ} (hr : 1 ≤ r) : ∑ x : TorusSite N, Real.exp (-(6 * torusNorm x / r)) ≤ 512 * r ^ 3 := by
  have hr0 : 0 < r := by linarith
  obtain ⟨h1, h2⟩ := PacketWave.summable_and_tsum_inv_sq_le hr
  have h0 : 0 ≤ fun n : ℤ => (1 + ((n : ℝ) / r) ^ 2)⁻¹ := fun n => by positivity
  obtain ⟨h3, h4⟩ := PacketWave.summable_and_tsum_prod_le h0 h1
  have hy (y : Site) : Real.exp (-(6 * siteNorm y / r)) ≤ ∏ i, (1 + ((y i : ℝ) / r) ^ 2)⁻¹ := by
    have hk (i : Fin 3) : Real.exp (-(2 * siteNorm y / r)) ≤ (1 + ((y i : ℝ) / r) ^ 2)⁻¹ := by
      rw [Real.exp_neg]
      refine inv_anti₀ (by positivity) ?_
      have h5 : |(y i : ℝ) / r| ≤ siteNorm y / r := by
        rw [abs_div, abs_of_pos hr0]
        exact div_le_div_of_nonneg_right (KernelBounds.abs_coord_le_siteNorm y i) hr0.le
      have h6 : (0 : ℝ) ≤ siteNorm y / r := (abs_nonneg _).trans h5
      calc 1 + ((y i : ℝ) / r) ^ 2 ≤ (siteNorm y / r + 1) ^ 2 := by
            rw [← sq_abs]
            nlinarith [abs_nonneg ((y i : ℝ) / r)]
        _ ≤ Real.exp (siteNorm y / r) ^ 2 := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) 2
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc Real.exp (-(6 * siteNorm y / r)) = ∏ _i : Fin 3, Real.exp (-(2 * siteNorm y / r)) := by
          rw [prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
      _ ≤ _ := prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => hk i
  calc ∑ x : TorusSite N, Real.exp (-(6 * torusNorm x / r)) ≤ ∑ x : TorusSite N, ∏ i, (1 + ((torusRep x i : ℝ) / r) ^ 2)⁻¹ := sum_le_sum fun x _ => hy (torusRep x)
    _ = ∑' x : TorusSite N, ∏ i, (1 + ((torusRep x i : ℝ) / r) ^ 2)⁻¹ := (tsum_fintype _).symm
    _ ≤ ∑' y : Site, ∏ i, (1 + ((y i : ℝ) / r) ^ 2)⁻¹ :=
        (h3.comp_injective FiniteSet.torusRep_injective).tsum_le_tsum_of_inj torusRep FiniteSet.torusRep_injective
          (fun y _ => prod_nonneg fun i _ => h0 (y i)) (fun x => le_rfl) h3
    _ ≤ (8 * r) ^ 3 := h4.trans (pow_le_pow_left₀ (tsum_nonneg h0) h2 3)
    _ = _ := by ring

/-- `∑ₓ (1+|x-x₀|/R)ⁿ e^{-a|x-x₀|/R} ≤ D R³` on every torus. -/
theorem exists_sum_weight_le (n : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) : ∃ D : ℝ, 0 < D ∧ ∀ (N : ℕ) [NeZero N] (R : ℝ) (x₀ : TorusSite N), 1 ≤ R →
    ∑ x : TorusSite N, (1 + torusNorm (x - x₀) / R) ^ n * Real.exp (-(a * (torusNorm (x - x₀) / R))) ≤ D * R ^ 3 := by
  refine ⟨n.factorial * (2 / a) ^ n * Real.exp (a / 2) * (512 * (12 / a) ^ 3), by positivity, fun N _ R x₀ hR => ?_⟩
  have hR0 : 0 < R := by linarith
  refine ((Equiv.subRight x₀).sum_comp fun w => (1 + torusNorm w / R) ^ n * Real.exp (-(a * (torusNorm w / R)))).trans_le ?_
  have h1 (x : TorusSite N) : (1 + torusNorm x / R) ^ n * Real.exp (-(a * (torusNorm x / R))) ≤
      n.factorial * (2 / a) ^ n * Real.exp (a / 2) * Real.exp (-(6 * torusNorm x / (12 * R / a))) := by
    have hu : 0 ≤ torusNorm x / R := div_nonneg (FiniteSet.torusNorm_nonneg x) hR0.le
    set u := torusNorm x / R
    have h2 := Real.pow_div_factorial_le_exp (a / 2 * (1 + u)) (by positivity) n
    rw [div_le_iff₀ (by positivity)] at h2
    have h3 : (1 + u) ^ n = (2 / a) ^ n * (a / 2 * (1 + u)) ^ n := by
      rw [← mul_pow]
      congr 1
      field_simp
    have h4 : 6 * torusNorm x / (12 * R / a) = a / 2 * u := by
      simp only [u]
      field_simp
      ring
    have h5 : Real.exp (a / 2 * (1 + u)) * Real.exp (-(a * u)) = Real.exp (a / 2) * Real.exp (-(a / 2 * u)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [h3, h4]
    calc _ ≤ (2 / a) ^ n * (Real.exp (a / 2 * (1 + u)) * n.factorial) * Real.exp (-(a * u)) := by gcongr
      _ = (2 / a) ^ n * n.factorial * (Real.exp (a / 2 * (1 + u)) * Real.exp (-(a * u))) := by ring
      _ = _ := by rw [h5]; ring
  have h6 : 1 ≤ 12 * R / a := (one_le_div ha).2 (by linarith)
  refine (sum_le_sum fun x _ => h1 x).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_exp_le h6) (by positivity)).trans_eq ?_
  ring

/-- **Schur's bound with an exponential weight**: `|A b|_* ≤ (∑ₓ e^{a|x|}A(x)) |b|_*`. -/
theorem sum_sq_mulVec_le {A : Matrix (TorusSite N) (TorusSite N) ℝ} (hA : IsConv A) (hA0 : ∀ x, 0 ≤ A x 0) {a : ℝ} (ha : 0 ≤ a) (x₀ : TorusSite N) {b : TorusField N} (hb : 0 ≤ b) :
    ∑ x, (Real.exp (a * torusNorm (x - x₀)) * (A *ᵥ b) x) ^ 2 ≤ mass a A ^ 2 * ∑ y, (Real.exp (a * torusNorm (y - x₀)) * b y) ^ 2 := by
  let k : TorusField N := fun x => Real.exp (a * torusNorm x) * A x 0
  let w : TorusField N := fun y => Real.exp (a * torusNorm (y - x₀)) * b y
  have hk (x : TorusSite N) : 0 ≤ k x := mul_nonneg (Real.exp_pos _).le (hA0 x)
  have hw (x : TorusSite N) : 0 ≤ w x := mul_nonneg (Real.exp_pos _).le (hb x)
  have hm (x : TorusSite N) : ∑ y, k (x - y) = mass a A := (Equiv.subLeft x).sum_comp k
  have hn (y : TorusSite N) : ∑ x, k (x - y) = mass a A := (Equiv.subRight y).sum_comp k
  have h1 (x : TorusSite N) : Real.exp (a * torusNorm (x - x₀)) * (A *ᵥ b) x ≤ ∑ y, k (x - y) * w y := by
    rw [Matrix.mulVec, dotProduct, mul_sum]
    refine sum_le_sum fun y _ => ?_
    have h2 := FiniteSet.torusNorm_add_le (x - y) (y - x₀)
    rw [sub_add_sub_cancel] at h2
    have h3 : Real.exp (a * torusNorm (x - x₀)) ≤ Real.exp (a * torusNorm (x - y)) * Real.exp (a * torusNorm (y - x₀)) := by
      rw [← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 ha)
    rw [hA x y]
    refine (mul_le_mul_of_nonneg_right h3 (mul_nonneg (hA0 _) (hb y))).trans_eq ?_
    simp only [k, w]
    ring
  have h4 (x : TorusSite N) : (Real.exp (a * torusNorm (x - x₀)) * (A *ᵥ b) x) ^ 2 ≤ mass a A * ∑ y, k (x - y) * w y ^ 2 := by
    have h5 : 0 ≤ (A *ᵥ b) x := sum_nonneg fun y _ => mul_nonneg ((hA0 (x - y)).trans_eq (hA x y).symm) (hb y)
    refine (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le h5) (h1 x) 2).trans ?_
    have h6 := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (TorusSite N)) (r := fun y => k (x - y) * w y) (f := fun y => k (x - y)) (g := fun y => k (x - y) * w y ^ 2)
      (fun y _ => hk _) (fun y _ => mul_nonneg (hk _) (sq_nonneg _)) (fun y _ => le_of_eq (by ring))
    rwa [hm] at h6
  refine (sum_le_sum fun x _ => h4 x).trans_eq ?_
  rw [← mul_sum, sum_comm]
  simp_rw [← sum_mul, hn]
  rw [← mul_sum]
  ring

/-- **The tail of second moments** from first moments `e` and a bound `L` of the fourth moments, by interpolation at each site. -/
theorem tail_le {c D R j τ L P : ℝ} (hc : 0 < c) (hR : 0 < R) (hτ : 0 < τ) (hL : 0 ≤ L) (x₀ : TorusSite N) {m e : TorusField N}
    (hm : ∀ x, ∀ t : ℝ, 0 < t → m x ≤ t * e x + (t ^ 2)⁻¹ * L) (hP : ∑ x, (Real.exp (c * (torusNorm (x - x₀) / R)) * e x) ^ 2 ≤ P)
    (h16 : ∑ x : TorusSite N, (1 + torusNorm (x - x₀) / R) ^ 16 * Real.exp (-(c * (torusNorm (x - x₀) / R))) ≤ D * R ^ 3)
    (h8 : ∑ x : TorusSite N, (1 + torusNorm (x - x₀) / R) ^ 8 * Real.exp (-(c / 4 * (torusNorm (x - x₀) / R))) ≤ D * R ^ 3) :
    ∑ x with (2 : ℝ) ^ j * R < torusNorm (x - x₀), (1 + torusNorm (x - x₀) / R) ^ 8 * m x ≤
      Real.exp (-(c * (2 : ℝ) ^ j / 4)) * (P + τ ^ 2 * (D * R ^ 3) + (τ ^ 2)⁻¹ * L * (D * R ^ 3)) := by
  let u : TorusField N := fun x => torusNorm (x - x₀) / R
  have hu (x : TorusSite N) : 0 ≤ u x := div_nonneg (FiniteSet.torusNorm_nonneg _) hR.le
  let G : TorusField N := fun x => (Real.exp (c * u x) * e x) ^ 2 + τ ^ 2 * ((1 + u x) ^ 16 * Real.exp (-(c * u x))) + (τ ^ 2)⁻¹ * L * ((1 + u x) ^ 8 * Real.exp (-(c / 4 * u x)))
  have hG (x : TorusSite N) : 0 ≤ G x := by
    have := hu x
    positivity
  have h1 (x : TorusSite N) (hx : (2 : ℝ) ^ j < u x) : (1 + u x) ^ 8 * m x ≤ Real.exp (-(c * (2 : ℝ) ^ j / 4)) * G x := by
    have hux := hu x
    set E := Real.exp (c / 4 * u x) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have e1 : Real.exp (c * u x) = E ^ 4 := by rw [hE, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : Real.exp (-(c * u x)) = (E ^ 4)⁻¹ := by rw [Real.exp_neg, e1]
    have e3 : Real.exp (-(c / 4 * u x)) = E⁻¹ := by rw [Real.exp_neg]
    have h2 : (1 + u x) ^ 8 * m x ≤ (1 + u x) ^ 8 * (τ * E * e x + ((τ * E) ^ 2)⁻¹ * L) := mul_le_mul_of_nonneg_left (hm x _ (by positivity)) (by positivity)
    have h3 : (1 + u x) ^ 8 * (τ * E * e x + ((τ * E) ^ 2)⁻¹ * L) ≤ E⁻¹ * G x := by
      simp only [G, e1, e2, e3]
      have h4 : τ * (1 + u x) ^ 8 * E ^ 2 * e x ≤ (E ^ 4 * e x) ^ 2 + τ ^ 2 * ((1 + u x) ^ 16 * (E ^ 4)⁻¹) := by
        have h5 : (0 : ℝ) ≤ (E ^ 4 * e x - τ * (1 + u x) ^ 8 * (E ^ 2)⁻¹) ^ 2 := sq_nonneg _
        have h6 : (E ^ 4 * e x) * (τ * (1 + u x) ^ 8 * (E ^ 2)⁻¹) = τ * (1 + u x) ^ 8 * E ^ 2 * e x := by field_simp
        have h7 : (τ * (1 + u x) ^ 8 * (E ^ 2)⁻¹) ^ 2 = τ ^ 2 * ((1 + u x) ^ 16 * (E ^ 4)⁻¹) := by
          rw [mul_pow, mul_pow, inv_pow, ← pow_mul, ← pow_mul]
          ring
        have h8 : 0 ≤ (E ^ 4 * e x) ^ 2 := sq_nonneg _
        have h9 : 0 ≤ (τ * (1 + u x) ^ 8 * (E ^ 2)⁻¹) ^ 2 := sq_nonneg _
        rw [← h6, ← h7]
        nlinarith only [h5, h8, h9]
      calc _ = E⁻¹ * (τ * (1 + u x) ^ 8 * E ^ 2 * e x + (τ ^ 2)⁻¹ * L * ((1 + u x) ^ 8 * E⁻¹)) := by field_simp
        _ ≤ _ := by gcongr
    have h5 : E⁻¹ ≤ Real.exp (-(c * (2 : ℝ) ^ j / 4)) := by
      rw [← e3]
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      nlinarith
    exact (h2.trans h3).trans (mul_le_mul_of_nonneg_right h5 (hG x))
  calc _ ≤ ∑ x with (2 : ℝ) ^ j * R < torusNorm (x - x₀), Real.exp (-(c * (2 : ℝ) ^ j / 4)) * G x :=
        sum_le_sum fun x hx => h1 x ((lt_div_iff₀ hR).2 (mem_filter.1 hx).2)
    _ ≤ ∑ x, Real.exp (-(c * (2 : ℝ) ^ j / 4)) * G x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => mul_nonneg (Real.exp_pos _).le (hG x)
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      simp only [G, sum_add_distrib, ← mul_sum]
      exact add_le_add (add_le_add hP (mul_le_mul_of_nonneg_left h16 (sq_nonneg _))) (mul_le_mul_of_nonneg_left h8 (by positivity))

end Phi44Eps.Proofs.FluxBounds
