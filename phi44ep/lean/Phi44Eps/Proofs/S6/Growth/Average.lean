module

public import Phi44Eps.Statements.S6.Cube
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# The average of the test in a cube (paper, e.bubble.average, Step 1 of the proof of Proposition 6.2, lines 1645–1657)

`G` is a nonnegative function on `ℤ³` that does not increase if the numbers `|x_i|` increase. The last sum in (e.bubble.cube) is summed over `n = l+1,…,2l`. The sites at the distance `≥ l/2`
from the face contribute at most `4 l^{-3/2} ∑_{|x| ≤ 2l} G(x)` for each `n`. At a fixed distance `j < l/2` the sum over `n` telescopes.

* `rpow_three_halves`: `t^{3/2} = t √t`.
* `sum_defect_le`: the sum over `n` is at most `12 l^{-1/2} ∑_{|x| ≤ 2l} G(x)`.
* `average_le`: (e.bubble.average).
-/

public section

open Finset

namespace Phi44Eps.Proofs.Growth

theorem rpow_three_halves {t : ℝ} (ht : 0 ≤ t) : t ^ (3 / 2 : ℝ) = t * √t := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add_of_nonneg ht (by norm_num) (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]

theorem mem_box {n : ℕ} {x : Site} : x ∈ box n ↔ ∀ i, |x i| ≤ (n : ℤ) := by
  simp [box, Fintype.mem_piFinset, abs_le]

/-- `∑_{j ≤ l} j^{-1/2} ≤ 2 √l`. -/
private theorem sum_inv_sqrt_le (l : ℕ) : ∑ j ∈ Ioc 0 l, (√(j : ℝ))⁻¹ ≤ 2 * √(l : ℝ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le l) (Nat.le_succ l), Nat.Ioc_succ_singleton, sum_singleton]
    have h1 : 0 < √((l + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have h2 : √((l + 1 : ℕ) : ℝ) ^ 2 = l + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have h3 : √(l : ℝ) ^ 2 = l := Real.sq_sqrt (by positivity)
    have h4 : (√((l + 1 : ℕ) : ℝ))⁻¹ ≤ 2 * √((l + 1 : ℕ) : ℝ) - 2 * √(l : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ h1]
      nlinarith [sq_nonneg (√((l + 1 : ℕ) : ℝ) - √(l : ℝ))]
    linarith

/-- The telescoping sum of line 1651. -/
private theorem telescope {g : ℕ → ℝ} (h0 : ∀ i, 0 ≤ g i) (ha : Antitone g) {l j : ℕ} (hj : 2 * j < l) :
    ∑ n ∈ Ioc l (2 * l), (g (n - j) - g (n + j)) ≤ 2 * j * (2 / l * ∑ i ∈ range ((l + 1) / 2), g i) := by
  have hl : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have e1 : ∑ n ∈ Ioc l (2 * l), g (n - j) = ∑ i ∈ Ioc (l - j) (2 * l - j), g i := by
    have : Ioc l (2 * l) = (Ioc (l - j) (2 * l - j)).image (· + j) := by
      rw [image_add_right_Ioc]; congr 1 <;> omega
    rw [this, sum_image fun a _ b _ h => Nat.add_right_cancel h]
    exact sum_congr rfl fun i _ => by rw [Nat.add_sub_cancel]
  have e2 : ∑ n ∈ Ioc l (2 * l), g (n + j) = ∑ i ∈ Ioc (l + j) (2 * l + j), g i := by
    rw [← image_add_right_Ioc, sum_image fun a _ b _ h => Nat.add_right_cancel h]
  have e3 : ∑ i ∈ Ioc (l - j) (2 * l - j), g i ≤ ∑ i ∈ Ioc (l - j) (l + j), g i + ∑ i ∈ Ioc (l + j) (2 * l + j), g i := by
    rw [sum_Ioc_consecutive _ (by omega) (by omega)]
    exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (by omega)) fun i _ _ => h0 i
  have e4 (i : ℕ) (hi : i ∈ Ioc (l - j) (l + j)) : g i ≤ 2 / l * ∑ i ∈ range ((l + 1) / 2), g i := by
    have h1 : ((l + 1) / 2 : ℕ) * g i ≤ ∑ k ∈ range ((l + 1) / 2), g k := by
      have := card_nsmul_le_sum (range ((l + 1) / 2)) g (g i) fun k hk => ha (by
        have := mem_range.1 hk
        have := (mem_Ioc.1 hi).1
        omega)
      rwa [card_range, nsmul_eq_mul] at this
    have h2 : (l : ℝ) ≤ 2 * ((l + 1) / 2 : ℕ) := by exact_mod_cast (by omega : l ≤ 2 * ((l + 1) / 2))
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    nlinarith [mul_le_mul_of_nonneg_right h2 (h0 i)]
  have e5 := sum_le_card_nsmul _ _ _ e4
  rw [Nat.card_Ioc, nsmul_eq_mul, show l + j - (l - j) = 2 * j by omega] at e5
  push_cast at e5
  rw [sum_sub_distrib, e1, e2]
  linarith

variable {G : Site → ℝ}

/-- The planes `{x₁ = const}` in the box `{|x|_∞ ≤ 2l}`. -/
private def plane (l : ℕ) : Finset (ℤ × ℤ) := Icc (-(2 * l : ℤ)) (2 * l) ×ˢ Icc (-(2 * l : ℤ)) (2 * l)

private theorem mem_plane {l : ℕ} {z : ℤ × ℤ} : z ∈ plane l ↔ |z.1| ≤ 2 * l ∧ |z.2| ≤ 2 * l := by
  simp [plane, abs_le]

private theorem sum_half_le (h0 : ∀ x, 0 ≤ G x) {l : ℕ} : ∑ z ∈ plane l, ∑ i ∈ range ((l + 1) / 2), G ![(i : ℤ), z.1, z.2] ≤ ∑ x ∈ box (2 * l), G x := by
  rw [← sum_product (f := fun p : (ℤ × ℤ) × ℕ => G ![(p.2 : ℤ), p.1.1, p.1.2])]
  have hinj : Set.InjOn (fun p : (ℤ × ℤ) × ℕ => (![(p.2 : ℤ), p.1.1, p.1.2] : Site)) (plane l ×ˢ range ((l + 1) / 2) : Finset _) := fun p _ q _ h => by
    have h1 := congrFun h 0
    have h2 := congrFun h 1
    have h3 := congrFun h 2
    simp only [Matrix.cons_val] at h1 h2 h3
    exact Prod.ext (Prod.ext h2 h3) (by exact_mod_cast h1)
  rw [← sum_image (f := G) hinj]
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => h0 x
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
  obtain ⟨hz, hi⟩ := mem_product.1 hp
  have hz := mem_plane.1 hz
  have hi := mem_range.1 hi
  refine mem_box.2 fun k => ?_
  fin_cases k
  · simp only [Fin.zero_eta, Matrix.cons_val]
    rw [abs_of_nonneg (by positivity)]
    omega
  · simpa using hz.1
  · simpa using hz.2

/-- The mirror image is farther from the origin. -/
private theorem mirror_le (hm : ∀ x y : Site, (∀ i, |x i| ≤ |y i|) → G y ≤ G x) {n a : ℤ} (hn : 0 ≤ n) (ha : a ≤ n) (z w : ℤ) :
    G ![2 * n - a, z, w] ≤ G ![a, z, w] := by
  refine hm _ _ fun i => ?_
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val]
    exact abs_le_abs (by omega) (by omega)
  · exact le_rfl
  · exact le_rfl

/-- The last sum in (e.bubble.cube) for one `n`: the sites far from the face, and the sites at the distance `j < l/2`. -/
private theorem defect_le (h0 : ∀ x, 0 ≤ G x) (hm : ∀ x y : Site, (∀ i, |x i| ≤ |y i|) → G y ≤ G x) {l n : ℕ} (hl : 1 ≤ l) (hn : n ∈ Ioc l (2 * l)) :
    ∑ x ∈ cube n, (G x - G ![2 * (n : ℤ) - x 0, x 1, x 2]) / ((n : ℝ) - x 0) ^ (3 / 2 : ℝ) ≤
      4 / (l * √(l : ℝ)) * ∑ x ∈ box (2 * l), G x +
        ∑ j ∈ Ioc 0 ((l - 1) / 2), ∑ z ∈ plane l, (G ![((n - j : ℕ) : ℤ), z.1, z.2] - G ![((n + j : ℕ) : ℤ), z.1, z.2]) / (j * √(j : ℝ)) := by
  obtain ⟨hn1, hn2⟩ := mem_Ioc.1 hn
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  set T : Site → ℝ := fun x => (G x - G ![2 * (n : ℤ) - x 0, x 1, x 2]) / ((n : ℝ) - x 0) ^ (3 / 2 : ℝ) with hT
  have hx3 (x : Site) : x = ![x 0, x 1, x 2] := by funext k; fin_cases k <;> rfl
  have hT0 (x : Site) (hx : x 0 ≤ n) : 0 ≤ T x := by
    refine div_nonneg (sub_nonneg.2 ?_) (Real.rpow_nonneg (sub_nonneg.2 (by exact_mod_cast hx)) _)
    have := mirror_le hm (Int.natCast_nonneg n) hx (x 1) (x 2)
    rwa [← hx3] at this
  rw [← sum_filter_add_sum_filter_not (cube n) (fun x : Site => (l : ℤ) ≤ 2 * (n - x 0))]
  refine add_le_add ?_ ?_
  · rw [mul_sum]
    refine le_trans (sum_le_sum fun x hx => ?_) (sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => mul_nonneg (by positivity) (h0 x))
    · obtain ⟨-, hx2⟩ := mem_filter.1 hx
      have hd : (l : ℝ) / 2 ≤ (n : ℝ) - x 0 := by
        have : (l : ℝ) ≤ 2 * ((n : ℝ) - x 0) := by exact_mod_cast hx2
        linarith
      have hs : (l : ℝ) * √l / 4 ≤ ((n : ℝ) - x 0) ^ (3 / 2 : ℝ) := by
        rw [rpow_three_halves (by linarith)]
        have h2 : √(l : ℝ) / 2 ≤ √((n : ℝ) - x 0) := by
          refine Real.le_sqrt_of_sq_le ?_
          rw [div_pow, Real.sq_sqrt hl0.le]
          linarith
        calc (l : ℝ) * √l / 4 = l / 2 * (√l / 2) := by ring
          _ ≤ _ := mul_le_mul hd h2 (by positivity) (by linarith)
      have hp : 0 < (l : ℝ) * √l / 4 := by positivity
      calc T x ≤ G x / ((n : ℝ) - x 0) ^ (3 / 2 : ℝ) := div_le_div_of_nonneg_right (sub_le_self _ (h0 _)) (hp.le.trans hs)
        _ ≤ G x / ((l : ℝ) * √l / 4) := div_le_div_of_nonneg_left (h0 x) hp hs
        _ = _ := by field_simp
    · have := mem_cube.1 (mem_filter.1 hx).1
      exact mem_box.2 fun i => by have := this i; push_cast; omega
  · rw [← sum_product (f := fun p : ℕ × ℤ × ℤ => (G ![((n - p.1 : ℕ) : ℤ), p.2.1, p.2.2] - G ![((n + p.1 : ℕ) : ℤ), p.2.1, p.2.2]) / (p.1 * √(p.1 : ℝ)))]
    let e : ℕ × ℤ × ℤ → Site := fun p => ![((n - p.1 : ℕ) : ℤ), p.2.1, p.2.2]
    have hjn {p : ℕ × ℤ × ℤ} (hp : p ∈ Ioc 0 ((l - 1) / 2) ×ˢ plane l) : 0 < p.1 ∧ p.1 < n := by
      have := mem_Ioc.1 (mem_product.1 hp).1
      omega
    have hinj : Set.InjOn e (Ioc 0 ((l - 1) / 2) ×ˢ plane l : Finset _) := fun p hp q hq h => by
      have h1 := congrFun h 0
      have h2 := congrFun h 1
      have h3 := congrFun h 2
      simp only [e, Matrix.cons_val] at h1 h2 h3
      have := hjn hp
      have := hjn hq
      exact Prod.ext (by omega) (Prod.ext h2 h3)
    have hval {p : ℕ × ℤ × ℤ} (hp : p ∈ Ioc 0 ((l - 1) / 2) ×ˢ plane l) :
        T (e p) = (G ![((n - p.1 : ℕ) : ℤ), p.2.1, p.2.2] - G ![((n + p.1 : ℕ) : ℤ), p.2.1, p.2.2]) / (p.1 * √(p.1 : ℝ)) := by
      have h1 := hjn hp
      have h2 : (2 * (n : ℤ) - ((n - p.1 : ℕ) : ℤ)) = ((n + p.1 : ℕ) : ℤ) := by omega
      have h3 : (n : ℝ) - (((n - p.1 : ℕ) : ℤ) : ℝ) = p.1 := by
        rw [Int.cast_natCast, Nat.cast_sub h1.2.le]; ring
      simp only [hT, e, Matrix.cons_val]
      rw [h2, h3, rpow_three_halves (Nat.cast_nonneg _)]
    rw [← sum_congr rfl fun p hp => hval hp, ← sum_image (f := T) hinj]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x hx _ => ?_
    · obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      have hc := mem_cube.1 hx1
      have c0 := abs_lt.1 (hc 0)
      have c1 := hc 1
      have c2 := hc 2
      refine mem_image.2 ⟨((n - x 0).toNat, x 1, x 2), mem_product.2 ⟨mem_Ioc.2 ⟨by omega, by omega⟩, mem_plane.2 ⟨by dsimp only; omega, by dsimp only; omega⟩⟩, ?_⟩
      rw [hx3 x]
      simp only [e, Matrix.cons_val]
      congr 1
      omega
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      refine hT0 _ ?_
      simp only [e, Matrix.cons_val]
      omega

/-- The last sum in (e.bubble.cube), summed over `n = l+1,…,2l`. -/
theorem sum_defect_le (h0 : ∀ x, 0 ≤ G x) (hm : ∀ x y : Site, (∀ i, |x i| ≤ |y i|) → G y ≤ G x) {l : ℕ} (hl : 1 ≤ l) :
    ∑ n ∈ Ioc l (2 * l), ∑ x ∈ cube n, (G x - G ![2 * (n : ℤ) - x 0, x 1, x 2]) / ((n : ℝ) - x 0) ^ (3 / 2 : ℝ) ≤
      l * (12 / (l * √(l : ℝ)) * ∑ x ∈ box (2 * l), G x) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  set S := ∑ x ∈ box (2 * l), G x with hS
  have hS0 : 0 ≤ S := sum_nonneg fun x _ => h0 x
  have hs0 : 0 < √(l : ℝ) := Real.sqrt_pos.2 hl0
  have hs2 : √(l : ℝ) * √(l : ℝ) = l := Real.mul_self_sqrt hl0.le
  have hnear : ∑ n ∈ Ioc l (2 * l), ∑ j ∈ Ioc 0 ((l - 1) / 2), ∑ z ∈ plane l,
      (G ![((n - j : ℕ) : ℤ), z.1, z.2] - G ![((n + j : ℕ) : ℤ), z.1, z.2]) / (j * √(j : ℝ)) ≤ 4 / l * S * (2 * √(l : ℝ)) := by
    rw [sum_comm]
    calc _ ≤ ∑ j ∈ Ioc 0 ((l - 1) / 2), 4 / l * S * (√(j : ℝ))⁻¹ := by
          refine sum_le_sum fun j hj => ?_
          obtain ⟨hj0, hj1⟩ := mem_Ioc.1 hj
          have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
          have hsj : 0 < √(j : ℝ) := Real.sqrt_pos.2 hj'
          rw [sum_comm]
          calc _ ≤ ∑ z ∈ plane l, 2 * j * (2 / l * ∑ i ∈ range ((l + 1) / 2), G ![(i : ℤ), z.1, z.2]) / (j * √(j : ℝ)) := by
                refine sum_le_sum fun z _ => ?_
                rw [← sum_div]
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                refine telescope (g := fun i : ℕ => G ![(i : ℤ), z.1, z.2]) (fun i => h0 _) (fun a b hab => hm _ _ fun i => ?_) (by omega)
                fin_cases i
                · simpa using hab
                · exact le_rfl
                · exact le_rfl
            _ = 4 / l * (√(j : ℝ))⁻¹ * ∑ z ∈ plane l, ∑ i ∈ range ((l + 1) / 2), G ![(i : ℤ), z.1, z.2] := by
                rw [mul_sum]
                refine sum_congr rfl fun z _ => ?_
                field_simp
                ring
            _ ≤ 4 / l * (√(j : ℝ))⁻¹ * S := mul_le_mul_of_nonneg_left (sum_half_le h0) (by positivity)
            _ = _ := by ring
      _ = 4 / l * S * ∑ j ∈ Ioc 0 ((l - 1) / 2), (√(j : ℝ))⁻¹ := (mul_sum _ _ _).symm
      _ ≤ 4 / l * S * ∑ j ∈ Ioc 0 l, (√(j : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (by omega)) fun j _ _ => by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inv_sqrt_le l) (by positivity)
  refine (sum_le_sum fun n hn => defect_le h0 hm hl hn).trans ?_
  rw [sum_add_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul, show 2 * l - l = l by omega]
  refine (add_le_add_right hnear _).trans (le_of_eq ?_)
  have e : 4 / (l : ℝ) * S * (2 * √(l : ℝ)) = l * (8 / (l * √(l : ℝ)) * S) := by
    field_simp
    rw [sq, hs2]
    ring
  rw [e]
  ring

/-- **(e.bubble.average)**, line 1647: the average of (e.bubble.cube) over `n = l+1,…,2l`. The number `X` stands for `χ_R`. -/
theorem average_le (h0 : ∀ x, 0 ≤ G x) (hm : ∀ x y : Site, (∀ i, |x i| ≤ |y i|) → G y ≤ G x) {C X : ℝ} (hC : 0 < C) (hX : 0 < X)
    (htest : ∀ n : ℕ, 1 ≤ n → 1 - C / (n : ℝ) ^ (3 / 2 : ℝ) ≤ X⁻¹ * ∑ x ∈ cube n, G x +
      C * ∑ x ∈ cube n, (G x - G ![2 * (n : ℤ) - x 0, x 1, x 2]) / ((n : ℝ) - x 0) ^ (3 / 2 : ℝ)) {l : ℕ} (hl : 1 ≤ l) :
    1 - C / (l * √(l : ℝ)) ≤ (X⁻¹ + 12 * C / (l * √(l : ℝ))) * ∑ x ∈ box (2 * l), G x := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  set S := ∑ x ∈ box (2 * l), G x with hS
  have h1 : ∑ n ∈ Ioc l (2 * l), (1 - C / (l * √(l : ℝ))) ≤ ∑ n ∈ Ioc l (2 * l), (X⁻¹ * S +
      C * ∑ x ∈ cube n, (G x - G ![2 * (n : ℤ) - x 0, x 1, x 2]) / ((n : ℝ) - x 0) ^ (3 / 2 : ℝ)) := by
    refine sum_le_sum fun n hn => ?_
    obtain ⟨hn1, hn2⟩ := mem_Ioc.1 hn
    have hln : (l : ℝ) ≤ n := by exact_mod_cast hn1.le
    refine le_trans ?_ ((htest n (by omega)).trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hX).le) _))
    · rw [rpow_three_halves (Nat.cast_nonneg n)]
      gcongr
    · exact sum_le_sum_of_subset_of_nonneg (fun x hx => mem_box.2 fun i => by have := mem_cube.1 hx i; push_cast; omega) fun x _ _ => h0 x
  rw [sum_const, sum_add_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul, nsmul_eq_mul, show 2 * l - l = l by omega, ← mul_sum] at h1
  have h2 := mul_le_mul_of_nonneg_left (sum_defect_le h0 hm hl) hC.le
  refine le_of_mul_le_mul_left (h1.trans ((add_le_add_right h2 _).trans (le_of_eq ?_))) hl0
  ring

end Phi44Eps.Proofs.Growth
