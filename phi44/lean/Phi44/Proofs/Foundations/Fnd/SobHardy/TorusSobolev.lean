module

public import Phi44.Proofs.Foundations.Fnd.SobHardy.Energy
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Sobolev term on line 694 via coordinate lines and Loomis–Whitney. -/

open Finset Real

namespace Phi44.Proofs

/-- Hölder's inequality for three nonnegative families with exponent `1/3` each. -/
private theorem sobHardy_holder3 {ι : Type*} (s : Finset ι) (u v w : ι → ℝ) (hu : ∀ t, 0 ≤ u t)
    (hv : ∀ t, 0 ≤ v t) (hw : ∀ t, 0 ≤ w t) :
    ∑ t ∈ s, u t ^ (1 / 3 : ℝ) * v t ^ (1 / 3 : ℝ) * w t ^ (1 / 3 : ℝ) ≤
      (∑ t ∈ s, u t) ^ (1 / 3 : ℝ) * (∑ t ∈ s, v t) ^ (1 / 3 : ℝ) *
        (∑ t ∈ s, w t) ^ (1 / 3 : ℝ) := by
  set U := ∑ t ∈ s, u t
  set V := ∑ t ∈ s, v t
  set W := ∑ t ∈ s, w t
  have hU : 0 ≤ U := sum_nonneg fun t _ => hu t
  have hV : 0 ≤ V := sum_nonneg fun t _ => hv t
  have hW : 0 ≤ W := sum_nonneg fun t _ => hw t
  have hp : (1 / 3 : ℝ) ≠ 0 := by norm_num
  -- degenerate totals
  have hzero : ∀ (z : ι → ℝ), (∀ t, 0 ≤ z t) → ∑ t ∈ s, z t = 0 → ∀ t ∈ s, z t = 0 :=
    fun z hz h => (sum_eq_zero_iff_of_nonneg fun t _ => hz t).1 h
  rcases hU.lt_or_eq with hU' | hU'
  swap
  · have := hzero u hu hU'.symm
    rw [sum_eq_zero fun t ht => by rw [this t ht, zero_rpow hp]; ring]
    positivity
  rcases hV.lt_or_eq with hV' | hV'
  swap
  · have := hzero v hv hV'.symm
    rw [sum_eq_zero fun t ht => by rw [this t ht, zero_rpow hp]; ring]
    positivity
  rcases hW.lt_or_eq with hW' | hW'
  swap
  · have := hzero w hw hW'.symm
    rw [sum_eq_zero fun t ht => by rw [this t ht, zero_rpow hp]; ring]
    positivity
  have key : ∀ t, u t ^ (1 / 3 : ℝ) * v t ^ (1 / 3 : ℝ) * w t ^ (1 / 3 : ℝ) ≤
      U ^ (1 / 3 : ℝ) * V ^ (1 / 3 : ℝ) * W ^ (1 / 3 : ℝ) *
        (1 / 3 * (u t / U) + 1 / 3 * (v t / V) + 1 / 3 * (w t / W)) := by
    intro t
    have hg := geom_mean_le_arith_mean3_weighted (w₁ := 1 / 3) (w₂ := 1 / 3) (w₃ := 1 / 3)
      (p₁ := u t / U) (p₂ := v t / V) (p₃ := w t / W) (by norm_num) (by norm_num) (by norm_num)
      (div_nonneg (hu t) hU) (div_nonneg (hv t) hV) (div_nonneg (hw t) hW) (by norm_num)
    rw [div_rpow (hu t) hU, div_rpow (hv t) hV, div_rpow (hw t) hW] at hg
    have hU3 : 0 < U ^ (1 / 3 : ℝ) := rpow_pos_of_pos hU' _
    have hV3 : 0 < V ^ (1 / 3 : ℝ) := rpow_pos_of_pos hV' _
    have hW3 : 0 < W ^ (1 / 3 : ℝ) := rpow_pos_of_pos hW' _
    have : u t ^ (1 / 3 : ℝ) * v t ^ (1 / 3 : ℝ) * w t ^ (1 / 3 : ℝ) =
        U ^ (1 / 3 : ℝ) * V ^ (1 / 3 : ℝ) * W ^ (1 / 3 : ℝ) *
          (u t ^ (1 / 3 : ℝ) / U ^ (1 / 3 : ℝ) * (v t ^ (1 / 3 : ℝ) / V ^ (1 / 3 : ℝ)) *
            (w t ^ (1 / 3 : ℝ) / W ^ (1 / 3 : ℝ))) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hg (by positivity)
  calc ∑ t ∈ s, u t ^ (1 / 3 : ℝ) * v t ^ (1 / 3 : ℝ) * w t ^ (1 / 3 : ℝ)
      ≤ ∑ t ∈ s, U ^ (1 / 3 : ℝ) * V ^ (1 / 3 : ℝ) * W ^ (1 / 3 : ℝ) *
          (1 / 3 * (u t / U) + 1 / 3 * (v t / V) + 1 / 3 * (w t / W)) := sum_le_sum fun t _ => key t
    _ = U ^ (1 / 3 : ℝ) * V ^ (1 / 3 : ℝ) * W ^ (1 / 3 : ℝ) *
          (1 / 3 * (U / U) + 1 / 3 * (V / V) + 1 / 3 * (W / W)) := by
        rw [← mul_sum]
        congr 1
        simp only [sum_add_distrib, ← mul_sum, ← sum_div]
        rfl
    _ = U ^ (1 / 3 : ℝ) * V ^ (1 / 3 : ℝ) * W ^ (1 / 3 : ℝ) := by
        rw [div_self hU'.ne', div_self hV'.ne', div_self hW'.ne']; ring

private theorem rp_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ x ^ (1 / 3 : ℝ) := rpow_nonneg hx _

/-- The discrete Loomis–Whitney inequality in four variables, exponent `1/3`. -/
private theorem sobHardy_loomisWhitney4 {R : Type*} [Fintype R] (A B C D : R → R → R → ℝ)
    (hA : ∀ x y z, 0 ≤ A x y z) (hB : ∀ x y z, 0 ≤ B x y z) (hC : ∀ x y z, 0 ≤ C x y z)
    (hD : ∀ x y z, 0 ≤ D x y z) :
    ∑ d, ∑ c, ∑ b, ∑ a, A b c d ^ (1 / 3 : ℝ) * B a c d ^ (1 / 3 : ℝ) * C a b d ^ (1 / 3 : ℝ) *
        D a b c ^ (1 / 3 : ℝ) ≤
      (∑ d, ∑ c, ∑ b, A b c d) ^ (1 / 3 : ℝ) * (∑ d, ∑ c, ∑ a, B a c d) ^ (1 / 3 : ℝ) *
        (∑ d, ∑ b, ∑ a, C a b d) ^ (1 / 3 : ℝ) * (∑ c, ∑ b, ∑ a, D a b c) ^ (1 / 3 : ℝ) := by
  set p : ℝ := 1 / 3
  -- step a: sum over `a`
  have sa : ∀ b c d, ∑ a, A b c d ^ p * B a c d ^ p * C a b d ^ p * D a b c ^ p ≤
      A b c d ^ p * ((∑ a, B a c d) ^ p * (∑ a, C a b d) ^ p * (∑ a, D a b c) ^ p) := by
    intro b c d
    have := sobHardy_holder3 univ (fun a => B a c d) (fun a => C a b d) (fun a => D a b c)
      (fun a => hB _ _ _) (fun a => hC _ _ _) (fun a => hD _ _ _)
    calc ∑ a, A b c d ^ p * B a c d ^ p * C a b d ^ p * D a b c ^ p
        = A b c d ^ p * ∑ a, B a c d ^ p * C a b d ^ p * D a b c ^ p := by
          rw [mul_sum]; refine sum_congr rfl fun a _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (rp_nonneg _ (hA _ _ _))
  set B1 := fun c d => ∑ a, B a c d
  set C1 := fun b d => ∑ a, C a b d
  set D1 := fun b c => ∑ a, D a b c
  have hB1 : ∀ c d, 0 ≤ B1 c d := fun c d => sum_nonneg fun a _ => hB _ _ _
  have hC1 : ∀ b d, 0 ≤ C1 b d := fun b d => sum_nonneg fun a _ => hC _ _ _
  have hD1 : ∀ b c, 0 ≤ D1 b c := fun b c => sum_nonneg fun a _ => hD _ _ _
  -- step b: sum over `b`
  have sb : ∀ c d, ∑ b, A b c d ^ p * (B1 c d ^ p * C1 b d ^ p * D1 b c ^ p) ≤
      B1 c d ^ p * ((∑ b, A b c d) ^ p * (∑ b, C1 b d) ^ p * (∑ b, D1 b c) ^ p) := by
    intro c d
    have := sobHardy_holder3 univ (fun b => A b c d) (fun b => C1 b d) (fun b => D1 b c)
      (fun b => hA _ _ _) (fun b => hC1 _ _) (fun b => hD1 _ _)
    calc ∑ b, A b c d ^ p * (B1 c d ^ p * C1 b d ^ p * D1 b c ^ p)
        = B1 c d ^ p * ∑ b, A b c d ^ p * C1 b d ^ p * D1 b c ^ p := by
          rw [mul_sum]; refine sum_congr rfl fun b _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (rp_nonneg _ (hB1 _ _))
  set A2 := fun c d => ∑ b, A b c d
  set C2 := fun d => ∑ b, C1 b d
  set D2 := fun c => ∑ b, D1 b c
  have hA2 : ∀ c d, 0 ≤ A2 c d := fun c d => sum_nonneg fun b _ => hA _ _ _
  have hC2 : ∀ d, 0 ≤ C2 d := fun d => sum_nonneg fun b _ => hC1 _ _
  have hD2 : ∀ c, 0 ≤ D2 c := fun c => sum_nonneg fun b _ => hD1 _ _
  -- step c: sum over `c`
  have sc : ∀ d, ∑ c, B1 c d ^ p * (A2 c d ^ p * C2 d ^ p * D2 c ^ p) ≤
      C2 d ^ p * ((∑ c, B1 c d) ^ p * (∑ c, A2 c d) ^ p * (∑ c, D2 c) ^ p) := by
    intro d
    have := sobHardy_holder3 univ (fun c => B1 c d) (fun c => A2 c d) (fun c => D2 c)
      (fun c => hB1 _ _) (fun c => hA2 _ _) (fun c => hD2 _)
    calc ∑ c, B1 c d ^ p * (A2 c d ^ p * C2 d ^ p * D2 c ^ p)
        = C2 d ^ p * ∑ c, B1 c d ^ p * A2 c d ^ p * D2 c ^ p := by
          rw [mul_sum]; refine sum_congr rfl fun c _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (rp_nonneg _ (hC2 _))
  set B3 := fun d => ∑ c, B1 c d
  set A3 := fun d => ∑ c, A2 c d
  set D3 := ∑ c, D2 c
  have hB3 : ∀ d, 0 ≤ B3 d := fun d => sum_nonneg fun c _ => hB1 _ _
  have hA3 : ∀ d, 0 ≤ A3 d := fun d => sum_nonneg fun c _ => hA2 _ _
  have hD3 : 0 ≤ D3 := sum_nonneg fun c _ => hD2 _
  -- step d: sum over `d`
  have sd : ∑ d, C2 d ^ p * (B3 d ^ p * A3 d ^ p * D3 ^ p) ≤
      D3 ^ p * ((∑ d, C2 d) ^ p * (∑ d, B3 d) ^ p * (∑ d, A3 d) ^ p) := by
    have := sobHardy_holder3 univ C2 B3 A3 hC2 hB3 hA3
    calc ∑ d, C2 d ^ p * (B3 d ^ p * A3 d ^ p * D3 ^ p)
        = D3 ^ p * ∑ d, C2 d ^ p * B3 d ^ p * A3 d ^ p := by
          rw [mul_sum]; refine sum_congr rfl fun d _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (rp_nonneg _ hD3)
  calc ∑ d, ∑ c, ∑ b, ∑ a, A b c d ^ p * B a c d ^ p * C a b d ^ p * D a b c ^ p
      ≤ ∑ d, ∑ c, ∑ b, A b c d ^ p * (B1 c d ^ p * C1 b d ^ p * D1 b c ^ p) :=
        sum_le_sum fun d _ => sum_le_sum fun c _ => sum_le_sum fun b _ => sa b c d
    _ ≤ ∑ d, ∑ c, B1 c d ^ p * (A2 c d ^ p * C2 d ^ p * D2 c ^ p) :=
        sum_le_sum fun d _ => sum_le_sum fun c _ => sb c d
    _ ≤ ∑ d, C2 d ^ p * (B3 d ^ p * A3 d ^ p * D3 ^ p) := sum_le_sum fun d _ => sc d
    _ ≤ D3 ^ p * ((∑ d, C2 d) ^ p * (∑ d, B3 d) ^ p * (∑ d, A3 d) ^ p) := sd
    _ = _ := by
        simp only [A3, A2, B3, B1, C2, C1, D3, D2, D1]
        ring

variable {n : ℕ} [NeZero n]

private theorem sum_range_cast (φ : ZMod n → ℝ) :
    ∑ i ∈ range n, φ (i : ZMod n) = ∑ s, φ s := by
  refine sum_nbij' (fun i => (i : ZMod n)) (fun s => s.val) (fun _ _ => mem_univ _)
    (fun s _ => mem_range.2 (ZMod.val_lt s)) (fun i hi => ?_) (fun s _ => ZMod.natCast_zmod_val s)
    (fun _ _ => rfl)
  exact ZMod.val_cast_of_lt (mem_range.1 hi)

/-- On a cycle, a value is bounded by the average plus the total variation. -/
private theorem sobHardy_cyclic_value_le (h : ZMod n → ℝ) (c : ZMod n) :
    |h c| ≤ (n : ℝ)⁻¹ * ∑ t, |h t| + ∑ t, |h (t + 1) - h t| := by
  set V := ∑ t, |h (t + 1) - h t|
  have hpath : ∀ t, |h c - h t| ≤ V := by
    intro t
    set m := (c - t).val
    have hc : c = t + (m : ZMod n) := by simp [m]
    have htel : ∀ k : ℕ, h (t + (k : ZMod n)) - h t =
        ∑ i ∈ range k, (h (t + (i : ZMod n) + 1) - h (t + (i : ZMod n))) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ, ← ih, Nat.cast_succ, ← add_assoc]; ring
    rw [hc, htel m]
    calc |∑ i ∈ range m, (h (t + (i : ZMod n) + 1) - h (t + (i : ZMod n)))|
        ≤ ∑ i ∈ range m, |h (t + (i : ZMod n) + 1) - h (t + (i : ZMod n))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range n, |h (t + (i : ZMod n) + 1) - h (t + (i : ZMod n))| :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (ZMod.val_lt _).le)
            fun _ _ _ => abs_nonneg _
      _ = V := by
          rw [sum_range_cast (fun s => |h (t + s + 1) - h (t + s)|)]
          exact Equiv.sum_comp (Equiv.addLeft t) (fun s => |h (s + 1) - h s|)
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have : (n : ℝ) * |h c| ≤ ∑ t, |h t| + n * V := by
    calc (n : ℝ) * |h c| = ∑ _t : ZMod n, |h c| := by simp [ZMod.card]
      _ ≤ ∑ t, (|h t| + V) := sum_le_sum fun t _ => by
          have := hpath t
          have := abs_sub_abs_le_abs_sub (h c) (h t)
          linarith
      _ = ∑ t, |h t| + n * V := by simp [sum_add_distrib, ZMod.card]
  rw [show (n : ℝ)⁻¹ * ∑ t, |h t| + V = (n : ℝ)⁻¹ * (∑ t, |h t| + n * V) by
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul], le_inv_mul_iff₀ hn]
  exact this

/-- The line majorant of `g` in direction `k`. -/
private noncomputable def lineMaj (g : TorusSite n → ℝ) (k : Fin 4) (x : TorusSite n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t : ZMod n, |g (x + t • unitSite k)| +
    ∑ t : ZMod n, |g (x + t • unitSite k + unitSite k) -
      g (x + t • unitSite k)|

private theorem lineMaj_nonneg (g : TorusSite n → ℝ) (k : Fin 4) (x : TorusSite n) :
    0 ≤ lineMaj g k x :=
  add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _))
    (sum_nonneg fun _ _ => abs_nonneg _)

private theorem abs_le_lineMaj (g : TorusSite n → ℝ) (k : Fin 4) (x : TorusSite n) :
    |g x| ≤ lineMaj g k x := by
  have := sobHardy_cyclic_value_le (fun t : ZMod n => g (x + t • unitSite k)) 0
  simp only [zero_smul, add_zero] at this
  refine this.trans (le_of_eq ?_)
  unfold lineMaj
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [add_smul, one_smul, add_assoc]

private theorem lineMaj_shift (g : TorusSite n → ℝ) (k : Fin 4) (x : TorusSite n)
    (s : ZMod n) : lineMaj g k (x + s • unitSite k) = lineMaj g k x := by
  unfold lineMaj
  set e := unitSite k
  have h1 : ∑ t : ZMod n, |g (x + s • e + t • e)| = ∑ t : ZMod n, |g (x + t • e)| := by
    rw [← Equiv.sum_comp (Equiv.addLeft s) (fun t : ZMod n => |g (x + t • e)|)]
    refine sum_congr rfl fun t _ => ?_
    simp only [Equiv.coe_addLeft, add_smul, add_assoc]
  have h2 : ∑ t : ZMod n, |g (x + s • e + t • e + e) - g (x + s • e + t • e)| =
      ∑ t : ZMod n, |g (x + t • e + e) - g (x + t • e)| := by
    rw [← Equiv.sum_comp (Equiv.addLeft s) (fun t : ZMod n => |g (x + t • e + e) - g (x + t • e)|)]
    refine sum_congr rfl fun t _ => ?_
    simp only [Equiv.coe_addLeft, add_smul, add_assoc]
  rw [h1, h2]

private theorem sum_line (φ : TorusSite n → ℝ) (k : Fin 4) :
    ∑ x, ∑ t : ZMod n, φ (x + t • unitSite k) = n * ∑ x, φ x := by
  rw [sum_comm]
  have : ∀ t : ZMod n, ∑ x, φ (x + t • unitSite k) = ∑ x, φ x :=
    fun t => Equiv.sum_comp (Equiv.addRight (t • unitSite k)) φ
  simp only [this, sum_const, card_univ, ZMod.card, nsmul_eq_mul]

private theorem sum_lineMaj (g : TorusSite n → ℝ) (k : Fin 4) :
    (n : ℝ)⁻¹ * ∑ x, lineMaj g k x =
      (n : ℝ)⁻¹ * ∑ x, |g x| + ∑ x, |g (x + unitSite k) - g x| := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold lineMaj
  rw [sum_add_distrib, ← mul_sum, sum_line (fun x => |g x|) k,
    sum_line (fun x => |g (x + unitSite k) - g x|) k]
  field_simp

private def e4 : ZMod n × ZMod n × ZMod n × ZMod n ≃ TorusSite n where
  toFun p := ![p.2.2.2, p.2.2.1, p.2.1, p.1]
  invFun x := (x 3, x 2, x 1, x 0)
  left_inv p := by rcases p with ⟨d, c, b, a⟩; rfl
  right_inv x := by funext i; fin_cases i <;> rfl

private theorem sum_e4 (F : TorusSite n → ℝ) :
    ∑ x, F x = ∑ d : ZMod n, ∑ c : ZMod n, ∑ b : ZMod n, ∑ a : ZMod n, F ![a, b, c, d] := by
  rw [← Equiv.sum_comp e4]
  simp only [Fintype.sum_prod_type]
  rfl

omit [NeZero n] in
private theorem vec_shift (a b c d s : ZMod n) (k : Fin 4) :
    (![a, b, c, d] : TorusSite n) + s • unitSite k =
      ![a + (if k = 0 then s else 0), b + (if k = 1 then s else 0), c + (if k = 2 then s else 0),
        d + (if k = 3 then s else 0)] := by
  funext i
  fin_cases i <;> fin_cases k <;> simp [unitSite]

private theorem lw_torus (g : TorusSite n → ℝ) :
    ∑ x, ∏ k : Fin 4, lineMaj g k x ^ (1 / 3 : ℝ) ≤
      ∏ k : Fin 4, ((n : ℝ)⁻¹ * ∑ x, lineMaj g k x) ^ (1 / 3 : ℝ) := by
  set A := fun b c d : ZMod n => lineMaj g 0 ![0, b, c, d]
  set B := fun a c d : ZMod n => lineMaj g 1 ![a, 0, c, d]
  set C := fun a b d : ZMod n => lineMaj g 2 ![a, b, 0, d]
  set D := fun a b c : ZMod n => lineMaj g 3 ![a, b, c, 0]
  have hA : ∀ a b c d : ZMod n, lineMaj g 0 ![a, b, c, d] = A b c d := by
    intro a b c d
    show lineMaj g 0 ![a, b, c, d] = lineMaj g 0 ![0, b, c, d]
    rw [← lineMaj_shift g 0 ![0, b, c, d] a, vec_shift]; simp
  have hB : ∀ a b c d : ZMod n, lineMaj g 1 ![a, b, c, d] = B a c d := by
    intro a b c d
    show lineMaj g 1 ![a, b, c, d] = lineMaj g 1 ![a, 0, c, d]
    rw [← lineMaj_shift g 1 ![a, 0, c, d] b, vec_shift]; simp
  have hC : ∀ a b c d : ZMod n, lineMaj g 2 ![a, b, c, d] = C a b d := by
    intro a b c d
    show lineMaj g 2 ![a, b, c, d] = lineMaj g 2 ![a, b, 0, d]
    rw [← lineMaj_shift g 2 ![a, b, 0, d] c, vec_shift]; simp
  have hD : ∀ a b c d : ZMod n, lineMaj g 3 ![a, b, c, d] = D a b c := by
    intro a b c d
    show lineMaj g 3 ![a, b, c, d] = lineMaj g 3 ![a, b, c, 0]
    rw [← lineMaj_shift g 3 ![a, b, c, 0] d, vec_shift]; simp
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hcard : ∀ y : ℝ, ∑ _a : ZMod n, y = n * y := fun y => by simp [ZMod.card]
  have tA : (n : ℝ)⁻¹ * ∑ x, lineMaj g 0 x = ∑ d, ∑ c, ∑ b, A b c d := by
    rw [sum_e4]; simp only [hA, hcard]; simp only [← mul_sum]; field_simp
  have tB : (n : ℝ)⁻¹ * ∑ x, lineMaj g 1 x = ∑ d, ∑ c, ∑ a, B a c d := by
    rw [sum_e4]; simp only [hB, hcard]; simp only [← mul_sum]; field_simp
  have tC : (n : ℝ)⁻¹ * ∑ x, lineMaj g 2 x = ∑ d, ∑ b, ∑ a, C a b d := by
    rw [sum_e4]; simp only [hC, hcard]; simp only [← mul_sum]; field_simp
  have tD : (n : ℝ)⁻¹ * ∑ x, lineMaj g 3 x = ∑ c, ∑ b, ∑ a, D a b c := by
    rw [sum_e4]; simp only [hD, hcard]; field_simp
  rw [Fin.prod_univ_four, tA, tB, tC, tD]
  have hL := sobHardy_loomisWhitney4 A B C D (fun _ _ _ => lineMaj_nonneg _ _ _)
    (fun _ _ _ => lineMaj_nonneg _ _ _) (fun _ _ _ => lineMaj_nonneg _ _ _)
    (fun _ _ _ => lineMaj_nonneg _ _ _)
  refine le_of_eq_of_le ?_ hL
  rw [sum_e4]
  simp only [Fin.prod_univ_four, hA, hB, hC, hD]

private theorem cube_diff_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ 3 - b ^ 3| ≤ |a - b| * (3 / 2 * (a ^ 2 + b ^ 2)) := by
  have : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  rw [this, abs_mul]
  gcongr
  rw [abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (a - b)]

private theorem cs_double (α β : TorusSite n → Fin 4 → ℝ) :
    (∑ x, ∑ k, α x k * β x k) ^ 2 ≤ (∑ x, ∑ k, α x k ^ 2) * (∑ x, ∑ k, β x k ^ 2) := by
  simp only [← Fintype.sum_prod_type']
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- The Sobolev bound for nonnegative functions. -/
private theorem sobolev_nonneg {b : ℕ} (hb : 0 < b) (hbn : b ≤ n) (u : TorusSite n → ℝ)
    (hu : ∀ x, 0 ≤ u x) : ∑ x, u x ^ 4 ≤ 5184 * sbForm b u ^ 2 := by
  set g := fun x => u x ^ 3
  set S4 := ∑ x, u x ^ 4
  set E := gradEnergy u
  set M := ∑ x, u x ^ 2
  have hS4 : 0 ≤ S4 := sum_nonneg fun x _ => by positivity
  have hM : 0 ≤ M := sum_nonneg fun x _ => sq_nonneg _
  have hE : 0 ≤ E := gradEnergy_nonneg u
  set T := (n : ℝ)⁻¹ * ∑ x, |g x| +
    ∑ k : Fin 4, ∑ x, |g (x + unitSite k) - g x|
  have hTk : ∀ k, (n : ℝ)⁻¹ * ∑ x, lineMaj g k x ≤ T := by
    intro k
    rw [sum_lineMaj]
    refine add_le_add le_rfl ?_
    exact single_le_sum (f := fun k => ∑ x, |g (x + unitSite k) - g x|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ k)
  have hT0 : 0 ≤ T := by positivity
  -- Loomis–Whitney
  have hLW : S4 ≤ (T ^ (1 / 3 : ℝ)) ^ 4 := by
    have hcube : ∀ x, u x ^ 4 = ∏ _k : Fin 4, g x ^ (1 / 3 : ℝ) := by
      intro x
      have : g x ^ (1 / 3 : ℝ) = u x := by
        simp only [g]
        rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
        exact pow_rpow_inv_natCast (hu x) (by norm_num)
      rw [prod_const, card_univ, Fintype.card_fin, this]
    calc S4 = ∑ x, ∏ _k : Fin 4, g x ^ (1 / 3 : ℝ) := sum_congr rfl fun x _ => hcube x
      _ ≤ ∑ x, ∏ k : Fin 4, lineMaj g k x ^ (1 / 3 : ℝ) := by
          refine sum_le_sum fun x _ => Finset.prod_le_prod₀ (fun _ _ => by
            exact rpow_nonneg (by simp only [g]; exact pow_nonneg (hu x) 3) _) fun k _ => ?_
          refine rpow_le_rpow (by simp only [g]; exact pow_nonneg (hu x) 3) ?_ (by norm_num)
          exact (le_abs_self _).trans (abs_le_lineMaj g k x)
      _ ≤ ∏ k : Fin 4, ((n : ℝ)⁻¹ * ∑ x, lineMaj g k x) ^ (1 / 3 : ℝ) := lw_torus g
      _ ≤ ∏ _k : Fin 4, T ^ (1 / 3 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun k _ => rpow_nonneg (by
            exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => lineMaj_nonneg _ _ _)) _)
            fun k _ => rpow_le_rpow (mul_nonneg (by positivity)
              (sum_nonneg fun _ _ => lineMaj_nonneg _ _ _)) (hTk k) (by norm_num)
      _ = (T ^ (1 / 3 : ℝ)) ^ 4 := by simp
  have hLW3 : S4 ^ 3 ≤ T ^ 4 := by
    have h3 : (T ^ (1 / 3 : ℝ)) ^ 3 = T := by
      rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
      exact rpow_inv_natCast_pow hT0 (by norm_num)
    calc S4 ^ 3 ≤ ((T ^ (1 / 3 : ℝ)) ^ 4) ^ 3 := pow_le_pow_left₀ hS4 hLW 3
      _ = ((T ^ (1 / 3 : ℝ)) ^ 3) ^ 4 := by ring
      _ = T ^ 4 := by rw [h3]
  -- the two parts of `T`
  have hP1 : ((n : ℝ)⁻¹ * ∑ x, |g x|) ^ 2 ≤ ((b : ℝ) ^ 2)⁻¹ * M * S4 := by
    have hcs := sum_mul_sq_le_sq_mul_sq univ u (fun x => u x ^ 2)
    have hg : ∑ x, |g x| = ∑ x, u x * u x ^ 2 :=
      sum_congr rfl fun x _ => by simp only [g]; rw [abs_of_nonneg (pow_nonneg (hu x) 3)]; ring
    have hcs' : (∑ x, |g x|) ^ 2 ≤ M * S4 := by
      rw [hg]; refine hcs.trans (le_of_eq ?_); simp only [M, S4]; congr 1
      exact sum_congr rfl fun x _ => by ring
    have hnb : ((n : ℝ) ^ 2)⁻¹ ≤ ((b : ℝ) ^ 2)⁻¹ := by
      have : (0 : ℝ) < b := by exact_mod_cast hb
      have : (b : ℝ) ≤ n := by exact_mod_cast hbn
      gcongr
    rw [mul_pow, inv_pow]
    calc ((n : ℝ) ^ 2)⁻¹ * (∑ x, |g x|) ^ 2 ≤ ((b : ℝ) ^ 2)⁻¹ * (M * S4) := by
          gcongr
      _ = _ := by ring
  have hP2 : (∑ k : Fin 4, ∑ x, |g (x + unitSite k) - g x|) ^ 2 ≤
      36 * E * S4 := by
    set e := fun k : Fin 4 => unitSite k
    have hpt : ∑ k : Fin 4, ∑ x, |g (x + e k) - g x| ≤
        ∑ x, ∑ k, |u (x + e k) - u x| * (3 / 2 * (u (x + e k) ^ 2 + u x ^ 2)) := by
      rw [sum_comm]
      exact sum_le_sum fun x _ => sum_le_sum fun k _ => cube_diff_le _ _ (hu _) (hu _)
    have hcs := cs_double (fun x k => |u (x + e k) - u x|)
      (fun x k => 3 / 2 * (u (x + e k) ^ 2 + u x ^ 2))
    have hα : ∑ x, ∑ k, |u (x + e k) - u x| ^ 2 = E := by
      simp only [sq_abs]; rfl
    have hβ : ∑ x, ∑ k : Fin 4, (3 / 2 * (u (x + e k) ^ 2 + u x ^ 2)) ^ 2 ≤ 36 * S4 := by
      calc ∑ x, ∑ k : Fin 4, (3 / 2 * (u (x + e k) ^ 2 + u x ^ 2)) ^ 2
          ≤ ∑ x, ∑ k : Fin 4, (9 / 2 * (u (x + e k) ^ 4 + u x ^ 4)) := by
            refine sum_le_sum fun x _ => sum_le_sum fun k _ => ?_
            nlinarith [sq_nonneg (u (x + e k) ^ 2 - u x ^ 2)]
        _ = 9 / 2 * ∑ k : Fin 4, (∑ x, u (x + e k) ^ 4 + ∑ x, u x ^ 4) := by
            rw [sum_comm, mul_sum]
            refine sum_congr rfl fun k _ => ?_
            rw [← sum_add_distrib, mul_sum]
        _ = 36 * S4 := by
            have hsh : ∀ k : Fin 4, ∑ x, u (x + e k) ^ 4 = ∑ x, u x ^ 4 :=
              fun k => Equiv.sum_comp (Equiv.addRight (e k)) (fun x => u x ^ 4)
            simp only [hsh, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            simp only [S4]; ring
    have h0 : 0 ≤ ∑ k : Fin 4, ∑ x, |g (x + e k) - g x| :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
    calc (∑ k : Fin 4, ∑ x, |g (x + e k) - g x|) ^ 2
        ≤ (∑ x, ∑ k, |u (x + e k) - u x| * (3 / 2 * (u (x + e k) ^ 2 + u x ^ 2))) ^ 2 :=
          pow_le_pow_left₀ h0 hpt 2
      _ ≤ E * (36 * S4) := by
          rw [← hα]
          exact hcs.trans (mul_le_mul_of_nonneg_left hβ (sum_nonneg fun _ _ =>
            sum_nonneg fun _ _ => sq_nonneg _))
      _ = 36 * E * S4 := by ring
  have hT2 : T ^ 2 ≤ 72 * S4 * sbForm b u := by
    have hab : ∀ p q : ℝ, (p + q) ^ 2 ≤ 2 * p ^ 2 + 2 * q ^ 2 := fun p q => by
      nlinarith [sq_nonneg (p - q)]
    have hsb : sbForm b u = E + ((b : ℝ) ^ 2)⁻¹ * M := rfl
    have hbinv : 0 ≤ ((b : ℝ) ^ 2)⁻¹ := by positivity
    calc T ^ 2 ≤ 2 * ((n : ℝ)⁻¹ * ∑ x, |g x|) ^ 2 +
          2 * (∑ k : Fin 4, ∑ x, |g (x + unitSite k) - g x|) ^ 2 := hab _ _
      _ ≤ 2 * (((b : ℝ) ^ 2)⁻¹ * M * S4) + 2 * (36 * E * S4) := by gcongr
      _ ≤ 72 * S4 * sbForm b u := by
          rw [hsb]; nlinarith [mul_nonneg (mul_nonneg hbinv hM) hS4]
  -- conclusion
  have hsb0 := sbForm_nonneg b u
  rcases hS4.lt_or_eq with hpos | hzero
  · have : S4 ^ 3 ≤ (72 * S4 * sbForm b u) ^ 2 := by
      calc S4 ^ 3 ≤ T ^ 4 := hLW3
        _ = (T ^ 2) ^ 2 := by ring
        _ ≤ (72 * S4 * sbForm b u) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hT2 2
    have h2 : 0 < S4 ^ 2 := by positivity
    nlinarith
  · rw [← hzero]; positivity

/-- The Sobolev half of the first bound of (hardy), the Hardy and Sobolev inequalities:
`‖f‖₄⁴ ≤ C S_b(f)²` in counting norms, on a torus of side at least `b`. -/
public theorem sobHardy_sobolev {b : ℕ} (hb : 0 < b) (hbn : b ≤ n) (f : TorusSite n → ℝ) :
    ∑ x, f x ^ 4 ≤ 5184 * sbForm b f ^ 2 := by
  have h := sobolev_nonneg hb hbn (fun x => |f x|) (fun x => abs_nonneg _)
  have h4 : ∑ x, |f x| ^ 4 = ∑ x, f x ^ 4 := sum_congr rfl fun x _ => by
    rw [show |f x| ^ 4 = (|f x| ^ 2) ^ 2 by ring, sq_abs]; ring
  have hle : sbForm b (fun x => |f x|) ≤ sbForm b f := by
    unfold sbForm gradEnergy
    refine add_le_add (sum_le_sum fun x _ => sum_le_sum fun k _ => ?_) (le_of_eq ?_)
    · show (|f _| - |f _|) ^ 2 ≤ (f _ - f _) ^ 2
      rw [← sq_abs, ← sq_abs (f _ - f _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) 2
    · congr 1; exact sum_congr rfl fun x _ => sq_abs _
  rw [h4] at h
  exact h.trans (by gcongr; exact sbForm_nonneg _ _)

end Phi44.Proofs
